"""Generate C calls through eligible, linked Koan functions at their actual ABI."""

import world_aggregates
import world_stubs as stub


def wrapper(f, index, layouts=None):
    byvals, sret = world_aggregates.marking(f, layouts or {})
    if sret is not None or any(byvals):
        return marked(f, index, byvals, sret)
    name = stub.name_bytes(f.symbol)
    label = f"monk_callback_{index}"
    result_type, lines = stub.result_declaration(label, f.results)
    params = ", ".join(map(stub.c_type, f.params)) or "void"
    lines += [
        f"static void {label}(struct monk_value *args, int nocallback) {{",
        f"    static const unsigned char name[] = {{{', '.join(map(str, name)) or '0'}}};",
        f"    typedef {result_type} (*callee_type)({params});",
        f"    callee_type callee = (callee_type)monk_world_callback({index});",
        f"    monk_world_callback_enter(name,{len(name)},args,{len(f.params)},nocallback);",
    ]
    lines.append("    __monk_prov_begin(0);")
    for i, ty in enumerate(f.params):
        if stub.POINTER.fullmatch(ty):
            lines.append(f"    __monk_prov_arg({i}, args[{i}].provenance);")
    args = [
        stub.from_bits(ty, f.param_attrs[i], f"args[{i}].bits")
        for i, ty in enumerate(f.params)
    ]
    call = "callee(" + ", ".join(args) + ")"
    return lines + results(f, result_type, call)


def results(f, result_type, call):
    """The lines that make the call `call` and give its results to the
    world, then close the wrapper."""
    lines = []
    if f.results:
        lines += [
            f"    {result_type} returned = {call};",
            "    struct monk_value values[] = {",
        ]
        for i, ty in enumerate(f.results):
            val = "returned" if len(f.results) == 1 else f"returned.v{i}"
            tag = (
                f"__monk_prov_result({i}, {val})" if stub.POINTER.fullmatch(ty) else "0"
            )
            lines.append(f'        {{"{ty}", {stub.as_bits(ty, val)}, {tag}}},')
        lines += ["    };", f"    monk_world_callback_return(values,{len(f.results)});"]
    else:
        lines += [f"    {call};", "    monk_world_callback_return(NULL,0);"]
    lines.extend(["    __monk_prov_end();", "}"])
    return lines


def marked(f, index, byvals, by):
    """A call through a function with a `byval` parameter or an `sret`
    result (#53's stage 8). The world passes each `byval` one as a pointer
    to its source, whose bytes the wrapper passes as monk takes them and
    which the packet names, so the function's own copy reads its pointer
    fragments too. An `sret` slot is a stack object of the frame that the
    world answers the outer call in, as koan-ref's callback slots are; the
    function's `ret` fills it, and the wrapper checks
    that the registers it came back in, if any, hold the same bytes and
    gives the world the slot."""
    name = stub.name_bytes(f.symbol)
    label = f"monk_callback_{index}"
    hidden = by is not None and by.ret is None
    decls, passed = world_aggregates.passed(
        label, f.params, byvals, hidden, stub.c_type
    )
    if by is not None:
        result_type, lines = world_aggregates.returned_type(label + "_r", by)
        if hidden:
            result_type = "uintptr_t"
            lines = []
    else:
        result_type, lines = stub.result_declaration(label, f.results)
    lines = decls + lines
    params = ["uintptr_t"] if hidden else []
    params += [t for p in passed for t, _ in p.params]
    lines += [
        f"static void {label}(struct monk_value *args, int nocallback) {{",
        f"    static const unsigned char name[] = {{{', '.join(map(str, name)) or '0'}}};",
        f"    typedef {result_type} (*callee_type)({', '.join(params) or 'void'});",
        f"    callee_type callee = (callee_type)monk_world_callback({index});",
        f"    monk_world_callback_enter(name,{len(name)},args,{len(f.params)},nocallback);",
    ]
    if by is not None:
        lines += [
            "    void *slot_memory = NULL;",
            f"    if (posix_memalign(&slot_memory, {max(by.align, 8)}, {max(by.size, 1)}))",
            '        monk_world_error("cannot allocate an sret slot");',
            f"    memset(slot_memory, 0, {max(by.size, 1)});",
            "    uintptr_t slot = (uintptr_t)slot_memory;",
            "    uintptr_t answering = monk_prov_world_frame();",
            (
                f"    monk_prov slot_tag = __monk_prov_stack(answering, {by.memory}, "
                f"slot, {by.size}, {by.align});"
            ),
        ]
    lines.append("    __monk_prov_begin(0);")
    if by is not None:
        lines.append("    __monk_prov_slot(slot_tag);")
    call = ["slot"] if hidden else []
    for i, (ty, p) in enumerate(zip(f.params, passed)):
        if stub.POINTER.fullmatch(ty):
            lines.append(f"    __monk_prov_arg({i}, args[{i}].provenance);")
        if p.by is None:
            call.append(stub.from_bits(ty, f.param_attrs[i], f"args[{i}].bits"))
            continue
        source = f"(const char *)(uintptr_t)args[{i}].bits"
        for (t, n), (o, k, _) in zip(p.params, p.pieces):
            lines += [
                f"    {t} {n};",
                f"    memset(&{n}, 0, sizeof {n});",
                f"    memcpy(&{n}, {source} + {o}, {k});",
            ]
            call.append(n)
    invoke = "callee(" + ", ".join(call) + ")"
    if by is None:
        return lines + results(f, result_type, invoke)
    if hidden or result_type == "void":
        lines += [f"    {invoke};"]
    else:
        lines.append(f"    {result_type} back = {invoke};")
        differs = " || ".join(
            f"memcmp(&back.w{k}, (const char *)slot + {8 * k}, "
            f"{world_aggregates.piece(by.size, k, t)})"
            for k, t in world_aggregates.register_types(by.ret)
        )
        reason = f"{f.symbol} gave its sret aggregate back in other bytes"
        lines.append(
            f'    if ({differs}) monk_world_error("{stub.c_string(reason.encode())}");'
        )
    lines += [
        "    struct monk_value values[] = {",
        f'        {{"{f.results[0]}", slot, __monk_prov_result(0, slot)}},',
        "    };",
        "    monk_world_callback_return(values,1);",
        "    __monk_prov_end();",
        "}",
    ]
    return lines
