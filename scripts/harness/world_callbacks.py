"""Generate C calls through eligible, linked Koan functions at their actual ABI."""

import world_stubs as stub


def wrapper(f, index):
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
    lines.append("    __monk_prov_begin();")
    for i, ty in enumerate(f.params):
        if stub.POINTER.fullmatch(ty):
            lines.append(f"    __monk_prov_arg({i}, args[{i}].provenance);")
    args = [
        stub.from_bits(ty, f.param_attrs[i], f"args[{i}].bits")
        for i, ty in enumerate(f.params)
    ]
    call = "callee(" + ", ".join(args) + ")"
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
