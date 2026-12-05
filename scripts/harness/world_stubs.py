"""Generate typed C entry points for the harness's external calls.

Each entry point reads the arguments that the executable actually passes.
The script controls the result and the world actions. A variadic declaration
has an entry point per concrete list of extra types used by the module.
The real caller still uses its variadic calling convention.

A declaration whose address the module takes has its stub, which is that
address. A variadic one's address is a canonical stub that only stops the
run: a `call_indirect` that it reaches calls the stub for its own extra
types, so each such site that the declaration accepts gets one (#178).
"""

import re
from dataclasses import dataclass

import koantext

ESCAPE = re.compile(r'\\(?:"|\\|n|t|u\{([0-9a-f]+)\})')
FLOATS = {"f32": "float", "f64": "double"}
WIDTHS = {"i1": 1, "i8": 8, "i16": 16, "i32": 32, "i64": 64, "i128": 128}
POINTER = re.compile(r"ptr(?:\([0-9]+\))?")


def name_bytes(symbol: str) -> bytes:
    name = symbol[1:]
    if name.startswith('"'):

        def unescape(m):
            if m[1] is not None:
                return chr(int(m[1], 16))
            return {'\\"': '"', "\\\\": "\\", "\\n": "\n", "\\t": "\t"}[m[0]]

        name = ESCAPE.sub(unescape, name[1:-1])
    return name.encode("utf-8")


@dataclass(frozen=True)
class Stub:
    name: bytes
    operands: tuple[str, ...]
    results: tuple[str, ...]
    result_attrs: tuple[tuple[str, ...], ...]
    extras: tuple[str, ...] | None

    nocallback: bool

    @property
    def label(self):
        base = "__monk_world_call_" + self.name.hex()
        if self.extras is not None:
            base += "_v" + ",".join(self.extras).encode("ascii").hex()
        return base


@dataclass(frozen=True)
class Trap:
    """The canonical address of a variadic declaration, which C must not
    call: no stub of its own extra types stands behind it."""

    name: bytes
    symbol: str

    @property
    def label(self):
        return "__monk_world_addr_" + self.name.hex()


def taken(reader: koantext.Reader, functions) -> set[str]:
    """The declarations whose address the module takes, by `funcaddr` or
    in a global's initializer."""
    out = set()
    for f in functions:
        if f.scope:
            continue
        for op in f.ops:
            if op.name == "funcaddr" and op.attrs:
                out.add(op.attrs[0])
    for attrs in reader.globals.values():
        for attr in attrs:
            tokens = koantext.tokens(attr)
            if tokens[0].text == "addr":
                out.add(tokens[2].text)
    return out & set(reader.declarations)


def accepts(decl, op) -> bool:
    """Whether the `call_indirect` site `op` may pick the declaration: its
    arguments have the declaration's parameter types, followed by any
    others when it is variadic, and its results are the declaration's."""
    params = tuple(t for _, t in decl.params)
    args = op.operands[1:]
    fits = args == params or (decl.variadic and args[: len(params)] == params)
    return fits and op.results == decl.results


def calls(text: str) -> dict[str, Stub | Trap]:
    reader = koantext.Reader(text)
    found = {}
    functions = reader.module()
    declarations = {
        name: decl for name, decl in reader.declarations.items() if name == decl.symbol
    }

    def add(decl, operands):
        extras = operands[len(decl.params) :] if decl.variadic else None
        stub = Stub(
            name_bytes(decl.symbol),
            operands,
            decl.results,
            decl.result_attrs,
            extras,
            decl.nocallback,
        )
        found[stub.label] = stub

    addressed = [declarations[n] for n in sorted(taken(reader, functions))]
    for decl in addressed:
        if decl.variadic:
            trap = Trap(name_bytes(decl.symbol), decl.symbol)
            found[trap.label] = trap
        else:
            add(decl, tuple(t for _, t in decl.params))
    for f in functions:
        if f.scope:
            continue
        for op in f.ops:
            if op.name == "call" and op.attrs:
                decl = declarations.get(op.attrs[0])
                if decl is not None:
                    add(decl, op.operands)
            if op.name == "call_indirect":
                for decl in addressed:
                    if decl.variadic and accepts(decl, op):
                        add(decl, op.operands[1:])
    return found


def c_type(ty: str) -> str:
    if ty in FLOATS:
        return FLOATS[ty]
    if POINTER.fullmatch(ty):
        return "uintptr_t"
    if ty in WIDTHS:
        return "monk_bits" if ty == "i128" else "uint64_t"
    raise ValueError(f"the native world cannot represent {ty}")


def as_bits(ty: str, arg: str) -> str:
    if ty in FLOATS:
        return f"monk_{ty}_bits({arg})"
    width = WIDTHS.get(ty, 64)
    if width == 1:
        return f"({arg} & 1)"
    if width < 64:
        return f"(uint{width}_t){arg}"
    return arg


def from_bits(ty: str, attrs: tuple[str, ...], val: str) -> str:
    if ty in FLOATS:
        return f"monk_bits_{ty}({val})"
    width = WIDTHS.get(ty, 64)
    if "sext" in attrs and width < 64:
        if width == 1:
            return f"-(uint64_t)({val} & 1)"
        return f"(uint64_t)(int{width}_t){val}"
    return as_bits(ty, val)


def result_declaration(label, types):
    returns = [c_type(t) for t in types]
    if len(returns) > 1:
        result_type = "struct result_" + label
        fields = [
            ("_Alignas(8) " if t != "monk_bits" else "") + f"{t} v{i};"
            for i, t in enumerate(returns)
        ]
        lines = [result_type + " {", *("    " + field for field in fields), "};"]
    else:
        result_type = returns[0] if returns else "void"
        lines = []
    return result_type, lines


def emit_stub(s: Stub) -> str:
    result_type, lines = result_declaration(s.label, s.results)
    params = ", ".join(f"{c_type(t)} a{i}" for i, t in enumerate(s.operands))
    lines += [f"{result_type} {s.label}({params or 'void'}) {{"]
    bytes_ = ", ".join(map(str, s.name)) or "0"
    lines += [f"    static const unsigned char name[] = {{{bytes_}}};"]
    if s.operands:
        lines.append("    struct monk_value args[] = {")
        for i, t in enumerate(s.operands):
            tag = f"__monk_prov_in({i}, a{i})" if POINTER.fullmatch(t) else "0"
            lines.append(f'        {{"{t}", {as_bits(t, f"a{i}")}, {tag}}},')
        lines.append("    };")
    if s.results:
        lines.append("    struct monk_value result[] = {")
        lines.extend(f'        {{"{t}", 0, 0}},' for t in s.results)
        lines.append("    };")
    args = "args" if s.operands else "NULL"
    res = "result" if s.results else "NULL"
    lines.append(
        f"    monk_world_call(name, {len(s.name)}, {args}, {len(s.operands)}, "
        f"{res}, {len(s.results)}, {int(s.nocallback)});"
    )
    for i, t in enumerate(s.results):
        if POINTER.fullmatch(t):
            lines.append(f"    __monk_prov_out({i}, result[{i}].provenance);")
    values = [
        from_bits(t, s.result_attrs[i], f"result[{i}].bits")
        for i, t in enumerate(s.results)
    ]
    if len(values) > 1:
        lines.append(f"    return ({result_type}){{" + ", ".join(values) + "};")
    elif values:
        lines.append(f"    return {values[0]};")
    lines.append("}")
    return "\n".join(lines)


def unsupported(text: str) -> str | None:
    """Why the scripted native build cannot judge this module, if it cannot."""
    reader = koantext.Reader(text)
    functions = reader.module()
    for f in functions:
        if f.scope:
            continue
        for op in f.ops:
            if op.name in ("load", "store") and "volatile" in op.attrs:
                return (
                    f"{f.symbol} makes a volatile access, which the native "
                    "comparison does not judge yet (#50)"
                )
    for symbol, attrs in reader.globals.items():
        for attr in attrs:
            tokens = koantext.tokens(attr)
            if tokens[0].text == "addr" and tokens[2].text in reader.declarations:
                return (
                    f"{symbol} is initialized with the address of external "
                    f"declaration {tokens[2].text}, which validation rejects "
                    "until #182 rules on it"
                )
    return None


def emit_trap(t: Trap) -> str:
    reason = (
        f"C called the address of variadic declaration {t.symbol}, which "
        "only a koan call_indirect can call with its types"
    )
    escaped = reason.replace("\\", "\\\\").replace('"', '\\"')
    return f'void {t.label}(void) {{\n    monk_world_error("{escaped}");\n}}'


def emit(stub: Stub | Trap) -> str:
    return emit_trap(stub) if isinstance(stub, Trap) else emit_stub(stub)


def source(text: str) -> str:
    stubs = calls(text)
    return (
        '#include "world_observer.h"\n\n'
        + "\n\n".join(emit(stubs[label]) for label in sorted(stubs))
        + "\n"
    )
