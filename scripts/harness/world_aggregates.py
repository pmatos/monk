"""Aggregates that pass by value between native code and the world (#53).

The native world's C entry points take a declaration's `byval` aggregates
and give its `sret` result as monk passes them: as System V passes a C
structure (`docs/decisions/x86-64-backend-abi.md#aggregates`). C cannot
write every layout as a structure, such as one whose first eightbyte no
field overlaps, so a stub declares no mirror of the layout. It reads the
class of each eightbyte as `src/monk_x86_64/abi/aggregate.mojo` gives it,
and System V's registers by `src/monk_x86_64/abi/layout.mojo`'s `place`:

- An aggregate that passes in registers becomes a parameter per register,
  `uint64_t` for INTEGER, `double` for SSE and `__float128` for SSE then
  SSEUP, which take the same registers in the same order; an eightbyte of
  no class takes none. The stub rebuilds the bytes from them.
- An aggregate that passes in memory becomes a packed structure with a
  misaligned member, which gcc passes in memory whatever its size, of the
  bytes and alignment that monk gives it on the stack.
- An `sret` result that comes back in memory is a packed structure of its
  size, whose address C passes first; one that comes back in registers is
  a structure of a member per register, in their order.

`tests/mojo/test_x86_64_abi_aggregate.mojo` pins monk's classes to gcc's;
`test_world_aggregates.py` pins these to monk's.
"""

import re
from dataclasses import dataclass

import koantext

FLOATS = {"f16": (5, 10), "bf16": (8, 7), "f32": (8, 23), "f64": (11, 52)}
FLOATS |= {"f128": (15, 112)}
INT = re.compile(r"i([0-9]+)")
FLOAT = re.compile(r"float\(([0-9]+), ([0-9]+)\)")
POINTER = re.compile(r"ptr(?:\(([0-9]+)\))?")
GP_ARGS, SSE_ARGS = 6, 8


@dataclass(frozen=True)
class Memory:
    unit: int = 8
    pointer: int = 64
    align: int | None = None


@dataclass(frozen=True)
class Layout:
    """An aggregate's size, alignment, memory and the classes of its
    eightbytes as an argument and as a result, `None` for one that passes
    in memory."""

    name: str
    memory: int
    size: int
    align: int
    arg: tuple[str, ...] | None
    ret: tuple[str, ...] | None


def arguments(attr: str) -> list[str]:
    """The top-level arguments of an attribute `word(a, b(c, d))`."""
    inner = attr[attr.index("(") + 1 : -1]
    out, depth, start = [], 0, 0
    for i, c in enumerate(inner):
        depth += {"(": 1, ")": -1}.get(c, 0)
        if c == "," and not depth:
            out.append(inner[start:i].strip())
            start = i + 1
    out.append(inner[start:].strip())
    return [a for a in out if a]


ENTRY = re.compile(
    r"memory\(([0-9]+), unit\(([0-9]+)\), pointer\(([0-9]+)\), (?:little|big)"
    r"(?:, align\(([0-9]+)\))?"
)


def memories(text: str) -> dict[int, Memory]:
    """The entries of the module's data layout, by memory, which the
    printer writes on the line that begins `layout`
    (`docs/decisions/text-format-layout.md`)."""
    out = {}
    for line in text.splitlines():
        if line.startswith("layout "):
            for m in ENTRY.finditer(line):
                align = int(m[4]) if m[4] else None
                out[int(m[1])] = Memory(int(m[2]), int(m[3]), align)
    return out


def units(bits: int, unit: int) -> int:
    return (bits + unit - 1) // unit


def power_of_two(n: int) -> int:
    p = 1
    while p < n:
        p <<= 1
    return p


def shape(ty: str, entries: dict[int, Memory], memory: int):
    """A field type's units, alignment and own classes (`field_shape`,
    `field_words`)."""
    own = entries.get(memory, Memory())
    if m := INT.fullmatch(ty):
        u = units(int(m[1]), own.unit)
        return u, power_of_two(u), ("int",)
    e_m = FLOATS.get(ty)
    if e_m is None and (m := FLOAT.fullmatch(ty)):
        e_m = (int(m[1]), int(m[2]))
    if e_m is not None:
        u = units(1 + e_m[0] + e_m[1], own.unit)
        words = {(15, 112): ("sse", "sseup"), (15, 64): ("x87", "x87up")}
        cls = words.get(e_m, ("sse",) if e_m in FLOATS.values() else ("int",))
        return u, power_of_two(u), cls
    if m := POINTER.fullmatch(ty):
        target = int(m[1] or 0)
        if target == memory:
            u = units(own.pointer, own.unit)
            return u, own.align or power_of_two(u), ("int",)
        u = units(entries.get(target, Memory()).pointer, own.unit)
        return u, power_of_two(u), ("int",)
    raise ValueError(f"the native world cannot pass a field of type {ty}")


def merge(a: str, b: str) -> str:
    if a == b:
        return a
    if a == "none" or b == "none":
        return b if a == "none" else a
    if "memory" in (a, b):
        return "memory"
    if "int" in (a, b):
        return "int"
    if a in ("x87", "x87up") or b in ("x87", "x87up"):
        return "memory"
    return "sse"


def cleanup(words: list[str], result: bool) -> tuple[str, ...] | None:
    for i, w in enumerate(words):
        before = words[i - 1] if i else None
        if w == "memory" or (w == "x87up" and before != "x87"):
            return None
        after = words[i + 1] if i + 1 < len(words) else None
        if w == "x87" and (not result or after != "x87up"):
            return None
        if w == "sseup" and before not in ("sse", "sseup"):
            words[i] = "sse"
    return tuple(words)


def classify(fields, size, entries, memory, result) -> tuple[str, ...] | None:
    """`aggregate.classify`: the classes of each eightbyte, or `None` when
    the aggregate passes in memory."""
    if entries.get(memory, Memory()).unit != 8:
        raise ValueError("the native world passes only layouts of 8-bit units")
    if size > 16:
        return None
    words = ["none"] * ((size + 7) // 8)
    for offset, ty, count in fields:
        u, align, own = shape(ty, entries, memory)
        step = -(-u // align) * align
        for k in range(count):
            start = offset + k * step
            for byte in range(start, start + u):
                part = min((byte - start) // 8, len(own) - 1)
                words[byte // 8] = merge(words[byte // 8], own[part])
    return cleanup(words, result)


def layouts(text: str, module=None) -> dict[str, Layout | str]:
    """The top-level aggregates of the module of `text`, already read as
    `module` if given, by symbol, or why the world cannot pass one, which
    is an error only when a marker names it."""
    entries = memories(text)
    module = module or koantext.read_top_level(text)
    out = {}
    for name, attrs in module.aggregates.items():
        by = {a.split("(")[0]: arguments(a) for a in attrs if a != "field"}
        fields = []
        for a in attrs:
            if a.startswith("field("):
                args = arguments(a)
                count = int(args[2]) if len(args) > 2 else 1
                fields.append((int(args[0]), args[1], count))
        memory, size = int(by["memory"][0]), int(by["size"][0])
        align = int(by["align"][0])
        try:
            arg = classify(fields, size, entries, memory, False)
            ret = classify(fields, size, entries, memory, True)
        except ValueError as e:
            out[name] = str(e)
            continue
        out[name] = Layout(name, memory, size, align, arg, ret)
    return out


def site(attr: str) -> tuple[int, str]:
    """The operand and the layout of a call's marker `byval(i, @L)`."""
    i, name = arguments(attr)
    return int(i), name


def marking(header, found) -> tuple[tuple[Layout | None, ...], Layout | None]:
    """The layouts of the `byval` parameters and the `sret` result of a
    signature with `param_attrs` and `result_attrs`."""
    byvals = tuple(marked(a, "byval", found) for a in header.param_attrs)
    srets = [marked(a, "sret", found) for a in header.result_attrs]
    srets = [s for s in srets if s is not None]
    if srets and len(header.results) != 1:
        raise ValueError("the native world passes an sret result only alone")
    return byvals, srets[0] if srets else None


def marked(attrs: tuple[str, ...], word: str, found: dict[str, Layout]):
    """The layout that a `byval` or `sret` marker in `attrs` names."""
    for a in attrs:
        if a.startswith(word + "("):
            name = arguments(a)[0]
            if name not in found:
                raise ValueError(f"no aggregate {name} for {word}")
            if isinstance(found[name], str):
                raise ValueError(found[name])
            return found[name]
    return None


def needs(words: tuple[str, ...]) -> tuple[int, int]:
    return words.count("int"), words.count("sse")


def register_types(words: tuple[str, ...]) -> list[tuple[int, str]]:
    """The eightbyte that each register starts at and the C type that
    takes it, for an aggregate that passes in registers."""
    out = []
    for k, w in enumerate(words):
        if w == "int":
            out.append((k, "uint64_t"))
        elif w == "sse":
            up = k + 1 < len(words) and words[k + 1] == "sseup"
            out.append((k, "__float128" if up else "double"))
        elif w == "x87":
            out.append((k, "long double"))
    return out


def piece(size: int, k: int, ctype: str) -> int:
    """The bytes of the aggregate that the register from eightbyte `k`
    holds: a `long double` holds the 10 of its x87 format."""
    wide = {"__float128": 16, "long double": 10}.get(ctype, 8)
    return max(0, min(wide, size - 8 * k))


@dataclass(frozen=True)
class Passed:
    """How one parameter passes: `params` are its C parameters, and for a
    `byval` aggregate `pieces` are where each one's bytes go in it."""

    by: Layout | None
    params: tuple[tuple[str, str], ...]
    pieces: tuple[tuple[int, int, str], ...] = ()


def passed(label, types, byvals, hidden, c_type) -> tuple[list[str], list[Passed]]:
    """The declarations and parameters that take arguments of `types` as
    monk passes them, each `byval` one by its layout in `byvals`, after a
    hidden `sret` address if `hidden`."""
    shapes = [by if by is not None else t for t, by in zip(types, byvals)]
    shapes += types[len(byvals) :]
    decls, out = [], []
    for i, (t, where) in enumerate(zip(types, place(shapes, hidden))):
        by = byvals[i] if i < len(byvals) else None
        name = f"a{i}"
        if by is None:
            out.append(Passed(None, ((c_type(t), name),)))
        elif where == "regs":
            regs = [(k, ct, f"{name}_{k}") for k, ct in register_types(by.arg or ())]
            out.append(
                Passed(
                    by,
                    tuple((ct, n) for _, ct, n in regs),
                    tuple((8 * k, piece(by.size, k, ct), n) for k, ct, n in regs),
                )
            )
        else:
            decls += stack_blob(f"{label}_{name}", by)
            params = ((f"struct {label}_{name}", name),)
            out.append(Passed(by, params, ((0, by.size, name),)))
    return decls, out


def place(params, hidden: bool) -> list[str]:
    """`layout.place` for the stub's parameters: each scalar type or
    layout passes in `regs` or on the `stack`."""
    gp, sse, out = int(hidden), 0, []
    for p in params:
        if isinstance(p, Layout):
            words = p.arg
            g, s = needs(words) if words is not None else (0, 0)
            fits = words is not None and gp + g <= GP_ARGS and sse + s <= SSE_ARGS
            if p.size == 0 or fits:
                gp, sse = gp + g, sse + s
                out.append("regs")
            else:
                out.append("stack")
        elif p in ("f32", "f64"):
            out.append("regs" if sse < SSE_ARGS else "stack")
            sse += sse < SSE_ARGS
        else:
            n = 2 if p == "i128" else 1
            out.append("regs" if gp + n <= GP_ARGS else "stack")
            gp += n if gp + n <= GP_ARGS else 0
    return out


def blob(label: str, size: int, align: int | None) -> list[str]:
    """A packed structure of `size` bytes that gcc passes in memory, its
    member `x` misaligned, aligned to `align` if given."""
    if size < 3:
        raise ValueError(f"the native world cannot pass {size} bytes in memory")
    attrs = "packed" + (f", aligned({align})" if align else "")
    return [
        f"struct __attribute__(({attrs})) {label} {{",
        f"    unsigned char c; uint16_t x; unsigned char rest[{size - 3}];",
        "};",
    ]


def stack_blob(label: str, by: Layout) -> list[str]:
    """The packed structure that takes the bytes monk gives `by` on the
    stack, at the alignment it gives them there."""
    at = max(by.align, 8)
    bytes_ = -(-by.size // 8) * 8
    if bytes_ % at:
        raise ValueError(f"C cannot pass {by.name} on the stack as monk does")
    return blob(label, bytes_, at)


def returned_type(label: str, by: Layout) -> tuple[str, list[str]]:
    """The C type that gives an `sret` result back as monk takes it, and
    the lines that declare it."""
    if by.ret is None:
        return f"struct {label}", blob(label, by.size, None)
    members = register_types(by.ret)
    if not members:
        return "void", []
    lines = [f"struct {label} {{"]
    lines += [f"    {t} w{k};" for k, t in members]
    return f"struct {label}", lines + ["};"]


def give_back(label: str, by: Layout, slot: str) -> list[str]:
    """The lines that return the aggregate at the address `slot`."""
    if by.ret is None:
        return [
            f"    struct {label} back;",
            f"    memmove(&back, (const void *){slot}, sizeof back);",
            "    return back;",
        ]
    members = register_types(by.ret)
    if not members:
        return ["    return;"]
    lines = [f"    struct {label} back;", "    memset(&back, 0, sizeof back);"]
    for k, t in members:
        n = piece(by.size, k, t)
        lines.append(f"    memcpy(&back.w{k}, (const char *){slot} + {8 * k}, {n});")
    return lines + ["    return back;"]
