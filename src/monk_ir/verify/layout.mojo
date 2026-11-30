"""The rules of a module's data layout (ADR-2026-11-12-1821):
`DataLayout.Valid` and `Module.MemoriesDeclared`, in
`lean/Koan/Validation/Layout.lean`, checked as
`lean/Koan/Validation/CheckLayout.lean` checks them. The port of funk's
`verify/layout.rs`.

A valid layout declares each memory once, and each entry gives a unit and a
pointer of 1 to `LIMIT` bits, the byte order `little`, which is the only
one M1 admits, and an alignment, if any, that is a power of two no larger
than the limit. Each pointer type of each symbol table, the module's own
and each nested module's, names a memory that the module's one layout
declares: memory 0 always, and another when the layout has an entry for
it. A function, or an item of a dialect's kind, whose types name a memory
that the layout does not declare gets one diagnostic, which names the first
such memory in the order of `Func.types`: its results, its parameters,
then the values that each block defines; and then of `Func.attrTypes`: the
types that its ops carry in their attributes, op by op. Last, a function an
op of which writes values into the units of a memory whose units are not as
wide, such as a `memset` of an `i16` into memory 0, gets one diagnostic,
which names the first such memory (`unitsProblem`). Then a function an op
of which turns the pointers of a memory into integers, or back, of a width
that is not its pointers', or of a memory that the layout marks
non-integral, such as a `ptr_expose` of a `ptr` into an `i32`, gets one
diagnostic, which names the first such memory (`addrsProblem`).
"""

from std.collections import Dict, Set

from monk_ir.ir.attr import Type
from monk_ir.ir.body import BLOCK, Op
from monk_ir.ir.layout import LIMIT, LITTLE, MemLayout, memory, valid_align
from monk_ir.ir.module import Func, Module
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import OpTypes
from monk_ir.verify.diagnostic import Diagnostic


def check_entries(layout: List[MemLayout], mut out: List[Diagnostic]):
    """The rules of the layout's entries (`DataLayout.problems`): each
    entry's problems in order, then each memory declared more than once."""
    for e in layout:
        var at = String("data layout: memory ", e.mem)
        if e.mem > LIMIT:
            out.append(Diagnostic.module(String(at, " is above ", LIMIT)))
        if e.unit < 1 or e.unit > LIMIT:
            out.append(
                Diagnostic.module(
                    String(
                        at,
                        " has a unit of ",
                        e.unit,
                        " bits: a unit has 1 to ",
                        LIMIT,
                        " bits",
                    )
                )
            )
        if e.pointer < 1 or e.pointer > LIMIT:
            out.append(
                Diagnostic.module(
                    String(
                        at,
                        " has pointers of ",
                        e.pointer,
                        " bits: a pointer has 1 to ",
                        LIMIT,
                        " bits",
                    )
                )
            )
        if e.order != LITTLE:
            out.append(
                Diagnostic.module(
                    String(
                        at,
                        " is big-endian: M1 admits only little-endian memories",
                    )
                )
            )
        if e.align and not valid_align(e.align.value()):
            out.append(
                Diagnostic.module(
                    String(
                        at,
                        " aligns its pointers to ",
                        e.align.value(),
                        (
                            " units: an alignment is a power of two no larger"
                            " than "
                        ),
                        LIMIT,
                    )
                )
            )
    var seen = Set[UInt32]()
    for e in layout:
        if e.mem in seen:
            out.append(
                Diagnostic.module(
                    String(
                        "data layout: memory ",
                        e.mem,
                        " is declared more than once",
                    )
                )
            )
        seen.add(e.mem)


def missing(
    reg: Registry, layout: List[MemLayout], ty: Type
) -> Optional[UInt32]:
    """The memory that `ty` names, if the layout does not declare it."""
    var n = reg.type_memory(ty)
    if n and not memory(layout, n.value()):
        return n
    return None


def problem(sym: String, n: UInt32) -> Diagnostic:
    """The diagnostic of an item whose type names the undeclared memory
    `n`."""
    return Diagnostic.at_func(
        sym,
        String(
            "a type names memory ",
            n,
            ", which the data layout does not declare",
        ),
    )


def entry(layout: List[MemLayout], n: UInt32) -> MemLayout:
    """The entry of memory `n`, or the default entry."""
    var e = memory(layout, n)
    if e:
        return e.value().copy()
    return MemLayout.default()


def check_memories(m: Module, t: Int, reg: Registry, mut out: List[Diagnostic]):
    """The rule that the module's layout declares each memory that a type
    of the table `t` names, gives units as wide as the values that its
    functions' ops write into them, and pointers as wide as the integers
    that its functions' ops turn them into, in integral memories
    (`SymbolTable.MemoriesIn`)."""
    ref layout = m.layout
    ref items = m.items_of(t)
    var asking = List[Int]()
    for k in range(len(items)):
        match items[k]:
            case .func(f):
                var first: Optional[UInt32] = None
                for ty in f.types():
                    first = missing(reg, layout, ty)
                    if first:
                        break
                var asks = False
                for o in attr_ops(f):
                    var spec = reg.op(o.name)
                    if not spec:
                        continue
                    ref s = spec.value()
                    asks = asks or s.asks_unit_widths
                    if not first:
                        for ty in s.attr_types(s.name, o.attrs):
                            first = missing(reg, layout, ty)
                            if first:
                                break
                if first:
                    out.append(problem(f.name, first.value()))
                if asks:
                    asking.append(k)
            case _:
                pass
    for item in items:
        match item:
            case .dialect(i):
                for ty in i.types():
                    var n = missing(reg, layout, ty)
                    if n:
                        out.append(problem(i.name, n.value()))
                        break
            case _:
                pass
    for item in items:
        match item:
            case .extern_(e):
                for ty in e.types():
                    var n = missing(reg, layout, ty)
                    if n:
                        out.append(problem(e.name, n.value()))
                        break
            case _:
                pass
    for k in asking:
        match items[k]:
            case .func(f):
                var ops = List[Op]()
                for o in attr_ops(f):
                    var spec = reg.op(o.name)
                    if spec and spec.value().asks_unit_widths:
                        ops.append(o.copy())
                var q = first_width(f, ops, reg, layout, True)
                if q:
                    var n = q.value()[0]
                    var w = q.value()[1]
                    out.append(
                        Diagnostic.at_func(
                            f.name,
                            String(
                                "an op writes values of ",
                                w,
                                " bits into memory ",
                                n,
                                ", whose units have ",
                                entry(layout, n).unit,
                                " bits",
                            ),
                        )
                    )
            case _:
                pass
    for item in items:
        match item:
            case .func(f):
                var ops = List[Op]()
                for o in all_ops(f):
                    var spec = reg.op(o.name)
                    if spec and spec.value().asks_addr_widths:
                        ops.append(o.copy())
                if len(ops) == 0:
                    continue
                var q = first_width(f, ops, reg, layout, False)
                if q:
                    var n = q.value()[0]
                    var w = q.value()[1]
                    var e = entry(layout, n)
                    var message: String
                    if e.non_integral:
                        message = String(
                            "an op turns pointers of memory ",
                            n,
                            (
                                " into integers or back, but the memory is"
                                " non-integral"
                            ),
                        )
                    else:
                        message = String(
                            "an op turns pointers of memory ",
                            n,
                            " into integers of ",
                            w,
                            " bits or back, but its pointers have ",
                            e.pointer,
                            " bits",
                        )
                    out.append(Diagnostic.at_func(f.name, message^))
            case _:
                pass


def first_width(
    f: Func,
    ops: List[Op],
    reg: Registry,
    layout: List[MemLayout],
    units: Bool,
) -> Optional[Tuple[UInt32, UInt32]]:
    """The first pair of a memory and a width that one of the ops `ops` of
    `f` gives and that is bad: with `units`, `unitsProblem` over
    `Func.unitWidths`, a unit not as wide; otherwise `addrsProblem` over
    `Func.addrWidths`, a pointer not as wide or a non-integral memory. An
    op whose operands are not defined, or which does not decode, asks for
    none: the rules of ops report it."""
    var types = Dict[String, Type]()
    for p in f.params:
        if p.name not in types:
            types[p.name] = p.ty.copy()
    for part in f.body.parts():
        if part.kind != BLOCK:
            continue
        var b = f.body.block_at(part.region, part.block)
        for d in b.params:
            if d.name not in types:
                types[d.name] = d.ty.copy()
        for o in b.ops:
            for d in o.results:
                if d.name not in types:
                    types[d.name] = d.ty.copy()
    for o in ops:
        var spec = reg.op(o.name)
        if not spec:
            continue
        ref s = spec.value()
        var operands = List[Type]()
        var typed = True
        for x in o.operands:
            var t = types.get(x)
            if not t:
                typed = False
                break
            operands.append(t.value().copy())
        if not typed:
            continue
        var results = List[Type]()
        for d in o.results:
            results.append(d.ty.copy())
        var op = OpTypes(o.attrs.copy(), operands^, results^)
        try:
            _ = s.decode(s.name, op)
        except:
            continue
        var widths = s.unit_widths(s.name, op) if units else s.addr_widths(
            s.name, op
        )
        for q in widths:
            var e = entry(layout, q[0])
            var bad: Bool
            if units:
                bad = e.unit != q[1]
            else:
                bad = e.pointer != q[1] or e.non_integral
            if bad:
                return q
    return None


def all_ops(f: Func) -> List[Op]:
    """The ops of `f`'s blocks, at any depth, in the order of
    `Func.allBlocks`."""
    var out = List[Op]()
    for part in f.body.parts():
        if part.kind == BLOCK:
            for o in f.body.block_at(part.region, part.block).ops:
                out.append(o.copy())
    return out^


def attr_ops(f: Func) -> List[Op]:
    """The ops of `f`'s blocks that have attributes: the only ones that
    may carry a type or ask a unit width."""
    var out = List[Op]()
    for o in all_ops(f):
        if len(o.attrs) > 0:
            out.append(o.copy())
    return out^
