"""The rule of a global (`Global.Valid` in
`lean/Koan/Validation/Global.lean`, ADR-2026-11-09-1546), checked as
`Global.problems` in `lean/Koan/Validation/CheckGlobal.lean` checks it:
the module has its memory, its alignment is a power of two no larger than
`LIMIT`, each unit of its initializer fits its memory's unit, each address
names a global, a defined function or an external declaration of its own
table (the human's ruling of 2026-12-05 on #182 for declarations), and the
initializer takes no more units than its size. An address takes the units of one pointer of the target's
memory in the memory of the global that holds it. The numbers are
`UInt64`, so every one is within the spec's limit. The port of funk's
`verify/global.rs`.
"""

from std.collections import Dict

from monk_ir.ir.globals import Global
from monk_ir.ir.layout import LIMIT, MemLayout
from monk_ir.ir.module import Module
from monk_ir.verify.aggregate import align_ok, declared
from monk_ir.verify.diagnostic import Diagnostic


def check(m: Module, t: Int, mut out: List[Diagnostic]):
    """Checks each global of the table `t` against the module's data
    layout, as an item of `t`."""
    var named = Dict[String, UInt64]()
    ref items = m.items_of(t)
    for item in items:
        match item:
            case .global_(g):
                if g.name not in named:
                    named[g.name] = g.memory
            case _:
                pass
    if not named:
        return
    for item in items:
        match item:
            case .func(f):
                if f.name not in named:
                    named[f.name] = 0
            case .extern_(e):
                if e.name not in named:
                    named[e.name] = 0
            case _:
                pass
    for item in items:
        match item:
            case .global_(g):
                check_one(g, named, m.layout, out)
            case _:
                pass


def entry(layout: List[MemLayout], n: UInt64) -> MemLayout:
    """The entry of memory `n`, or the default entry when the layout
    declares none."""
    var e = declared(layout, n)
    if e:
        return e.value().copy()
    return MemLayout.default()


def check_one(
    g: Global,
    named: Dict[String, UInt64],
    layout: List[MemLayout],
    mut out: List[Diagnostic],
):
    """Checks one global, whose initializer targets live in the memories
    `named`."""
    if not declared(layout, g.memory):
        out.append(
            Diagnostic.at_func(
                g.name,
                String(
                    "the global lives in memory ",
                    g.memory,
                    ", which the data layout does not declare",
                ),
            )
        )
    if not align_ok(g.align):
        out.append(
            Diagnostic.at_func(
                g.name,
                String(
                    "the global is aligned to ",
                    g.align,
                    " units: an alignment is a power of two no larger than ",
                    LIMIT,
                ),
            )
        )
    var own = entry(layout, g.memory)
    var unit = own.unit
    var wide = unit if unit == UInt32.max else unit + 1
    var units: UInt128 = 0
    for p in g.init:
        match p:
            case .units(us):
                # A unit is not negative, so it is below `2^unit` exactly
                # when it is a signed value of `unit + 1` bits.
                for u in us:
                    if not u.fits_signed(wide):
                        out.append(
                            Diagnostic.at_func(
                                g.name,
                                String(
                                    "the unit ",
                                    u,
                                    " of the initializer does not fit in ",
                                    unit,
                                    " bits",
                                ),
                            )
                        )
                        break
                units += UInt128(len(us))
            case .zeros(k):
                units += UInt128(k)
            case .addr(a):
                var h = named.get(a.sym)
                if h:
                    var bits = entry(layout, h.value()).pointer
                    units += UInt128(own.bits_units(bits))
                else:
                    out.append(
                        Diagnostic.at_func(
                            g.name,
                            String(
                                "the initializer's address of @",
                                a.sym,
                                (
                                    " names no global, defined function or"
                                    " external declaration of its table"
                                ),
                            ),
                        )
                    )
    if units > UInt128(g.size):
        out.append(
            Diagnostic.at_func(
                g.name,
                String(
                    "the initializer takes ",
                    units,
                    " units, more than the global's size, ",
                    g.size,
                ),
            )
        )
