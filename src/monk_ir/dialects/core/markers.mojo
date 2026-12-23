"""The core's markers of a call's aggregates, `byval(@L)` and `sret(@L)`
(#53, ADR-2026-11-09-1550): the port of `lean/Koan/Core/CallMarkers.lean`
and of the signature rule of `lean/Koan/Core/SigAttrs.lean`.

A place of a signature of type `ptr<N>` carries `byval(@L)` on a parameter
or `sret(@L)` on a function's only result (the human's ruling Q3 A of
2026-12-05 on #53), where `@L` names a layout of the function's table over
the memory `N`. A marked place may read, write, allocate and free in the
memory `N` and may end in UB; it gives no poison, since the pointer a
callee receives and the one a call gives point at the copies.
"""

from monk_ir.effects import Effects, MemSet
from monk_ir.ir.attr import SYM, Attr, Type
from monk_ir.ir.module import SymbolTable
from monk_ir.registry.spec import SigPlace

comptime BYVAL = "byval"
"""The marker of a parameter that passes an aggregate by value."""

comptime SRET = "sret"
"""The marker of a result that comes back as an aggregate by value."""


def marked_layout(attrs: List[Attr], word: StringSpan) -> Optional[String]:
    """The layout `L` that the attributes name when they are exactly the
    one marker `word(@L)` (`markedLayout?`), and `None` otherwise."""
    if len(attrs) != 1:
        return None
    var args = attrs[0].app_args(word)
    if not args or len(args.value()) != 1:
        return None
    ref a = args.value()[0]
    if a.kind() != SYM:
        return None
    return a.text()


def copy_marked(attrs: List[Attr]) -> Bool:
    """Whether the place holds a marker of a copy (`copyMarked`)."""
    return Bool(marked_layout(attrs, BYVAL)) or Bool(marked_layout(attrs, SRET))


def layout_over(
    symbols: SymbolTable, memory: UInt32, name: Optional[String]
) -> Bool:
    """Whether the marker names a layout of the table over the memory
    `memory` (`layoutOver`)."""
    if not name:
        return False
    var l = symbols.layout(name.value())
    return Bool(l) and l.value().memory == UInt64(memory)


def ptr_sig_attrs(
    memory: UInt32, attrs: List[Attr], place: SigPlace, symbols: SymbolTable
) -> Bool:
    """The rule of `Ty.sigAttrsAllowed` for a nonempty list of attributes
    on a place of type `ptr<memory>`: `byval(@L)` on a parameter, and
    `sret(@L)` on the only result, for a layout `@L` of the table over the
    pointer's memory."""
    if not place.is_result():
        return layout_over(symbols, memory, marked_layout(attrs, BYVAL))
    if place.results.value() != 1:
        return False
    return layout_over(symbols, memory, marked_layout(attrs, SRET))


def ptr_place_effects(memory: UInt32, attrs: List[Attr]) -> Effects:
    """The effects of a place of type `ptr<memory>` (`placeEffects`): a
    marked one may read, write and allocate in its memory and may end in
    UB; an unmarked one declares none."""
    if not copy_marked(attrs):
        return Effects.pure()
    var e = Effects.pure()
    var n = String(memory)
    e.reads = MemSet.these([n])
    e.writes = MemSet.these([n])
    e.allocates = MemSet.these([n])
    e.may_ub = True
    return e^
