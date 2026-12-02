"""Copies and moves: `memcpy` and `memmove` (`decodeMemCopy` in
`lean/Koan/Core/MemCopyText.lean`, `memCopyRule` in
`lean/Koan/Core/MemCopy.lean`, its rule in `Op.Valid` in
`lean/Koan/Core/Validation.lean`; pmatos/funk#234, ADR-2026-11-18-2131). The port of
funk's `dialects/core/memcopy.rs`.

`memcpy ORDERING %d, %s, %n` carries `%n` units of memory `N` from the
pointer `%s` to the pointer `%d`, both of `ptr<N>`, where `%n` is an
integer of any width read as unsigned, and gives no result; `memmove`
does the same with ranges that may overlap. The one attribute is the
ordering; there is no `align(A)`, since each access is aligned to one
unit. Pointers of two memories, an alignment and any other shape do not
decode. Each is an `Access` that takes no alignment.

Validation accepts only the ordering `nonatomic`. The op reads and
writes memory `N` and may be UB: on a poison pointer, an access out of
bounds, to a freed allocation or without provenance, and, for `memcpy`,
ranges that partly overlap, unless the length is 0, which does nothing
(the human's rulings of 2026-11-18 on pmatos/funk#234). It gives no result, so it
makes no poison.
"""

from monk_ir.dialects.core.access import Access
from monk_ir.dialects.core.types import INT_KIND, PTR_KIND, core_type
from monk_ir.effects import Effects, MemSet
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def memory(op: OpTypes) -> Optional[UInt32]:
    """The memory of the op's pointers, when it takes two pointers of one
    memory and then an integer, and has no result."""
    if len(op.operands) != 3 or len(op.results) != 0:
        return None
    var d = core_type(op.operands[0])
    var s = core_type(op.operands[1])
    var l = core_type(op.operands[2])
    if not d or not s or not l:
        return None
    if (
        d.value().kind != PTR_KIND
        or s.value().kind != PTR_KIND
        or l.value().kind != INT_KIND
        or d.value().a != s.value().a
    ):
        return None
    return d.value().a


def effects(memory: MemSet) -> Effects:
    """Reads and writes its memory, and may be UB (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.reads = memory.copy()
    e.writes = memory.copy()
    e.may_ub = True
    return e^


comptime SHAPE = (
    "two pointers of one memory and then an integer, and defines nothing"
)
"""The shape that `memcpy` and `memmove` take, in words."""


def memcpy_access() -> Access:
    """`memcpy nonatomic %d, %s, %n`."""
    return Access("memcpy", SHAPE, memory, effects, False)


def memmove_access() -> Access:
    """`memmove nonatomic %d, %s, %n`."""
    return Access("memmove", SHAPE, memory, effects, False)


def access(name: String) -> Access:
    """The `Access` of the op `name`: `memcpy` or `memmove`."""
    if name == "memcpy":
        return memcpy_access()
    return memmove_access()


def decode_copy(name: String, op: OpTypes) raises -> OpShape:
    """Decodes `memcpy` or `memmove` as its `Access` does."""
    return access(name).decode(op)


def check_copy(name: String, cx: OpContext, op: OpTypes) raises:
    """Checks `memcpy` or `memmove` as its `Access` does."""
    access(name).check(cx, op)


def copy_effects(name: String, op: OpTypes) -> Effects:
    """The effects of `memcpy` or `memmove`, as its `Access` gives them."""
    return access(name).effects(op)


def memcpy() -> OpSpec:
    """`memcpy`: reads and writes its memory, and may be UB."""
    return OpSpec("memcpy", decode_copy, copy_effects).with_check(check_copy)


def memmove() -> OpSpec:
    """`memmove`: reads and writes its memory, and may be UB."""
    return OpSpec("memmove", decode_copy, copy_effects).with_check(check_copy)
