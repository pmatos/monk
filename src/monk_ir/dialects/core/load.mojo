"""Loads: `load` (`decodeLoad` in `lean/Koan/Core/LoadText.lean`, `loadRule`
in `lean/Koan/Core/Load.lean`, its rule in `Op.Valid` in
`lean/Koan/Core/Validation.lean`; pmatos/funk#231). The port of funk's
`dialects/core/load.rs`.

`%v: iW = load ORDERING [volatile] [align(A)] %p` loads an `iW` through the pointer
`%p` of `ptr<N>`, from memory `N`, `%r: ptr<M> = load ...` loads a
pointer of memory `M` (`loadPtr`; stage 4d-2b of pmatos/funk#231), and
`%f: float<e,m> = load ...` loads a float as the integer of its
`1 + e + m` bits (`loadFloat`, in `lean/Koan/Core/FloatAccess.lean`;
pmatos/funk#264). Its attributes are those of an access (`access.mojo`), in order: the
ordering, one of the words of `orderings`; and `align(A)`, with `A` not
negative, written only when the op gives an alignment. It has one pointer
operand and one integer, pointer or float result. Any other shape does
not decode.

Validation accepts only the ordering `nonatomic`, the other orderings
being hooks for a concurrency model (ADR-2026-11-09-1542), and an
alignment that is a power of two no larger than `LIMIT`, as
`alloca`'s is. With no `align(A)` the access is aligned to the natural
alignment of `iW` or of the float's size in memory `N`, or to the
default alignment of `ptr<M>` there, as `alloca`'s. The op reads memory
`N`, may be UB (on a poison pointer, or an access out of bounds, to a
freed allocation, without provenance or misaligned) and may give poison
(units that are not an encoding of its type, as fresh memory's, or a
punned load).
The optional `volatile` marker immediately follows the ordering. It adds
the observable effect. A volatile load requests a typed value from the
world; a volatile store reports the value written.
"""

from monk_ir.dialects.core.access import Access
from monk_ir.dialects.core.types import PTR_KIND, core_type
from monk_ir.effects import Effects, MemSet
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def memory(op: OpTypes) -> Optional[UInt32]:
    """The memory of the pointer `load` loads through, when it has one pointer
    operand and one result of any core type."""
    if len(op.operands) != 1 or len(op.results) != 1:
        return None
    var p = core_type(op.operands[0])
    var r = core_type(op.results[0])
    if not p or not r:
        return None
    if p.value().kind != PTR_KIND:
        return None
    return p.value().a


def effects(reads: MemSet) -> Effects:
    """Reads its memory, may be UB and may give poison (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.reads = reads.copy()
    e.may_ub = True
    e.may_poison = True
    return e^


def load_access() -> Access:
    """`%v: i32 = load nonatomic align(4) %p`."""
    return Access(
        "load",
        "a pointer and defines an integer, a pointer or a float",
        memory,
        effects,
        True,
        allows_volatile=True,
    )


def decode_load(name: String, op: OpTypes) raises -> OpShape:
    """Decodes `load` as its `Access` does."""
    return load_access().decode(op)


def check_load(name: String, cx: OpContext, op: OpTypes) raises:
    """Checks `load` as its `Access` does."""
    load_access().check(cx, op)


def load_effects(name: String, op: OpTypes) -> Effects:
    """The effects of `load`, as its `Access` gives them."""
    return load_access().effects(op)


def load() -> OpSpec:
    """`load`: reads its memory, may be UB and may give poison."""
    return OpSpec("load", decode_load, load_effects).with_check(check_load)
