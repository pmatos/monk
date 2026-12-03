"""Stores: `store` (`decodeStore` in `lean/Koan/Core/StoreText.lean`,
`storeRule` in `lean/Koan/Core/Store.lean`, its rule in `Op.Valid` in
`lean/Koan/Core/Validation.lean`; pmatos/funk#231). The port of funk's
`dialects/core/store.rs`.

`store ORDERING [volatile] [align(A)] %v, %p` stores the `iW` `%v` through the
pointer `%p` of `ptr<N>`, to memory `N`, and gives no result; a value of
`ptr<M>` is stored as its fragments (`storePtr`; stage 4d-2b of pmatos/funk#231),
and a value of `float<e,m>` as the integer of its `1 + e + m` bits
(`storeFloat`, in `lean/Koan/Core/FloatAccess.lean`; pmatos/funk#264). Its attributes
are those of a load (`access.mojo`): the ordering, then `align(A)` when the
op gives an alignment (ADR-2026-11-14-2316). It has two operands, the
integer, pointer or float value and then the pointer, and no result. Any
other shape does not decode.

Validation accepts what it accepts of a load: the ordering `nonatomic`
and an alignment that is a power of two no larger than the data layout's
limit. With no `align(A)` the access is aligned to the natural alignment
of the value's type in memory `N`, as a load's. The op writes memory `N`
and may be UB (on a poison pointer, or an access out of bounds, to a
freed allocation, without provenance or misaligned). It reads no memory:
whether it faults depends on the allocations, not on what their units
hold. It gives no result, so it makes no poison; a poison value is stored
as poison units.
The optional `volatile` marker immediately follows the ordering. It adds
the observable effect. A volatile load requests a typed value from the
world; a volatile store reports the value written.
"""

from monk_ir.dialects.core.access import Access
from monk_ir.dialects.core.types import PTR_KIND, core_type
from monk_ir.effects import Effects, MemSet
from monk_ir.registry.spec import OpContext, OpShape, OpSpec, OpTypes


def memory(op: OpTypes) -> Optional[UInt32]:
    """The memory of the pointer `store` stores through, when it has an operand
    of any core type, then a pointer operand, and no result."""
    if len(op.operands) != 2 or len(op.results) != 0:
        return None
    var v = core_type(op.operands[0])
    var p = core_type(op.operands[1])
    if not v or not p:
        return None
    if p.value().kind != PTR_KIND:
        return None
    return p.value().a


def effects(writes: MemSet) -> Effects:
    """Writes its memory and may be UB (`Core.Op.effects`)."""
    var e = Effects.pure()
    e.writes = writes.copy()
    e.may_ub = True
    return e^


def store_access() -> Access:
    """`store nonatomic align(4) %v, %p`."""
    return Access(
        "store",
        (
            "an integer, a pointer or a float and then a pointer, and defines"
            " nothing"
        ),
        memory,
        effects,
        True,
        allows_volatile=True,
    )


def decode_store(name: String, op: OpTypes) raises -> OpShape:
    """Decodes `store` as its `Access` does."""
    return store_access().decode(op)


def check_store(name: String, cx: OpContext, op: OpTypes) raises:
    """Checks `store` as its `Access` does."""
    store_access().check(cx, op)


def store_effects(name: String, op: OpTypes) -> Effects:
    """The effects of `store`, as its `Access` gives them."""
    return store_access().effects(op)


def store() -> OpSpec:
    """`store`: writes its memory and may be UB."""
    return OpSpec("store", decode_store, store_effects).with_check(check_store)
