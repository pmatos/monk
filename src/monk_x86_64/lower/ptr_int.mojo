"""Pointers as integers: `ptr_expose` and `ptr_from_int`
(`dialects/core/ptr_int.mojo` in `monk_ir`;
`docs/decisions/x86-64-backend-lowering-memory.md#pointers-as-integers`).

A pointer is its 64-bit address, so both ops are moves: `ptr_expose`
copies the pointer's slot into its `i64` result's, and `ptr_from_int`
copies the `i64`'s slot into its pointer result's. The data layout asks
that the integer be as wide as the memory's pointers, and the backend
realises only memories of 64-bit pointers, so the integer is an `i64`;
a pointer of any other memory is reported where it is defined.

The addresses that native code gives its allocations are one address
policy of the spec for each memory: aligned, from 1, below `2^64 - 1`,
and no two live allocations overlapping. So the integer that
`ptr_expose` gives is an address that the spec may give, and a pointer
rebuilt from it, in any memory, reaches what an allocation that the
spec's resolver may pick holds: a live, exposed allocation of that memory
whose addresses, its end included, hold it. An address that none holds
gives a pointer through which every access is UB, so whatever native
code then reaches refines the spec.
"""

from monk_x86_64.lower import bitcast
from monk_x86_64.lower.cx import Lower


def lowering(name: String) -> Optional[Lower]:
    """`%a: i64 = ptr_expose %p` and `%q: ptr<N> = ptr_from_int %a`: the
    operand's slot, copied to the result's, as a bit cast copies it."""
    if name == "ptr_expose" or name == "ptr_from_int":
        return bitcast.copy
    return None
