"""The runtime helpers that ops call
(`docs/decisions/x86-64-backend-lowering.md#division-at-i128`).

A helper is assembly that the module's own object file carries: each of
its routines is a local `__funk_rt_` symbol, which no koan function's
symbol is, so it clashes with nothing, the host's C library included.
The module's text ends with each helper that one of its ops calls, once.

funk's helpers belong to the families `div`, `farith`, `frem` and
`memops`, in that order. Each of those families adds its entry to
`helpers` when its file joins `lower/`.
"""

from monk_ir.ir.body import Op

from monk_x86_64.asm import Asm
from monk_x86_64.lower import div, farith, frem, memops


@fieldwise_init
struct Helper(Copyable, Movable):
    """A runtime helper: the routine of it that an op calls, if any, its
    code, and the bytes of stack that a call of one of its routines uses
    below the caller's `%rsp`."""

    var routine: def(Op) thin -> Optional[String]
    """The routine of the helper that an op calls, if it calls one."""
    var code: String
    """The helper's assembly."""
    var stack: UInt64
    """The stack that a call of one of its routines uses."""


def helpers() -> List[Helper]:
    """Every runtime helper of the families in `lower/`, in funk's order:
    the one that divides at `i128`, the one that does `fma` at `f32` and
    `f64`, the one that does `frem` and `fmod` there, and funk's own
    `memcpy`, `memmove` and `memset`."""
    return [
        Helper(div.helper, div.HELPER, div.HELPER_STACK),
        Helper(farith.helper, farith.HELPER, farith.HELPER_STACK),
        Helper(frem.helper, frem.HELPER, frem.HELPER_STACK),
        Helper(memops.helper, memops.HELPER, memops.HELPER_STACK),
    ]


def unused() -> List[Bool]:
    """Which helpers a function or module calls, in `helpers` order: none
    yet."""
    return List[Bool](length=len(helpers()), fill=False)


def helper_stack() -> UInt64:
    """The most stack that a call of a routine of any runtime helper uses
    below the caller's `%rsp`."""
    var most: UInt64 = 0
    for h in helpers():
        most = max(most, h.stack)
    return most


def mark(op: Op, mut used: List[Bool]) -> Bool:
    """Marks in `used` each helper whose routine `op` calls, and says
    whether there is one."""
    var any = False
    var all = helpers()
    for i in range(len(all)):
        if all[i].routine(op):
            used[i] = True
            any = True
    return any


def append(mut asm: Asm, used: List[Bool]):
    """Appends to `asm` the code of each helper in `used`."""
    var all = helpers()
    for i in range(len(all)):
        if used[i]:
            asm.raw(all[i].code)
