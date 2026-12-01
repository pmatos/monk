"""The remainders `frem` and `fmod` (`dialects/core/float_arith.mojo` in
`monk_ir`), at `f32` and `f64`
(`docs/decisions/x86-64-backend-lowering-floats.md#the-remainders`).

SSE has no remainder, so each op loads its operands into `%xmm0` and
`%xmm1` and calls a routine of the runtime helper `frem.s`, which the
module's own object file carries, as `fma`'s does (`farith.mojo`). The
routines run the x87 unit's `fprem1`, IEEE 754's remainder, for `frem`,
and `fprem`, C's `fmod`, for `fmod`; both are exact. A routine clobbers
only registers that System V lets a callee clobber, none of which holds
a value from one op to the next, and leaves the x87 stack empty.
"""

from monk_ir.dialects.core.types import float_format
from monk_ir.ir.body import Op

from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.lower.farith import call_routine
from monk_x86_64.lower.frem_s import FREM_S

comptime HELPER = FREM_S
"""The runtime helper: the routines that do `frem` and `fmod` at `f32`
and `f64`, as assembly, which `module` appends once to a module that
calls one."""

comptime HELPER_STACK: UInt64 = 16
"""The bytes of stack that a call of a routine of `HELPER` uses below
the caller's `%rsp`: its return address and the word it pushes."""


def helper(op: Op) -> Optional[String]:
    """The routine of `HELPER` that `op` calls, if it is `frem` or `fmod`
    at `f32` or `f64`."""
    if len(op.results) != 1:
        return None
    var f = float_format(op.results[0].ty)
    if not f:
        return None
    var single = f.value()[0] == 8 and f.value()[1] == 23
    var double = f.value()[0] == 11 and f.value()[1] == 52
    if op.name == "frem":
        if single:
            return String("__funk_rt_fremf")
        if double:
            return String("__funk_rt_frem")
    elif op.name == "fmod":
        if single:
            return String("__funk_rt_fmodf")
        if double:
            return String("__funk_rt_fmod")
    return None


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is `frem` or `fmod`."""
    if name == "frem" or name == "fmod":
        return remainder
    return None


def remainder(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: f64 = frem %a, %b`, and `fmod` likewise: a call of the
    helper's routine with `%a` in `%xmm0` and `%b` in `%xmm1`."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why(
            String(op.name, " takes two operands and defines one value")
        )
    var routine = helper(op)
    if not routine:
        raise Unlowered.why(
            "frem and fmod at f32 or f64 call the runtime helper"
        )
    call_routine(cx, op, routine.value(), op.operands, op.results[0].name)
