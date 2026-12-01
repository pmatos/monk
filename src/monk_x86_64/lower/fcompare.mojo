"""Float comparison: `fcmp` (`dialects/core/compare.mojo` in `monk_ir`),
at `f32` and `f64`
(`docs/decisions/x86-64-backend-abi.md#floats-in-sse-registers`).

`movss` or `movsd` loads each operand from its slot into `%xmm0` and
`%xmm1`, and one `ucomiss` or `ucomisd` compares them. It sets the flags
as an unsigned integer comparison would, `ZF` for equal and `CF` for
below, and sets all three of `ZF`, `PF` and `CF` when the pair is
unordered, so when either operand is a NaN, whatever its payload or
sign. `-0` and `+0` compare equal. Each predicate then reads the flags
with one `setCC` into `%al`, or two joined with `andb` or `orb`:

* `ogt` and `oge` are `seta` and `setae` of `%a` against `%b`, false on
  an unordered pair; `olt` and `ole` are the same with the operands
  swapped.
* `ult` and `ule` are `setb` and `setbe`, true on an unordered pair;
  `ugt` and `uge` are the same with the operands swapped.
* `ueq` is `sete` and `one` is `setne`, since an unordered pair sets
  `ZF`. `oeq` needs `ZF` set and `PF` clear, so it is `sete` and
  `setnp`; `une` is `setne` or `setpe`.
* `ord` is `setnp`, and `uno` is `setpe`.

`%rax` is stored. Bit 0 of the slot is the `i1`, and the bits above it
are unspecified, as for `icmp`. `fcmp` is never UB, and native code holds
no poison (ADR-2026-10-30-2248). The comparison raises no exception that
a program sees: M1 has no floating-point exceptions.
"""

from monk_ir.ir.attr import WORD
from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered
from monk_x86_64.width import Class


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it is a float comparison."""
    if name == "fcmp":
        return fcmp
    return None


@fieldwise_init
struct Reading(Copyable, Movable):
    """How `fcmp` tests a predicate: whether it swaps its operands, and the
    `setCC`s whose results it joins, with the join, after
    `ucomis %b, %a`."""

    var swap: Bool
    """Whether the operands are compared the other way round."""
    var sets: List[String]
    """The `setCC`s, one or two."""
    var join: String
    """`andb` or `orb` for two `setCC`s, and empty for one."""


def predicate(p: String) -> Optional[Reading]:
    """How `fcmp` tests the predicate `p`, if it is one."""
    if p == "oeq":
        return Reading(False, ["sete", "setnp"], "andb")
    if p == "one":
        return Reading(False, ["setne"], "")
    if p == "olt":
        return Reading(True, ["seta"], "")
    if p == "ole":
        return Reading(True, ["setae"], "")
    if p == "ogt":
        return Reading(False, ["seta"], "")
    if p == "oge":
        return Reading(False, ["setae"], "")
    if p == "ord":
        return Reading(False, ["setnp"], "")
    if p == "ueq":
        return Reading(False, ["sete"], "")
    if p == "une":
        return Reading(False, ["setne", "setpe"], "orb")
    if p == "ult":
        return Reading(False, ["setb"], "")
    if p == "ule":
        return Reading(False, ["setbe"], "")
    if p == "ugt":
        return Reading(True, ["setb"], "")
    if p == "uge":
        return Reading(True, ["setbe"], "")
    if p == "uno":
        return Reading(False, ["setpe"], "")
    return None


def fcmp(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: i1 = fcmp p %a, %b`: whether `p` holds of `%a` and `%b`."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why("fcmp takes two operands and defines one value")
    ref a = op.operands[0]
    ref b = op.operands[1]
    ref r = op.results[0]
    # The predicate is the last attribute, after any fast-math flags, which
    # the lowering ignores: native code refines the flagged op.
    var n = len(op.attrs)
    if n == 0 or op.attrs[n - 1].kind() != WORD:
        raise Unlowered.why("fcmp has its predicate as its last attribute")
    var p = op.attrs[n - 1].text()
    var reading = predicate(p)
    if not reading:
        raise Unlowered.why(String("fcmp has no predicate ", p))
    ref t = reading.value()
    _ = cx.width(r.name)
    if cx.class_(a) != Class.Sse:
        raise Unlowered.why("fcmp compares floats")
    var w = cx.width(a)
    var mov: String
    var ucomis: String
    if w == 32:
        mov = "movss"
        ucomis = "ucomiss"
    elif w == 64:
        mov = "movsd"
        ucomis = "ucomisd"
    else:
        raise Unlowered.why(
            String("fcmp compares f32 or f64, not a value of ", w, " bits")
        )
    var sa = cx.slot(a)
    var sb = cx.slot(b)
    cx.asm.ins(mov, String(sa, ", %xmm0"))
    cx.asm.ins(mov, String(sb, ", %xmm1"))
    if t.swap:
        cx.asm.ins(ucomis, "%xmm0, %xmm1")
    else:
        cx.asm.ins(ucomis, "%xmm1, %xmm0")
    var regs = [Reg.Rax, Reg.Rcx]
    for i in range(min(len(t.sets), len(regs))):
        cx.asm.ins(t.sets[i], regs[i].at(8))
    if len(t.sets) == 2:
        cx.asm.ins(t.join, String(Reg.Rcx.at(8), ", ", Reg.Rax.at(8)))
    cx.store(r.name, Reg.Rax)
