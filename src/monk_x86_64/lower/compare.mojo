"""Comparison and selection: `icmp` and `select`
(`dialects/core/compare.mojo` in `monk_ir`).

`icmp` reads its operands whole, so it first extends each from `N` bits
to 64 with `extend`: by sign for the signed predicates, and by zero for
the unsigned ones and for `eq` and `ne`
(`docs/decisions/x86-64-backend.md#values-and-widths`). Then one `cmpq`
and the predicate's `setCC` write the result, `0` or `1`, to `%al`, and
`%rax` is stored. Bit 0 of the slot is the `i1`; the bits above it, which
keep `%a`'s from bit 8 up, are unspecified, as every value's are.

`select` tests bit 0 of its condition and nothing above it, and keeps its
first value or moves in its second with one `cmovzq`, with no branch
(`docs/decisions/x86-64-backend-lowering.md#select`). The low `N` bits of
the chosen slot are the result. Neither op is ever UB, and native code
holds no poison (ADR-2026-10-30-2248): where the source gives poison,
from a poison operand of `icmp` or a poison condition or chosen value of
`select`, any value of the type refines it.

At `i128` (`docs/decisions/x86-64-backend-lowering.md#lowering-i128`),
`eq` and `ne` `xorq` each half of `%a` with `%b`'s and `orq` the two: the
result is zero when the values are equal. Every other predicate is one of
`<` and `>=`, signed or unsigned, of `%a` and `%b` or of `%b` and `%a`:
`cmpq` of the low halves and `sbbq` of the high ones leave the flags of
the whole 128-bit subtraction but its zero flag, so `setl`, `setge`,
`setb` or `setae` reads them. `select` moves in each half of its second
value with a `cmovzq` of its own.
"""

from monk_ir.ir.attr import WORD
from monk_ir.ir.body import Op

from monk_x86_64.asm import Reg
from monk_x86_64.lower.cx import Cx, Lower, Unlowered, is_pair
from monk_x86_64.width import PAIR, Ext, extend


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op `name` if it compares or selects."""
    if name == "icmp":
        return icmp
    if name == "select":
        return select
    return None


@fieldwise_init
struct Predicate(Copyable, Movable):
    """How `icmp` reads its operands under a predicate, and the `setCC`
    that writes whether it holds."""

    var ext: Ext
    """How each operand is extended to 64 bits."""
    var set: String
    """The `setCC` that writes whether the predicate holds after
    `cmpq %b, %a`."""


def predicate(p: String) -> Optional[Predicate]:
    """How `icmp` reads its operands under each predicate, and the `setCC`
    that writes whether the predicate holds after `cmpq %b, %a`."""
    if p == "eq":
        return Predicate(Ext.Zero, "sete")
    if p == "ne":
        return Predicate(Ext.Zero, "setne")
    if p == "slt":
        return Predicate(Ext.Sign, "setl")
    if p == "sle":
        return Predicate(Ext.Sign, "setle")
    if p == "sgt":
        return Predicate(Ext.Sign, "setg")
    if p == "sge":
        return Predicate(Ext.Sign, "setge")
    if p == "ult":
        return Predicate(Ext.Zero, "setb")
    if p == "ule":
        return Predicate(Ext.Zero, "setbe")
    if p == "ugt":
        return Predicate(Ext.Zero, "seta")
    if p == "uge":
        return Predicate(Ext.Zero, "setae")
    return None


def icmp(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: i1 = icmp p %a, %b`: whether `p` holds of `%a` and `%b`."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why("icmp takes two operands and defines one value")
    if len(op.attrs) != 1 or op.attrs[0].kind() != WORD:
        raise Unlowered.why("icmp has one attribute, its predicate")
    var p = op.attrs[0].text()
    var found = predicate(p)
    if not found:
        raise Unlowered.why(String("icmp has no predicate ", p))
    var ext = found.value().ext
    var set = found.value().set
    ref a = op.operands[0]
    ref b = op.operands[1]
    ref r = op.results[0]
    _ = cx.width(r.name)
    var w = cx.width(a)
    if w == PAIR:
        return icmp_pair(cx, op, p)
    cx.load(Reg.Rax, a)
    extend(cx.asm, ext, w, Reg.Rax)
    cx.load(Reg.Rcx, b)
    extend(cx.asm, ext, w, Reg.Rcx)
    cx.asm.ins("cmpq", String(Reg.Rcx.q(), ", ", Reg.Rax.q()))
    cx.asm.ins(set, Reg.Rax.at(8))
    cx.store(r.name, Reg.Rax)


def icmp_pair(mut cx: Cx, op: Op, p: String) raises Unlowered:
    """`icmp` at `i128`, by the predicate `p`."""
    if len(op.operands) != 2 or len(op.results) != 1:
        raise Unlowered.why("icmp takes two operands and defines one value")
    ref a = op.operands[0]
    ref b = op.operands[1]
    ref r = op.results[0]
    var rax = Reg.Rax.q()
    var rdx = Reg.Rdx.q()
    if p == "eq" or p == "ne":
        var set = "sete" if p == "eq" else "setne"
        cx.load_pair(Reg.Rax, Reg.Rdx, a)
        var sb = cx.slot(b)
        cx.asm.ins("xorq", String(sb, ", ", rax))
        cx.asm.ins("xorq", String(sb.high(), ", ", rdx))
        cx.asm.ins("orq", String(rdx, ", ", rax))
        cx.asm.ins(set, Reg.Rax.at(8))
        return cx.store(r.name, Reg.Rax)
    # Whether the predicate swaps its operands, and the `setCC` that reads
    # `x < y` or `x >= y` after `x - y`.
    var swap: Bool
    var set: String
    if p == "slt":
        swap, set = False, "setl"
    elif p == "sge":
        swap, set = False, "setge"
    elif p == "sgt":
        swap, set = True, "setl"
    elif p == "sle":
        swap, set = True, "setge"
    elif p == "ult":
        swap, set = False, "setb"
    elif p == "uge":
        swap, set = False, "setae"
    elif p == "ugt":
        swap, set = True, "setb"
    elif p == "ule":
        swap, set = True, "setae"
    else:
        raise Unlowered.why(String("icmp has no predicate ", p))
    var x = b if swap else a
    var y = a if swap else b
    cx.load_pair(Reg.Rax, Reg.Rdx, x)
    var sy = cx.slot(y)
    cx.asm.ins("cmpq", String(sy, ", ", rax))
    cx.asm.ins("sbbq", String(sy.high(), ", ", rdx))
    cx.asm.ins(set, Reg.Rax.at(8))
    cx.store(r.name, Reg.Rax)


def select(mut cx: Cx, op: Op) raises Unlowered:
    """`%r: iN = select %c, %a, %b`: `%a` when bit 0 of `%c` is set, and
    `%b` when it is clear."""
    if len(op.operands) != 3 or len(op.results) != 1:
        raise Unlowered.why("select takes three operands and defines one value")
    ref c = op.operands[0]
    ref a = op.operands[1]
    ref b = op.operands[2]
    ref r = op.results[0]
    if is_pair(cx, op):
        cx.load(Reg.Rcx, c)
        cx.load_pair(Reg.Rax, Reg.Rdx, a)
        var sb = cx.slot(b)
        cx.asm.ins("testb", String("$1, ", Reg.Rcx.at(8)))
        cx.asm.ins("cmovzq", String(sb, ", ", Reg.Rax.q()))
        cx.asm.ins("cmovzq", String(sb.high(), ", ", Reg.Rdx.q()))
        return cx.store_pair(r.name, Reg.Rax, Reg.Rdx)
    _ = cx.width(r.name)
    cx.load(Reg.Rcx, c)
    cx.load(Reg.Rax, a)
    var sb = cx.slot(b)
    cx.asm.ins("testb", String("$1, ", Reg.Rcx.at(8)))
    cx.asm.ins("cmovzq", String(sb, ", ", Reg.Rax.q()))
    cx.store(r.name, Reg.Rax)
