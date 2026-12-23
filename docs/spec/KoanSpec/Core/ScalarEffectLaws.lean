import VersoManual
import Koan.Core.ScalarEffectLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core dialect's effect
obligations, which renders `Koan.Core.ScalarEffectLaws` (ADR-2026-11-05-2012).
Each block explains declarations of that module and pins their
fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Scalar effect obligations" =>

:::moduleDocs (fingerprint := "5407149389550236513")
:::

:::readable Koan.Core.Op.neverUB_all (pin := Koan.Core.Op.effects) (pin := Koan.NeverUBSetM) (fingerprint := "2243664149299388903")
*Theorem: each core op that does not declare may-UB never ends in UB in
the set monad.*
Every core op but $`\mathsf{sdiv}`, $`\mathsf{udiv}`, $`\mathsf{srem}`,
$`\mathsf{urem}`, $`\mathsf{cond\_br}`, $`\mathsf{unreachable}`, and
the loads and stores of an integer, a pointer or a float, and
$`\mathsf{memcpy}`, $`\mathsf{memmove}`, $`\mathsf{memset}`,
$`\mathsf{ptr\_expose}` and $`\mathsf{call\_indirect}`, which declare may-UB,
never ends
in UB, at every width. Each rule gives its result at once,
$`\mathsf{freeze}`, the float arithmetic and the conversions from
integers and between formats after choosing bits, and $`\mathsf{br}` and
$`\mathsf{ret}` go to their successor or return. $`\mathsf{call}` has no
rule of its own, and
$`\mathsf{alloca}`, $`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`,
$`\mathsf{funcaddr}` and $`\mathsf{ptr\_from\_int}` none in the set monad, so none of them has an
outcome by one.
:::

:::readable Koan.Core.defined₁ Koan.Core.defined₂ Koan.Core.not_any_of_ne (pin := Koan.HVector.Any) (pin := Koan.Core.Ty.IsPoison) (fingerprint := "13009471284999187572")
*Theorems: defined operands hold values.* An operand vector of one or two
integers with no poison element holds values: $`(v)` is
$`(\mathsf{value}~x)` for some $`x`, and $`(v_1, v_2)` is
$`(\mathsf{value}~x, \mathsf{value}~y)`. A vector of one integer that is
not poison has no poison element.
:::

:::readable Koan.Core.defined₂Float Koan.Core.not_any_of_ne_float (pin := Koan.HVector.Any) (pin := Koan.Core.Ty.IsPoison) (fingerprint := "13556218622886724968")
*Theorems: defined float operands hold values.* An operand vector of two
floats of one format with no poison element holds values,
$`(\mathsf{value}~x, \mathsf{value}~y)`; and a vector of one float that
is not poison has no poison element. The proofs for $`\mathsf{fcmp}` and
the float $`\mathsf{const}` use them, as those for $`\mathsf{icmp}` and
the integer $`\mathsf{const}` use the theorems above.
:::

:::readable Koan.Core.ruleOfEv_divEv_defined (pin := Koan.Core.divEv) (pin := Koan.Core.ruleOfEv) (fingerprint := "3042999112661136451")
*Theorem: a division whose quotient is defined makes no poison.* If the
quotient $`q(x, y)` is a value for all $`x` and $`y`, then on two values
$`\mathsf{value}~x` and $`\mathsf{value}~y` the division with that
quotient, when it gives a result, gives a value.
:::

:::readable Koan.Core.flags_none (fingerprint := "7326232039113785038")
*Theorem: an instance of $`\mathsf{add}`, $`\mathsf{sub}` or
$`\mathsf{mul}` that does not declare $`\mathsf{mayPoison}` has no flags.*
Its flags $`f` are neither $`\mathsf{nuw}` nor $`\mathsf{nsw}`.
:::

:::readable Koan.Core.Op.makesNoPoison_all (pin := Koan.Core.Op.effects) (pin := Koan.MakesNoPoisonSetM) (fingerprint := "5447124787638884000")
*Theorem: each core op that does not declare $`\mathsf{mayPoison}` makes no
poison in the set monad.* On operands with no poison, $`\mathsf{const}`, $`\mathsf{add}`,
$`\mathsf{sub}` and $`\mathsf{mul}` without flags, $`\mathsf{sdiv}` and
$`\mathsf{udiv}` without $`\mathsf{exact}`, $`\mathsf{srem}`,
$`\mathsf{urem}`, the bitwise ops, $`\mathsf{icmp}`,
$`\mathsf{select}`, the width changes, $`\mathsf{freeze}`, the float
$`\mathsf{const}`, $`\mathsf{fcmp}` and the float arithmetic without
$`\mathsf{nnan}` and $`\mathsf{ninf}`, the bit casts, the conversions from integers, the conversions between formats and $`\mathsf{ptradd}` give defined results, at every width and format. $`\mathsf{select}` chooses one of its defined operands,
$`\mathsf{freeze}` gives bits, and a float op's NaN, and a zero of either
sign under $`\mathsf{nsz}`, are defined bits too: without those two
flags no operand breaks a flag. $`\mathsf{call}` and $`\mathsf{call\_indirect}`
give no result by a rule of their own, $`\mathsf{alloca}`, the stores of an integer, a pointer or
a float, $`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and
moves, the fills, $`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}`
none in the set monad, and the terminators give none. The loads of
an integer, a pointer or a float declare $`\mathsf{mayPoison}`, so the
obligation asks nothing of them.
:::

:::readable Koan.Core.Op.notControl_all (pin := Koan.Core.Op.effects) (fingerprint := "15212272926518673238")
*Theorem: each core op that does not declare $`\mathsf{control}` is not a
terminator.* The core terminators are $`\mathsf{br}`,
$`\mathsf{cond\_br}`, $`\mathsf{ret}`, $`\mathsf{unreachable}` and the two
tail calls, and each declares $`\mathsf{control}`.
:::
