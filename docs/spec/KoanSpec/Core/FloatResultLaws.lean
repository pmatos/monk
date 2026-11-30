import VersoManual
import Koan.Core.FloatResultLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what a float result may be, which
renders `Koan.Core.FloatResultLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Float result obligations: readable blocks" =>

:::moduleDocs (fingerprint := "11350615963799324151")
:::

:::readable Koan.Core.anyNaN_iff Koan.Core.anySign_iff Koan.Core.flipSign_zero (pin := Koan.Core.anyNaN) (pin := Koan.Core.anySign) (fingerprint := "5395546598768860458")
*Theorem: the choices of a NaN and of a sign.* In the set monad,
$`\mathrm{anynan}_{e,m}` ends with a value $`v` exactly when
$`v = \mathrm{nan}_{e,m}(c)` for some $`c \in \mathbb{B}^{m+1}`, and
$`\mathrm{anysign}_{e,m}(b)` exactly when $`v = \mathrm{flip}_{e,m}(c, b)`
for some bit $`c`. Flipping by $`c = 0` keeps $`b`.
:::

:::readable Koan.Core.operandsBreak_eq_false Koan.Core.operandsBreak_mono (pin := Koan.Core.operandsBreak) (fingerprint := "4961159197841076549")
*Theorem: breaking the flags.* No operand breaks flags that may not make
poison. Operands that break flags $`\phi'` break every $`\phi` with
$`\phi' \le \phi`.
:::

:::readable Koan.Core.Ends Koan.Core.pure_ends (fingerprint := "15918274245674971491")
*Definition: a computation that ends.* A computation of the set monad
_ends_ when it has at least one way to end, and each way it ends is a
value, never UB. A $`\mathsf{pure}` computation ends.
:::

:::readable Koan.Core.flagResult_ok Koan.Core.flagResult_some Koan.Core.floatResult_ok Koan.Core.floatResult_ends (pin := Koan.Core.flagResult) (pin := Koan.Core.floatResult) (fingerprint := "12940857985163231518")
*Theorem: a float result ends.* For every format, every operation of the
model and all flags $`\phi`, $`\mathrm{result}^\phi_{e,m}` ends, and so
does $`\mathrm{flag}_\phi`. Each way either ends is a value, and when
$`\phi` may not make poison it is defined bits: the model's, a NaN, or a
zero of either sign.
:::

:::readable Koan.Core.floatResult_defined (fingerprint := "5563032581279747630")
*Theorem: a float result without flags is defined.* With no flags,
$`\mathrm{result}^{\emptyset}_{e,m}` ends only with defined bits, since
no flag may make poison. The conversions build their results this way.
:::

:::readable Koan.Core.flagResult_drop Koan.Core.floatResult_drop (pin := Koan.Core.FastMath.Le) (fingerprint := "9350795346055256020")
*Theorem: a flag only adds results.* Let $`\phi' \le \phi`. Every value
$`v` that $`\mathrm{result}^{\phi'}_{e,m}` may give on operands,
$`\mathrm{result}^{\phi}_{e,m}` may give on them too, or it may give
$`\mathsf{poison}`; and the same holds of $`\mathrm{flag}_{\phi'}` and
$`\mathrm{flag}_\phi`.

The cases follow the rule. Operands that break $`\phi` give poison. Else
they break $`\phi'` neither. A NaN result is poison under $`\phi` with
$`\mathsf{nnan}`; else $`\phi'` lacks it too, and both choose any NaN. An
infinity under $`\mathsf{ninf}` in $`\phi` is poison. Else, a zero under
$`\mathsf{nsz}` in $`\phi'` is a zero of either sign under $`\phi` as
well, and a value that $`\phi'` keeps is the choice $`c = 0` of
$`\mathrm{anysign}` when $`\phi` sets $`\mathsf{nsz}`.
:::

:::readable Koan.Core.anyNaN_map Koan.Core.anySign_map Koan.Core.flagResult_map Koan.Core.floatResult_map (pin := Koan.MonadMorphism.KeepsChoiceUB) (fingerprint := "5964123669177812523")
*Theorem: a float result in another monad.* For every monad morphism
$`\varphi` that
{ref "The-koan-specification--Execution--Monad-morphisms"}[keeps choice and UB],
$`\varphi` maps any NaN, a value of either sign, $`\mathrm{flag}_\phi` and
$`\mathrm{result}^\phi_{e,m}` in one monad to the same in the other: the
choice of a NaN is a choice of $`m + 1` bits in both, and the choice of a
zero's sign one bit. So run in the tree of choices that `koan-ref run`
computes in, $`\mathrm{result}^\phi_{e,m}` has the set monad's result as
its set.
:::
