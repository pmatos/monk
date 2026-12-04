import VersoManual
import Koan.Core.FloatFlagLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on dropping fast-math flags, which
renders `Koan.Core.FloatFlagLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Dropping fast-math flags: readable blocks" =>

:::moduleDocs (fingerprint := "6643370149076435813")
:::

:::readable Koan.Core.FastMath.le_none (pin := Koan.Core.FastMath.Le) (fingerprint := "7801466565531706786")
*Theorem: no flags are among every flags.* $`\{\} \le \phi` for all
flags $`\phi`.
:::

:::readable Koan.Core.oneFloat_drop (pin := Koan.Core.oneFloat) (pin := Koan.SetM.IsRefinedBy) (fingerprint := "15669415867101580396")
*Theorem: one float, refined.* When $`t` ends, and every value of $`t` is
a value of $`s` or $`s` may give $`\mathsf{poison}`, then
$`\mathrm{one}(t)` refines $`\mathrm{one}(s)`: every way $`\mathrm{one}(t)`
ends is allowed by a way $`\mathrm{one}(s)` ends.
:::

:::readable Koan.Core.fbinValues_drop Koan.Core.funaryValue_drop Koan.Core.fmaValues_drop Koan.Core.fcmpValues_drop (pin := Koan.Core.fbinValues) (pin := Koan.Core.funaryValue) (pin := Koan.Core.fmaValues) (pin := Koan.Core.fcmpValues) (fingerprint := "15578614378459446537")
*Theorem: the rules with fewer flags.* Let $`\phi' \le \phi`. On every
operands, each value that the rule of $`\mathsf{fadd}`, $`\mathsf{fsub}`,
$`\mathsf{fmul}`, $`\mathsf{fdiv}`, $`\mathsf{frem}`, $`\mathsf{fmod}`,
$`\mathsf{fneg}`, $`\mathsf{fabs}`, $`\mathsf{sqrt}` or $`\mathsf{fma}`
gives under $`\phi'`, it gives under $`\phi`, or under $`\phi` it may
give $`\mathsf{poison}`. A poison operand gives poison under both, and
defined operands give a float result. The
$`\mathsf{i1}` of $`\mathsf{fcmp}` under $`\phi` is refined by its
$`\mathsf{i1}` under $`\phi'`: it is poison, or the same.
:::

:::readable Koan.Core.fbin_drop Koan.Core.funary_drop Koan.Core.fma_drop Koan.Core.fcmp_drop (pin := Koan.Core.Op.denote?) (fingerprint := "16908728369459461717")
*Theorem: dropping a flag refines the flagged op.* For all flags
$`\phi' \le \phi`, every format, every rounding mode and every operands $`\vec a`,

$$`\mathit{op}_{e,m}~\phi'~(\vec a) \sqsupseteq \mathit{op}_{e,m}~\phi~(\vec a)`

for $`\mathit{op}` each of $`\mathsf{fadd}`, $`\mathsf{fsub}`,
$`\mathsf{fmul}`, $`\mathsf{fdiv}`, $`\mathsf{frem}`, $`\mathsf{fmod}`,
$`\mathsf{fneg}`, $`\mathsf{fabs}`,
$`\mathsf{sqrt}`, $`\mathsf{fma}`, and $`\mathsf{fcmp}` with every
predicate: every way the op with the flags $`\phi'` may end is allowed by
a way the op with $`\phi` may end, as the section on refinement defines
it. So a pass may drop any flag. Native code, which ignores the flags,
refines the flagged op wherever it refines the op with no flags, since
$`\{\} \le \phi`.
:::
