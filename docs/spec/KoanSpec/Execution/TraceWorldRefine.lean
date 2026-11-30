import VersoManual
import Koan.Execution.TraceWorldRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what the world gives, on traced
states that refine others, which renders `Koan.Execution.TraceWorldRefine`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What the world gives, on refined traced states: readable blocks" =>

:::moduleDocs (fingerprint := "6860897345761419276")
:::

:::readable Koan.TraceState.fromWorldPtr Koan.TraceState.fromWorldPtr_congr (fingerprint := "4055839945402316960")
*Definition: reading back a pointer the world gives.* In the traced state
$`s`, where the memory numbered $`n` is $`\mu(n)`, a pointer $`p` of the
memory numbered $`n` that the world gives reads back as:

$$`\mathrm{back}_s(n, p) = \begin{cases} p & p.\mathrm{prov} = \mathsf{none} \\ p[\mathrm{prov} := a] & p.\mathrm{prov} = h,\ s.\mathrm{escaped}_h = (\mu(n), a) \\ \mathsf{none} & \text{otherwise} \end{cases}`

It depends only on the escaped list.
:::

:::readable Koan.WorldAct.apply_isRefinedBy Koan.WorldAct.applyAll_isRefinedBy (fingerprint := "14267207573718388851")
*Theorem: the world's actions keep refinement.* For traced states
$`s \sqsubseteq s'`, when the world can take its actions on $`s'`, leaving
$`t'`, it can take them on $`s`, leaving some $`t \sqsubseteq t'`.
:::
