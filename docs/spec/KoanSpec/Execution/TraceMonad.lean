import VersoManual
import Koan.Execution.TraceMonad
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the traced layer, which renders
`Koan.Execution.TraceMonad` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The traced layer: readable blocks" =>

:::moduleDocs (fingerprint := "16554298738566418391")
:::

:::readable Koan.Paths Koan.Paths.pure_bind Koan.Paths.bind_pure Koan.Paths.bind_assoc (pin := Koan.Paths.instMonad) (pin := Koan.Paths.instLawfulMonad) (fingerprint := "9782768480606542474")
*Definition: a set of paths.* A computation of $`\mathrm{Paths}` is the set
of the ways it may end, each with a result, and has no UB of its own:
$`\mathrm{pure}(a) = \{a\}` and
$`s \mathbin{>\!\!>\!\!=} f = \{ b \mid \exists a \in s,\ b \in f(a) \}`.

*Theorem: sets of paths are a lawful monad.* `pure` then $`f` is $`f`,
$`s` then `pure` is $`s`, and binds associate.
:::

:::readable Koan.TraceEnd Koan.TraceM Koan.TraceEnd.after Koan.TraceEnd.after_nil Koan.TraceEnd.after_after (fingerprint := "470766705754498203")
*Definition: the traced layer.* A computation of the traced layer, for acts
$`A` and a state $`\sigma`, maps a state $`S` to the set of the ways it may
end: with a result, the trace $`t` it showed and the state,
$`\mathsf{ok}(x, t, S')`, or with UB, its reason and the trace it showed,
$`\mathsf{error}(r, t)`. A way of ending _after_ the trace $`t` has $`t`
before its own trace. After no trace it is as it was, and after $`t` then
$`t'` it is as after $`t \mathbin{+\!\!+} t'`.
:::

:::readable Koan.TraceM.bind_apply Koan.TraceM.pure_bind Koan.TraceM.bind_pure Koan.TraceM.bind_assoc (pin := Koan.TraceM.instMonad) (pin := Koan.TraceM.instLawfulMonad) (fingerprint := "16291565447739281311")
*Definition: sequences in the traced layer.* $`\mathrm{pure}(x)(S) =
\{\mathsf{ok}(x, [], S)\}`, which shows nothing. A sequence
$`x \mathbin{>\!\!>\!\!=} f` ends, from $`S`, in each way that $`f(a)`
ends from $`S'`, after $`t`, for each $`\mathsf{ok}(a, t, S')` of
$`x(S)`, and in each $`\mathsf{error}(r, t)` of $`x(S)`. A computation never
reads the trace shown before it.

*Theorem: the traced layer is a lawful monad.* `pure` then $`f` is $`f`,
$`x` then `pure` is $`x`, and binds associate, since a trace after two
traces is the trace after their concatenation.
:::

:::readable Koan.MonadEvent (pin := Koan.instMonadUBTraceM) (pin := Koan.instMonadEventTraceMAct) (fingerprint := "3501958650695744542")
*Definition: the event effect.* A way of computing has the event effect
when it can show the event $`e` to the world and go on with the world's
answer, $`\mathrm{emit}(e)`. In the traced layer, every world counts, so an
event may get any answer $`a`, and the computation shows the act:
$`\mathrm{emit}(e)(S) = \{ \mathsf{ok}(a, [\langle e, a\rangle], S) \mid a \}`.
UB shows nothing more and ends the path:
$`\mathrm{ub}~r\,(S) = \{\mathsf{error}(r, [])\}`.
:::

:::readable Koan.TraceM.lift Koan.TraceM.lift_pure Koan.TraceM.lift_bind Koan.MonadMorphism.trace (fingerprint := "1169087447923357404")
*Definition: the lift.* A computation $`x` of the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over the
set monad runs in the traced layer by showing nothing:

$$`\mathrm{lift}(x)(S) = \{ \mathsf{ok}(v, [], S') \mid \mathsf{ok}(v, S') \in x(S) \} \cup \{ \mathsf{error}(r, []) \mid \mathsf{ub}~r \in x(S) \}`

*Theorem: the lift is a monad morphism.* It maps `pure` to `pure`, and a
sequence to the sequence of the lifts, so it maps each computation built
from them, the interpreter's run among them.
:::

:::readable Koan.MonadMorphism.trace_keeps (pin := Koan.instMonadChoiceTraceM) (fingerprint := "3133173245117190934")
*Definition: choice in the traced layer.* A choice of $`w` bits is the lift
of a choice, and so is a choice of a NaN.

*Theorem: the lift keeps choice and UB.* It maps a choice of bits to a
choice of bits, a choice of a NaN to a choice of a NaN, and UB to UB for the
same reason.
:::

:::readable Koan.TraceEnd.mapActs Koan.TraceEnd.mapActs_after Koan.TraceM.mapActs Koan.TraceM.mapActs_pure Koan.TraceM.mapActs_bind Koan.MonadMorphism.mapActs (fingerprint := "12560735516885251843")
*Definition: mapping the acts of traces.* For $`g` that maps each act to a
list of acts, $`\mathrm{map}_g(x)` is $`x` with each trace
$`[a_1, \ldots, a_n]` replaced by $`g(a_1) \mathbin{+\!\!+} \cdots
\mathbin{+\!\!+} g(a_n)`.

*Theorem: mapping acts is a monad morphism.* It maps `pure` to `pure`, and
a sequence to the sequence of the images, since it maps a concatenation of
traces to the concatenation of their images.
:::

:::readable Koan.TraceM.mapActs_mapActs Koan.TraceM.mapActs_singleton Koan.TraceM.mapActs_lift Koan.MonadMorphism.mapActs_keeps (fingerprint := "14656457887610045464")
*Theorem: mapping acts twice.* Mapping by $`h` then by $`g` maps each act
$`a` to the image by $`g` of $`h(a)`, and mapping each act to itself
changes nothing.

*Theorem: mapping acts keeps choice and UB.* A lift shows nothing, so its
image is itself. A choice, of bits or of a NaN, is a lift, and UB shows
nothing either, so their images are themselves.
:::
