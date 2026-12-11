import VersoManual
import Koan.Execution.Morphism
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on monad morphisms, which renders
`Koan.Execution.Morphism` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Monad morphisms: readable blocks" =>

:::moduleDocs (fingerprint := "11695165846930108919")
:::

:::readable Koan.MonadMorphism (fingerprint := "16971032302022782573")
*Definition: a translation between two readings of computations.* The
{ref "The-koan-specification--Execution--The-interpreter"}[interpreter]
builds a run from a few steps: end at once with a value $`a`, written
$`\mathrm{pure}(a)`; run $`x`, then $`g` on its value, written
$`x \mathbin{>\!\!>\!\!=} g`; and apply a function $`h` to the value of
$`x`, written $`\mathrm{map}_h(x)`. A _monad_ is one way to
give these steps a meaning, such as the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[set monad],
where a computation is the set of the ways it may end, or the
{ref "The-koan-specification--Execution--Choice-trees"}[tree of choices].

A _monad morphism_ $`\varphi` from a monad $`m` to a monad $`n` maps each
computation $`x` of $`m`, of any type, to a computation $`\varphi(x)` of
$`n` of the same type, and keeps the three steps:

$$`\varphi(\mathrm{pure}(a)) = \mathrm{pure}(a)`

$$`\varphi(x \mathbin{>\!\!>\!\!=} g) = \varphi(x) \mathbin{>\!\!>\!\!=} (a \mapsto \varphi(g(a)))`

$$`\varphi(\mathrm{map}_h(x)) = \mathrm{map}_h(\varphi(x))`

So translating a run step by step gives the same as translating the whole
run, which is what lets the next theorems carry the run in one monad over
to the run in the other.
:::

:::readable Koan.MonadMorphism.except (fingerprint := "730807755879217193")
*Definition: a translation keeps errors.* A run's paths may also end
_stuck_, an error that the interpreter carries beside the monad's own
ways to end. For every set $`E` of errors, a monad morphism $`\varphi`
from $`m` to $`n` gives one from computations of $`m` whose paths may
also end with an error of $`E` to such computations of $`n`: it
translates the computation, and each path that ends with an error ends
with the same error after it.
:::

:::readable Koan.MonadMorphism.except_liftExcept Koan.MonadMorphism.except_lift (fingerprint := "16533944829470239104")
*Theorem: lifted steps translate as they are.* Two steps in the proofs
below. A step that ends at once, with an error or with a value, is
unchanged by the translation that keeps errors. And a computation $`x` of
$`m`, lifted to one whose paths may also end with an error, translates to
$`\varphi(x)`, lifted the same way.
:::

:::readable Koan.MonadMorphism.map_bind_pure (fingerprint := "4672990927568278613")
*Theorem: a morphism maps a result computed from another.* For every monad
morphism $`\varphi` from $`m` to $`n`, if $`\varphi(x) = y`, then for
every function $`g`, $`\varphi` maps the computation that runs $`x` and
ends with $`g` of its result to the computation that runs $`y` and ends
with $`g` of its result.
:::

:::readable Koan.MonadMorphism.KeepsChoiceUB (fingerprint := "1941845507823868301")
*Definition: a translation that keeps choice and UB.* For monads $`m` and
$`n` with the
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[choice and UB effects],
a monad morphism $`\varphi` from $`m` to $`n` _keeps choice and UB_ when,
for every width $`w`, format $`(e, m')` and reason $`r`,
$`\varphi(\mathrm{choose}^m~w) = \mathrm{choose}^n~w`,
$`\varphi(\mathrm{choose}_{\mathrm{nan}}^m~(e, m')) = \mathrm{choose}_{\mathrm{nan}}^n~(e, m')` and
$`\varphi(\mathsf{ub}^m~r) = \mathsf{ub}^n~r`. An op rule written once for
any monad with these effects then means in $`n` what $`\varphi` makes of
it in $`m`.
:::

:::readable Koan.MonadMorphism.MapsFrame Koan.MonadMorphism.except_inFrame Koan.MonadMorphism.except_inTail Koan.MonadMorphism.except_callWith Koan.MonadMorphism.except_callBody Koan.MonadMorphism.except_tailBody (pin := Koan.MonadFrame) (pin := Koan.inFrame) (fingerprint := "13828617530442849285")
*Definition: a translation that keeps frames.* Both monads run a call in
a frame of their own, by their
{ref "The-koan-specification--Execution--The-frame-effect"}[frame effect].
A monad morphism $`\varphi` from $`m` to $`n` _keeps frames_ when, for
every computation $`x` of $`m`,

$$`\varphi(\mathrm{frame}^m(x)) = \mathrm{frame}^n(\varphi(x))`

Then the translation that keeps errors keeps frames too: a computation
whose paths may also end with an error, run in a frame, translates to its
translation, run in a frame.
It maps a tail call's callee in $`\mathrm{ExceptT}~\varepsilon~m` too,
and maps a {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] to the
call whose callee's body is translated.

So it maps what a call does once its callee is entered, when it keeps the
places of a signature, to the same in the other monad, whose callee's body
is translated.
So does a tail call's hop.
:::

:::readable Koan.MonadMorphism.MapsDenote Koan.MonadMorphism.MapsHooks Koan.MonadMorphism.MapsDenote.hooks Koan.MonadMorphism.MapsHooks.resultSlots Koan.MonadMorphism.MapsHooks.enterArgs Koan.MonadMorphism.MapsHooks.leaveResults (pin := Koan.DialectDenote) (fingerprint := "13553633933890695551")
*Definition: a translation that keeps each op's semantics.* Let a dialect,
with the values of its types and its signatures, give its ops a {ref "The-koan-specification--Execution--Effects-and-op-semantics"}[semantics]
in both $`m` and $`n`. A monad morphism $`\varphi` from $`m` to $`n`
_keeps the semantics_ of the ops when, for every op $`o` and every operand
vector $`\vec{v}` of its operand types,

$$`\varphi(\mathrm{denote}^m_o(\vec{v})) = \mathrm{denote}^n_o(\vec{v})`

$$`\varphi(\mathrm{exit}^m_o(\vec{v})) = \mathrm{exit}^n_o(\vec{v})`

$$`\varphi(\mathrm{pick}^m_o(\mathit{ok}, \vec{v})) = \mathrm{pick}^n_o(\mathit{ok}, \vec{v})`

for every test $`\mathit{ok}` of the symbols a run can call, where the
superscript names the monad in which the semantics is read. What an op
that is not a terminator gives, where a terminator goes, and which callee
an op picks are kept.

It keeps the places of a signature too: $`\varphi` maps
$`\mathrm{resultSlot}`, $`\mathrm{enterArg}` and $`\mathrm{leaveResult}` in
$`m` to the same in $`n`, on the same inputs. A morphism that keeps these
_keeps the places_; one that keeps the semantics keeps them. Then it maps
the slots that a call makes, the arguments that its callee receives and the
results that it gives in $`m` to the same in $`n`.
:::

:::readable Koan.MonadMorphism.MapsExtCall (pin := Koan.DialectExtCall) (fingerprint := "14652313317178326923")
*Definition: a morphism that keeps the external-call rule.* A monad
morphism $`\varphi` from $`m` to $`n` keeps a dialect's
{ref "The-koan-specification--Execution--The-external-call-rule"}[external-call rule]
when it maps the rule in $`m` to the rule in $`n`, at every symbol $`g`,
arguments $`\vec{w}` and result types $`\vec{r}`:

$$`\varphi(\mathrm{ext}^m(g, \vec{w}, \vec{r})) = \mathrm{ext}^n(g, \vec{w}, \vec{r})`
:::

:::readable Koan.MonadMorphism.except_extCallAwait Koan.MonadMorphism.except_interactCall Koan.Func.runOps_map Koan.Func.run_map (fingerprint := "5471818825462301842")
*Theorem: the interpreter cannot tell the two monads apart.* Take any
dialect, with what the interpreter needs of it: the values of its types,
a test of whether two of its types are equal, its signatures, its calls,
and a semantics of its ops and an external-call rule in both $`m` and
$`n`. Let $`\varphi` be a monad morphism from $`m` to $`n` that keeps the
semantics of a dialect's ops, keeps its external-call rule and keeps
frames, and $`\varphi_E` the translation that keeps errors,
for the errors of a stuck path. For every module $`M` of the dialect, every
function $`f`, every vector of arguments $`\vec{v}` of $`f`'s parameter
types and every fuel budget $`k`,

$$`\varphi_E(\mathrm{run}^m_{M,f}(\vec{v}, k)) = \mathrm{run}^n_{M,f}(\vec{v}, k)`

where $`\mathrm{run}^m_{M,f}(\vec{v}, k)` is the run of $`f` on $`\vec{v}`
with $`k` steps of fuel, read in $`m`. The first theorem says the same of
a run of any list of ops, for any function $`f` and environment, calls
included;
the second, about a whole function, follows from it.

The interpreter is written once, for any monad, so the proof translates it
step by step: each op's step, each external call and each call's frame
by the hypotheses, and
every other step, such as looking up a value or calling a function,
because the translation keeps the three steps. This is what ties `koan-ref`'s runs, in the tree of
choices, to the run in the set monad that gives a function its meaning.
:::
