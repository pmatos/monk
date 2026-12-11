import VersoManual
import Koan.Execution.MemoryState
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the state layer, which renders
`Koan.Execution.MemoryState` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The state layer: readable blocks" =>

:::moduleDocs (fingerprint := "6744251870676039432")
:::

:::readable Koan.instMonadChoiceStateT Koan.instMonadUBStateT Koan.instMonadFrameStateT Koan.instMonadMemoryStateT Koan.MonadMorphism.state (fingerprint := "13772250136242620177")
*Definition: the state layer.* Over a monad $`m`, a computation of the
state layer takes the memories $`S` before it, and is a computation of
$`m` whose results are pairs $`(a, S')` of a result and the memories
after it. Its effects are:

* a choice of $`w` bits is $`m`'s, and keeps $`S`, and so is a NaN choice;
* UB is $`m`'s: it ends the path, which then shows no memory;
* a frame runs $`x` from $`\mathrm{enter}(S)`, and leaves the call on the
  memories $`x` ends with:
  $$`\mathrm{frame}(x)(S) = \mathrm{map}_{(a, S') \mapsto (a, \mathrm{exit}(S'))}(x(\mathrm{enter}(S)))`
* a tail call's frame runs $`x` with the caller's frame left and a fresh
  one entered, and keeps that frame, for the call that began the chain of
  tail calls to leave (#260):
  $$`\mathrm{tail}(x)(S) = x(\mathrm{enter}(\mathrm{exit}(S)))`
* the memory effect runs the
  {ref "The-koan-specification--Memory--The-memories-of-a-run"}[operations on the memories of a run];
  allocating and freeing never fault, a load or a store is the aligned
  access of the alignment it is given, and one that faults, misaligned
  included, is $`m`'s UB with the fault's reason. Exposing gives what
  {ref "The-koan-specification--Memory--Address-policies"}[exposing a pointer]
  gives, and is $`m`'s UB, for the reason that no address fits, when it
  gives none. Turning an integer back into a pointer gives the pointer and
  memories that
  {ref "The-koan-specification--Memory--Address-resolvers"}[turning it back]
  gives, and never fails.

*Definition: a translation through the layer.* A monad morphism
$`\varphi` from $`m` to $`n` gives one from the state layer over $`m` to
the state layer over $`n`: it translates each computation at each state,
$`x \mapsto (S \mapsto \varphi(x(S)))`.
:::

:::readable Koan.instDialectExtCallStateT Koan.extCall_stateT_setM Koan.extCall_stateT_setM_eq (pin := Koan.extCallUB) (fingerprint := "14106110094863617924")
*Definition: the external-call rule in the state layer.* In the state
layer over a way of computing, the external-call rule is the rule there,
lifted: it neither reads nor changes the state.

*Theorems.* So, over the set monad, an external call from any state $`S`
ends in UB, and only so, for the reason that an external call has no
meaning without a world: the layer with memory has no world either.
:::

:::readable Koan.MonadMorphism.state_mapsFrame Koan.MonadMorphism.state_choose Koan.MonadMorphism.state_chooseNaN Koan.MonadMorphism.state_ub (fingerprint := "17154148723167973282")
*Theorem: a translation through the layer keeps its effects.* It keeps
frames, since a frame of the layer is built from the monad's own steps.
It keeps a choice of $`w` bits when $`\varphi` keeps it, a NaN choice
when $`\varphi` keeps that, and UB when $`\varphi` keeps UB.
:::

:::readable Koan.MonadMorphism.state_keeps (pin := Koan.MonadMorphism.KeepsChoiceUB) (fingerprint := "15453138147778073282")
*Theorem: a translation that keeps choice and UB keeps them through the
layer.* When $`\varphi` keeps choice and UB, so does its translation
through the layer, by the two theorems above.
:::

:::readable Koan.MonadMorphism.state_alloc Koan.MonadMorphism.state_fromAddr Koan.MonadMorphism.state_free Koan.MonadMorphism.state_load Koan.MonadMorphism.state_store Koan.MonadMorphism.state_expose (fingerprint := "5357792246407758697")
*Theorem: a translation through the layer keeps the memory effect.* It
keeps allocating, turning an integer back into a pointer and freeing,
which end at once with a value. It keeps
loads, stores and exposures when $`\varphi` keeps UB, since each either
ends at once with a value or is UB.
:::

:::readable Koan.ChoiceTree.toSetState Koan.Func.run_toSetState (fingerprint := "16150768958424785198")
*Definition: the set of a tree, with memory.* The
{ref "The-koan-specification--Execution--Choice-trees"}[set of a tree],
$`\mathrm{set}`, translated through the layer, maps the state layer over
the tree of choices to the state layer over the set monad. It keeps
frames, and, by the
{ref "The-koan-specification--Execution--Monad-morphisms"}[interpreter's morphism theorem],
the run of a function in the layer over the tree has, at each state, the
run in the layer over the set monad as its set, when each op's semantics
in the one has its semantics in the other as its set. An external call is
UB in both layers, so the set keeps it.
:::

:::readable Koan.ChoiceTree.toSetState_keeps (fingerprint := "9053635872735547034")
*Theorem: the set of a tree keeps choice and UB through the layer.* The
set of a tree, translated through the layer, keeps choice and UB, since
$`\mathrm{set}` keeps them.
:::

:::readable Koan.ChoiceTree.toSetState_mapsExtCall (fingerprint := "16812831398346648787")
*Theorem.* The set of a tree, translated through the layer, keeps the
external-call rule: UB in the layer over the tree is UB in the layer over
the set monad.
:::
