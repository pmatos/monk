import VersoManual
import Koan.Execution.MemoryOpRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on monotonicity with memory, which
renders `Koan.Execution.MemoryOpRefine` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Monotonicity with memory: readable blocks" =>

:::moduleDocs (fingerprint := "8046246913002874956")
:::

:::readable Koan.StateRefinedBy (pin := Koan.SetM.IsRefinedBy) (pin := Koan.Ev.IsRefinedBy) (fingerprint := "406672534011653730")
*Definition: computations with memory that refine others.* For a
relation $`r` on results, a computation $`c'` of the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer]
refines $`c` when, from states $`S \sqsubseteq S'`
({ref "The-koan-specification--Memory--Refining-memories"}[refining memories]),
each way $`c'(S')` may end is allowed by a way $`c(S)` may end: UB, which
allows anything, or, for a result $`a'` with the state $`T'`, a result $`a`
with a state $`T` such that $`r(a, a')` and $`T \sqsubseteq T'`.

$$`\forall S \sqsubseteq S'.\ \forall e' \in c'(S').\ \exists e \in c(S).\ e = \mathsf{ub} \lor (e = (a, T) \land e' = (a', T') \land r(a, a') \land T \sqsubseteq T')`
:::

:::readable Koan.StateRefinedBy.lift Koan.StateRefinedBy.of_lift Koan.StateRefinedBy.map Koan.StateRefinedBy.pure (fingerprint := "9684490922188161252")
*Theorems: lifting and mapping keep refinement.* Computations $`s` and
$`t` of the set monad, run in the state layer, keep the states they start
from, so they refine each other there exactly as they do in the set monad:
the lift of $`t` refines the lift of $`s` when $`t` refines $`s`, and
conversely when it does from one state that refines itself. Mapping the
results of two computations by a map $`f` that takes results related by
$`r` to results related by $`r'` keeps refinement. Computations that
return at once refine each other when their values do.
:::

:::readable Koan.OpMemMonotone Koan.MemMonotone Koan.OpMemPickMonotone Koan.MemPickMonotone Koan.HooksStateMonotone Koan.MemHooksMonotone Koan.LawfulDialectMonotone (pin := Koan.OpMonotone) (fingerprint := "8460671713566864662")
*Definitions: monotone with memory, and a dialect lawful in its
monotonicity.* In a semantics of a dialect in the state layer, the op $`o`
is monotone when, on operand vectors $`\vec{v} \sqsubseteq \vec{v}'`
position by position, $`\mathrm{denote}_o(\vec{v}')` refines
$`\mathrm{denote}_o(\vec{v})` with its results refining position by
position, when $`o` is not a terminator, and $`\mathrm{exit}_o(\vec{v}')`
refines $`\mathrm{exit}_o(\vec{v})` with the same exit, when it is: from
memories that refine others, as the relation above says.

An op is _monotone with memory_ when it is monotone in the dialect's
semantics with memory at every naming $`\rho` of its memories, with any
layout entries. The rule of an op that picks its callee is monotone, in a
semantics in the state layer, when, on operands and from memories that
refine others, and where the run can call at least the same symbols, every
way it may end is UB or the same symbol, from memories that refine those
it ends with on the others. What a call does at the places of a signature
is monotone, in a semantics in the state layer, when, from memories that
refine others, $`\mathrm{resultSlot}` gives the same slots or UB, and
$`\mathrm{enterArg}` and $`\mathrm{leaveResult}`, on a value that refines
another, give a value that refines what they give on the other, with the
same slot, or UB, each with memories that refine the other's; it is
monotone with memory when it is so wherever a run names the dialect's
memories. A dialect is _lawful in its monotonicity_ when
every valid op instance that calls no function is
monotone with memory, and every valid op instance whose callee is picked
has a rule to pick it that is monotone with memory, and what its calls do
at the places of a signature is monotone with memory. The class asks for no
semantics in the set monad, so a dialect
whose ops touch memory can meet it. It is what refinement with memory asks
of a dialect, as
{ref "The-koan-specification--Execution--Poison-classes"}[monotonicity] in
the set monad is what refinement asks of runs in the set monad.
:::

:::readable Koan.MemMonotone.ofLifts Koan.MemMonotone.setM Koan.MemPickMonotone.ofLifts Koan.MemPickMonotone.setM Koan.MemHooksMonotone.ofLifts Koan.MemHooksMonotone.setM Koan.HooksStateMonotone.of_default Koan.MemHooksMonotone.of_default Koan.LawfulDialectMonotone.ofLawful (pin := Koan.OpLiftsSetM) (fingerprint := "18207719147860635302")
*Theorems: monotonicity with memory, for an op that touches no memory.* An
op that is
{ref "The-koan-specification--Memory--Runs-with-memory"}[tied] and
monotone in the set monad is monotone with memory: its rule keeps the
memories it starts from, and so their refinement. So is its rule to pick a
callee, when that rule is monotone in the set monad, and so are a
dialect's places of a signature, when its calls are tied there and
monotone in the set monad. The defaults are monotone in any semantics in
the state layer. In a dialect that lifts the set monad, every op is tied,
and an op monotone with memory is monotone in the set monad too, as are
its places. So a lawful dialect that lifts the set monad is
lawful in its monotonicity: so are the dialects of the tests that lift the
set monad, and the core dialect is, op by op, from each op's own tie. The
alloc dialect of the tests, whose op allocates, lifts no semantics in the
set monad; it is lawful in its monotonicity by its semantics with memory
alone.
:::

:::readable Koan.MemHooksDefaultOn Koan.MemHooksDefault.on (pin := Koan.Func.HooksDefaultAt) (pin := Koan.MemHooksDefault) (fingerprint := "15491696482503568621")
*Definition and theorem: the default with memory at some functions'
places.* A dialect's places do the
{ref "The-koan-specification--Execution--The-defaults-at-the-places-of-one-function"}[default]
with memory at the places of each function of a list when, at every
layout, naming of memories and items of the run, its semantics with memory
does the default at that function's places. A dialect whose places do the
default with memory everywhere does it at the places of every list. The
replacement theorems with memory ask it of the module's functions, where a
tail call may reach the changed function, a black box, until #293 lets a
black box speak of a tail call.
:::
