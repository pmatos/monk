import VersoManual
import Koan.Execution.MemoryRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on runs with memory, which renders
`Koan.Execution.MemoryRuns` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Runs with memory: readable blocks" =>

:::moduleDocs (fingerprint := "6957888509482098436")
:::

:::readable Koan.MonadMorphism.liftState (fingerprint := "12108480238650828783")
*Definition: a computation with no memory, in the layer.* For a lawful
monad $`m`, a computation $`x` of $`m` runs in the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] by
keeping the state: $`\mathrm{lift}(x)(S) = \mathrm{map}_{a \mapsto (a, S)}(x)`.
This is a monad morphism from $`m` to the layer over it.
:::

:::readable Koan.MonadMorphism.liftState_keeps Koan.SetM.ub_bind (pin := Koan.MonadMorphism.KeepsChoiceUB) (fingerprint := "10736236600192329152")
*Theorem: lifting keeps choice and UB.* Lifting into the layer keeps a
choice of $`w` bits: choosing and then keeping the state is choosing in
the layer. It keeps UB when, in $`m`, UB ends a path whatever follows it:
$`\mathsf{ub}~r \mathbin{>\!\!>\!\!=} f = \mathsf{ub}~r` for every $`f`.

*Theorem: UB in the set monad ends a path.* In the set monad,
$`\mathsf{ub}~r \mathbin{>\!\!>\!\!=} f = \{\mathsf{ub}~r\}`: UB has no
result for $`f` to go on from.
:::

:::readable Koan.DialectDenote.liftState Koan.DialectDenote.liftState_mapsDenote (fingerprint := "11842030405791568920")
*Definition: a semantics with no memory, in the layer.* A dialect whose
ops have their semantics in $`m` has one in the state layer over $`m`:
each op runs by its rule in $`m` and keeps the memories,
$`\mathrm{denote}_o(\vec{v}) = \mathrm{lift}(\mathrm{denote}^m_o(\vec{v}))`
and the same for $`\mathrm{exit}_o`, $`\mathrm{pick}_o` and what a call does
at each place of a signature ($`\mathrm{resultSlot}`, $`\mathrm{enterArg}`,
$`\mathrm{leaveResult}`). Lifting keeps this semantics, by its definition.
:::

:::readable Koan.MonadMorphism.liftState_mapsExtCall (fingerprint := "8007118174416757765")
*Theorem.* Lifting into the state layer keeps the external-call rule: the
rule in the layer is the rule below it, lifted.
:::

:::readable Koan.DialectDenote.ext Koan.LiftsSetM (pin := Koan.DialectMemDenote) (fingerprint := "12126847982395169727")
*Theorem: semantics are equal op by op.* Two semantics of a dialect in one
monad are equal when each op means the same in both, each terminator
goes to the same places, each op picks the same callees, and a call does
the same at each place of a signature.

*Definition: a dialect that lifts the set monad.* A dialect's
{ref "The-koan-specification--Memory--Memory-obligations"}[semantics with memory]
_lifts_ its semantics in the set monad when, at every naming $`\rho` of its
memories and all layout entries $`\ell` of the run's memories, it is that
semantics lifted into the layer:
$`\mathrm{denote}^{\ell,\rho}_o = \mathrm{lift} \circ \mathrm{denote}_o` and the same
for $`\mathrm{exit}_o`, $`\mathrm{pick}_o` and what a call does at each place
of a signature. This ties the two semantics of a dialect whose ops
all have their rules in the set monad, such as the toy, bit and probe
dialects of the tests and their sums and lifts. A dialect with an op that
touches memory, or that reads an item of the run, has no such tie, since
the op has no semantics in the set monad: the core dialect has none, nor
has a sum with it, and the core ties only its ops that touch no memory and
read no item of the run.
:::

:::readable Koan.OpLiftsSetM Koan.HooksLiftSetM Koan.LiftsSetM.opLifts Koan.LiftsSetM.hooksLift Koan.LiftsSetM.ofOpLifts (fingerprint := "1093451425629678409")
*Definition: an op that touches no memory.* An op $`o` of a dialect is
_tied_ when, at every naming $`\rho` of the dialect's memories and all
layout entries $`\ell` of the run's memories, on every operand vector
$`\vec{v}`,
$`\mathrm{denote}^{\ell,\rho}_o(\vec{v}) = \mathrm{lift}(\mathrm{denote}_o(\vec{v}))`,
and the same for $`\mathrm{exit}_o` and, for every test of the symbols a
run can call, $`\mathrm{pick}_o`: it runs with memory by its rule in
the set monad and keeps the memories. This is the tie of one op, so a
dialect can tie each op on its own, and an op that touches memory can sit
beside tied ones with a proof of its own.

*Definition: calls that touch no memory at a signature's places.* A
dialect's calls are tied at the places of a signature when, at every
naming $`\rho` and all entries $`\ell`, $`\mathrm{resultSlot}`,
$`\mathrm{enterArg}` and $`\mathrm{leaveResult}` with memory are each their
computation in the set monad, lifted.

*Theorem: a dialect lifts the set monad exactly when every op is tied and
its calls are tied at a signature's places.* In a dialect that lifts the
set monad every op is tied and its calls are tied at a signature's
places, and a dialect whose every op is tied, and
whose calls are tied at a signature's places, lifts the set monad, since
semantics are equal op by op and place by place.
:::

:::readable Koan.OpExitLiftsSetM Koan.OpLiftsSetM.exit (fingerprint := "4780831034865239177")
*Definition: an op whose exit is tied.* The exit of an op $`o` is _tied_
when, at every naming $`\rho` of the dialect's memories and all layout
entries $`\ell` of the run's memories, on every operand vector $`\vec{v}`,
$`\mathrm{exit}^{\ell,\rho}_o(\vec{v}) = \mathrm{lift}(\mathrm{exit}_o(\vec{v}))`:
it goes where it goes in the set monad and keeps the memories. A tied op's
exit is tied. A run with memory asks no more of a terminator's exit, so a
tail call that reads the run's items to pick its callee meets it too
(ADR-2026-11-09-1553).
:::

:::readable Koan.Func.memOps_agrees Koan.Agrees.callWith Koan.Agrees.callBody Koan.Agrees.tailBody (pin := Koan.Agrees) (pin := Koan.Memory.Memories.Settled) (fingerprint := "17304010093754254746")
*Theorem: with no memory touched, a run of ops keeps the memories.* For a
dialect whose semantics in the layer is its semantics in the set monad,
lifted, the run with memory of the ops of every function
{ref "The-koan-specification--Memory--Computations-that-keep-the-memories"}[agrees]
with their run in the set monad from settled memories: from each, it ends
as the run in the set monad does, and keeps the memories. The proof is by
strong induction on the budget, through each op, each call's frame and
each tail call. A {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] agrees
with the call in the set monad when its callee's bodies agree from settled
memories.

So does what a call does once its callee is entered: in a dialect that
lifts the set monad, the places of a signature run by their lifts and keep
the memories.
So does a tail call's hop.
:::

:::readable Koan.Func.memRun_eq (fingerprint := "12488564964125148524")
*Theorem: with no memory touched, a run with memory is a run.* For a
dialect whose semantics in the layer is its semantics in the set monad,
lifted, the run with memory of every function from any memories $`S` is
its run in the set monad, each path keeping $`S`:

$$`\mathrm{run}^{\mathrm{mem}}_{M,f}(\vec{v}, k)(S) = \mathrm{map}_{r \mapsto (r, S)}(\mathrm{run}_{M,f}(\vec{v}, k))`

The run enters a frame, which settles the memories, so this is the
previous theorem. A morphism does not give it: a tail call's callee leaves
its caller's frame and enters a fresh one, which keeps the memories only
when the caller's frame holds no allocation.
:::

:::readable Koan.Func.memRuns (pin := Koan.RunItems.start) (fingerprint := "11676425837239856682")
*Definition: the runs with memory of a function.* Where a run names the
dialect's memory $`x` as $`\rho(x)`, whose layout entry is
$`\ell(\rho(x))`, and gives each op the items $`L`, the run with memory of
the function $`f` of the module $`M` on $`\vec{v}` with $`k` steps is its
run in the state layer over the set monad, by the dialect's semantics with
memory at $`\ell`, $`\rho` and $`L`, from
{ref "The-koan-specification--Memory--The-memories-a-run-starts-with"}[the memories a run starts with],
$`\mathrm{start}(L)`, which hold $`L`'s starting allocations, the globals
of the run's table. A run of a module gives each memory its entry in the
module's data layout, and each op the items of the module's own table, as
`koan-ref`'s modes do. An observer sees what
it returns, not the memories it ends with,
until observations at the end of a run are designed (pmatos/funk#233). So the runs
with memory of a function are runs in the sense of the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[outcomes],
and refinement, fuel monotonicity and progress speak of them.
:::

:::readable Koan.Func.memRuns_eq (fingerprint := "10178959114664415148")
*Theorem: the runs with memory of a dialect that lifts the set monad are
its runs.* At every naming of its memories, a function's runs with memory
are its runs in the set monad, by the theorem above, since its semantics
with memory is its semantics in the set monad, lifted.
:::

:::readable Koan.Func.memRuns_replaceBody_isRefinedBy_of_lawful (fingerprint := "18329358783254885163")
*Theorem: congruence in the callee, with no memory touched.* For a lawful
dialect that lifts the set monad, in a valid module, replacing the body of
a function with one that refines it with memory refines every function of
the module with memory, under the conditions of the theorem on runs, the
finitely many argument vectors included: its runs with memory are its
runs. Refined arguments with memory, and congruence with memory for a
dialect whose ops touch memory, hold of every dialect lawful in its
monotonicity
({ref "The-koan-specification--Memory--Replacing-a-callee___-with-memory"}[replacing a callee, with memory]).
Fuel monotonicity and progress hold of the runs with memory of every
dialect, whatever its ops do to the memories
({ref "The-koan-specification--Memory--Runs-with-memory-at-every-budget"}[runs with memory at every budget],
{ref "The-koan-specification--Memory--Progress-and-no-stuck-path___-with-memory"}[progress with memory]).
:::
