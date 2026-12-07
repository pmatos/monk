import VersoManual
import Koan.Execution.Propagation
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on poison classes, which renders
`Koan.Execution.Propagation` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Poison classes: readable blocks" =>

:::moduleDocs (fingerprint := "10198085510001782434")
:::

:::readable Koan.TyPoison (fingerprint := "14094711294518889460")
*Definition: the poison values of a dialect.* Each dialect says which
values of each of its types are poison. A type may have no poison at all.
Each op's poison class, $`\mathrm{class}(o)`, comes from the dialect's
{ref "The-koan-specification--Execution--Effect-sets"}[effect class].
:::

:::readable Koan.HVector.Any Koan.HVector.Forall₂.tail Koan.HVector.All Koan.HVector.Forall₂ Koan.HVector.forall₂_refl (fingerprint := "5925417188414289942")
*Definition: some, every, and position by position, for vectors of
values.* An op takes a vector of operand values
$`\vec{v} = (v_1, \dots, v_n)`, one of each operand type, and gives a
vector of result values. For a property $`P` of values and a relation
$`\mathrel{R}` between two values of one type:

* _some_ element of $`\vec{v}` has $`P` when $`\exists i.\ P(v_i)`; the
  empty vector has none;
* _every_ element of $`\vec{v}` has $`P` when $`\forall i.\ P(v_i)`; the
  empty vector has it;
* $`\vec{v}` and $`\vec{w}`, of the same types, are related _position by
  position_ when $`\forall i.\ v_i \mathrel{R} w_i`.

*Theorem: a relation that holds of every value with itself holds of every
vector with itself, position by position.* If $`x \mathrel{R} x` for every
value $`x`, then $`\vec{v}` and $`\vec{v}` are related by $`\mathrel{R}`
position by position, for every vector $`\vec{v}`. The proofs of
monotonicity, below, use it to show that a vector of results refines
itself, as for $`\mathsf{const}`, which has no operands.
Two vectors related position by position have tails related position by
position.
:::

:::readable Koan.HVector.IsFilledBy Koan.PoisonOut Koan.UBByOwnRules Koan.PropagatesPoison (pin := Koan.HVector.Any) (pin := Koan.HVector.All) (pin := Koan.HVector.Forall₂) (fingerprint := "244910042689877465")
*Definition: the obligation of an op that propagates poison.* Below,
$`\mathrm{denote}_o(\vec{v})` is the
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[meaning]
of the op $`o` on the operands $`\vec{v}`, read as the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[set]
of the ways it may end: $`\mathsf{ok}~\vec{w}`, with results $`\vec{w}`,
or $`\mathsf{ub}~r`.

A vector $`\vec{v}'` _fills_ $`\vec{v}` when it puts a defined value in
place of each poison of $`\vec{v}`: no element of $`\vec{v}'` is poison,
and $`v'_i = v_i` wherever $`v_i` is not poison.

An op $`o` _propagates poison_ when it meets two clauses, for every
operand vector $`\vec{v}` some element of which is poison:

* _Poison out_: whenever $`\mathsf{ok}~\vec{w} \in \mathrm{denote}_o(\vec{v})`,
  every element of $`\vec{w}` is poison.
* _UB only by the op's own rules_: whenever
  $`\mathsf{ub}~r \in \mathrm{denote}_o(\vec{v})`, some $`\vec{v}'` that
  fills $`\vec{v}` has
  $`\mathsf{ub}~r' \in \mathrm{denote}_o(\vec{v}')` for some $`r'`.

The second clause is LLVM's principle: a poison operand is immediate UB
only where some value it could take would be UB. A poison divisor may be
UB, since it could be zero; a poison operand of $`\mathsf{add}` may not,
since no value makes $`\mathsf{add}` UB. Without the clause, an op could
turn every poison into UB, and the deferral that poison exists for would
be lost
({ref "The-koan-specification--Execution--Poison-and-immediate-UB"}[poison and immediate UB]).
:::

:::readable Koan.Ev.IsRefinedBy Koan.SetM.IsRefinedBy Koan.SetM.isRefinedBy_refl (fingerprint := "9144990354592275940")
*Definition: one computation refines another.* Let $`\mathrel{R}` be a
relation on the values that two computations end with. One way to end,
$`e`, allows another, $`e'`, when

$$`\mathsf{ub}~r \text{ allows every } e'`

$$`\mathsf{ok}~a \text{ allows } \mathsf{ok}~b \iff a \mathrel{R} b`

and in no other case: $`\mathsf{ok}~a` never allows UB. A computation
$`y` refines a computation $`x` by $`\mathrel{R}` when every way $`y` may
end is allowed by some way $`x` may end. This is the
{ref "The-koan-specification--Execution--Refinement"}[refinement of behaviours],
for a single op instead of a whole run.

*Theorem: a computation refines itself when the relation is reflexive.* If
$`a \mathrel{R} a` for every $`a`, then every computation $`x` refines
$`x` by $`\mathrel{R}`. Monotonicity, below, comes down to this for an op
with no operands, whose only operand vector is the empty one.
:::

:::readable Koan.OpTotal (fingerprint := "16308782498460802926")
*Definition: totality.* An op $`o` is _total_ when, on every operand vector
$`\vec{v}`, it has some outcome: if $`o` is not a terminator,
$`\mathrm{denote}_o(\vec{v})` is not empty, and if it is a terminator,
$`\mathrm{exit}_o(\vec{v})` is not empty.

An op that maps some operands to the empty set would drop that path from
every run that reaches it, and a run with fewer outcomes refines more
sources.
:::

:::readable Koan.PickTotal (fingerprint := "16122915551134242191")
*Definition: a total rule to pick a callee.* The rule of an op $`o` whose
callee is picked (#48) is _total_ when, on every operand vector $`v^*` and
for every test $`\mathit{ok}` of the symbols the run can call,
$`\mathrm{pick}_o(\mathit{ok}, v^*)` has some outcome: a symbol, or an
effect such as UB.
:::

:::readable Koan.ReturnsOnDefined (pin := Koan.HVector.Any) (fingerprint := "13918520292357298441")
*Definition: a result on defined operands.* An op $`o` _returns a result on
defined operands_ when some operand vector $`\vec{v}` with no poison
element has a result: $`\mathsf{ok}~\vec{w} \in \mathrm{denote}_o(\vec{v})`
for some $`\vec{w}`.

Without it, an op that is UB on every operand vector, the defined ones
included, would meet the clauses of propagation: for it, UB is the op's own
rule, so UB on a poison operand is too.
:::

:::readable Koan.OpMonotone (pin := Koan.Ev.IsRefinedBy) (pin := Koan.SetM.IsRefinedBy) (pin := Koan.HVector.Forall₂) (fingerprint := "16848020445585724723")
*Definition: monotonicity.* An op $`o` is _monotone_ when refining its
operands refines what it does. For all operand vectors $`\vec{v}` and
$`\vec{v}'` such that each $`v'_i` refines $`v_i`, by the dialect's
{ref "The-koan-specification--Execution--Values-and-refinement"}[refinement of values]:

* if $`o` is not a terminator, $`\mathrm{denote}_o(\vec{v}')` refines
  $`\mathrm{denote}_o(\vec{v})` by refinement of the results position by
  position;
* if $`o` is a terminator, $`\mathrm{exit}_o(\vec{v}')` refines
  $`\mathrm{exit}_o(\vec{v})` by equality: where it goes may only be the
  same.

Refinement of computations is the one defined above: UB allows anything,
and a result allows the results that refine it. Monotonicity is what makes
refinement compositional: a pass that replaces a value by one that refines
it refines every op that uses it, and so the whole function.
:::

:::readable Koan.PickMonotone (pin := Koan.SetM.IsRefinedBy) (fingerprint := "4881725846134066715")
*Definition: a monotone rule to pick a callee.* The rule of an op $`o`
whose callee is picked is _monotone_ when, for tests $`\mathit{ok}` and
$`\mathit{ok}'` with $`\mathit{ok}'(s)` whenever $`\mathit{ok}(s)`, and
operand vectors $`v^*` refined by $`v'^*` position by position, every way
$`\mathrm{pick}_o(\mathit{ok}', v'^*)` may end is allowed by a way
$`\mathrm{pick}_o(\mathit{ok}, v^*)` may end: UB, or the same symbol. So
the rule depends on what the run can call only by being UB where the run
can call less, and a poison operand may make it UB but never pick another
symbol than a value that refines it does.
:::

:::readable Koan.HooksTotal Koan.HooksMonotone Koan.LawfulDialectPoison (pin := Koan.TypesValid) (fingerprint := "2422151334765370202")
*Definitions: places of a signature that are total and monotone.* What a
call does at the places of a signature
({ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[the places of a signature])
is _total_ when $`\mathrm{resultSlot}`, $`\mathrm{enterArg}` and
$`\mathrm{leaveResult}` each have some outcome on every input. It is
_monotone_ when, on a value that refines $`x`, every way
$`\mathrm{enterArg}` may give it, and every way $`\mathrm{leaveResult}`
may give it with a slot, is UB or allowed by a way it may give $`x`, with
the same slot.

*Definition: a lawful dialect.* A dialect is _lawful_ when it meets every
poison obligation on its valid op instances. An op instance is _valid_
when validation accepts its operand and result types
({ref "The-koan-specification--Validation--The-general-rules"}[the general rules]).
A lawful dialect meets nine clauses:

* a poison value of a valid type is {ref "The-koan-specification--Execution--Values-and-refinement"}[refined] by every value of that
  type;
* every valid op instance $`o` whose class is $`\mathsf{propagates}`
  propagates poison;
* every such instance returns a result on defined operands;
* every valid op instance that runs by its own rule, that is, a
  terminator, or an op with no callee, is total;
* every such instance is monotone;
* every valid op instance whose callee is picked has a total rule to pick
  it: on every operands, and whatever the run says it can call, the rule
  has an outcome;
* that rule is monotone: on operands that refine others, and where the run
  can call at least the same symbols, every way it may end is UB or the
  same symbol as a way it may end on those others;
* what a call does at the places of a signature is total;
* and monotone.

An op with a callee is left out of the fourth and fifth: it runs its
callee, never a rule of its own, and its counterparts hold at function
level. An op whose callee is picked runs its rule first, which the last two
cover. An
instance that validation rejects may break an obligation without harm,
since no valid program runs it. Each core op that touches no memory and
reads no item of the run meets the obligations, as the section on
{ref "The-koan-specification--Execution--The-core-dialect___s-poison-obligations"}[the core dialect's poison obligations]
proves. $`\mathsf{alloca}`, the loads and stores, $`\mathsf{fieldaddr}`,
$`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and moves, the fills,
$`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}` have no rule in the
set monad, so the core
dialect as a whole is not lawful here: it meets the lawful classes with
memory, which carry its guarantees, as the section on
{ref "The-koan-specification--Memory--Core-functions-with-memory"}[core functions with memory]
proves.
:::
