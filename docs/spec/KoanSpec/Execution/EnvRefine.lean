import VersoManual
import Koan.Execution.EnvRefine
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on refined environments, which renders
`Koan.Execution.EnvRefine` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Refined environments: readable blocks" =>

:::moduleDocs (fingerprint := "14384141105932859079")
:::

:::readable Koan.DVal.type_eq_of_isRefinedBy Koan.DVals.types_eq_of_isRefinedBy Koan.DVals.length_eq_of_isRefinedBy (pin := Koan.instHRefinementDVal) (pin := Koan.List.IsRefinedBy) (fingerprint := "14223327114989125378")
*Theorems: refinement keeps types and lengths.* In every dialect, with
its refinement of values:

* if the typed value $`(t, v)` is refined by $`(t', v')`, then $`t = t'`;
* if the list of typed values $`u^*` is refined by $`u'^*`, then the two
  lists have the same types, position by position, and the same length.

A typed value is
{ref "The-koan-specification--Execution--Values-and-refinement"}[refined]
only by a value of its own type, and a list only by a list of its length
whose elements refine its own. So every check of the interpreter that
looks at types or counts, such as the check of a callee's arguments or of
a block's arguments, decides alike on a list and on a list that refines
it.
:::

:::readable Koan.HVector.toDVals_isRefinedBy (pin := Koan.HVector.Forall₂) (pin := Koan.HVector.toDVals) (fingerprint := "14287725796641022506")
*Theorem: vectors that refine position by position give lists that
refine.* For every list of types $`t_1, \dots, t_n` and values
$`v_i, v'_i \in \llbracket t_i \rrbracket` with $`v_i \sqsubseteq_{t_i} v'_i`
for each $`i`:

$$`\begin{aligned} & [(t_1, v_1), \dots, (t_n, v_n)] \\ \sqsubseteq\ & [(t_1, v'_1), \dots, (t_n, v'_n)] \end{aligned}`

An op's semantics works on vectors of values, one of each type of its
signature, and an environment holds typed values; this carries the
refinement of the one to the other.
:::

:::readable Koan.Env.IsRefinedBy Koan.Env.isRefinedBy_refl (fingerprint := "16281121737504366829")
*Definition: an environment refined by another.* An
{ref "The-koan-specification--Execution--The-interpreter"}[environment]
$`E` is refined by $`E'`, written $`E \sqsubseteq E'`, when both bind the
same names in the same order, and each value of $`E'` refines the value
that $`E` binds at the same place:

$$`\begin{aligned} & [x_1 \mapsto w_1, \dots, x_n \mapsto w_n] \\ \sqsubseteq\ & [x'_1 \mapsto w'_1, \dots, x'_m \mapsto w'_m] \end{aligned}`

holds exactly when $`n = m` and, for each $`i`, $`x_i = x'_i` and
$`w_i \sqsubseteq w'_i`.

Refined arguments refine a run because the run only passes values on: it
looks them up by name, checks their types and hands them to ops, to
successors and to callees. This relation is what holds between the source's
environment and the target's at every step.

*Theorem.* An environment refines itself when every value does.
:::

:::readable Koan.Env.IsRefinedBy.zip_append (pin := Koan.List.IsRefinedBy) (fingerprint := "9404503375057563687")
*Theorem: binding refined values keeps an environment refined.* If
$`E \sqsubseteq E'` and the lists of typed values $`u^*` and $`u'^*`
satisfy $`u^* \sqsubseteq u'^*`, then for every list of names $`x^*`:

$$`[x^* \mapsto u^*] \cdot E \sqsubseteq [x^* \mapsto u'^*] \cdot E'`

Here $`[x^* \mapsto u^*] \cdot E` pairs each name with the value at its
place, up to the end of the shorter list, in front of $`E`. An op's
results, a block's arguments and a callee's parameters are all bound so.
:::

:::readable Koan.Env.IsRefinedBy.lookup Koan.Env.IsRefinedBy.value Koan.Env.IsRefinedBy.mapM_value (pin := Koan.Env.value) (fingerprint := "4064427030980423117")
*Theorems: what the refining environment finds, the refined one finds.*
Let $`E \sqsubseteq E'`.

* If the first pair for the name $`x` in $`E'`, its latest definition,
  holds the typed value $`w'`, then the first pair for $`x` in $`E` holds
  a $`w` with $`w \sqsubseteq w'`.
* So if the value of $`x` in $`E'` is found, $`E'(x) = w'`, then
  $`E(x) = w` is found too, with $`w \sqsubseteq w'`.
* And if the values of the names $`x_1, \dots, x_n` are all found in
  $`E'`, as the list $`w'^*`, then they are all found in $`E`, as a list
  $`w^*` with $`w^* \sqsubseteq w'^*`.

A name that the target's run finds, the source's run finds too, with a
value that the target's refines. The last is what a jump looks up.
:::

:::readable Koan.Env.operands_cons_ok Koan.Env.IsRefinedBy.operands (pin := Koan.Env.operands) (pin := Koan.HVector.Forall₂) (fingerprint := "13238465867900301824")
*Theorems: the operands that the refining environment finds, the refined
one finds, refined.* Let $`E \sqsubseteq E'`, in a dialect whose types can
be compared for equality. If the
{ref "The-koan-specification--Execution--The-interpreter"}[operands]
of the types $`t^*` named $`x^*` are found in $`E'`, as the vector
$`v'^*`, then they are found in $`E`, as a vector $`v^*` whose values
$`v'^*` refine position by position: $`v_i \sqsubseteq_{t_i} v'_i`.

So an op of the target runs on operands that refine those of the same op
in the source, which is where
{ref "The-koan-specification--Execution--Poison-classes"}[monotonicity]
applies.

The proof takes the operands one at a time, by a plumbing lemma: the
operands of the types $`t\,t^*` named $`x\,x^*` are found as $`v\,v^*`
exactly when $`E(x)` is a value $`v` of the type $`t`, and the operands
of the types $`t^*` named $`x^*` are found as $`v^*`.
:::

:::readable Koan.Func.jump_eq_ok Koan.Func.jump_of Koan.Env.IsRefinedBy.jump (pin := Koan.Func.jump) (pin := Koan.Func.block?) (fingerprint := "13627653645462115554")
*Theorems: a jump from the refining environment goes where the jump from
the refined one goes.* Let $`E \sqsubseteq E'`, in a dialect whose types
can be compared for equality. If, for a function $`f`
and the successors of a terminator, the
{ref "The-koan-specification--Execution--The-interpreter"}[jump]
to the successor $`i` from $`E'` goes to the block $`b` in the
environment $`E'_1`, then the jump to the successor $`i` from $`E` goes to
the same block $`b`, in an environment $`E_1` with $`E_1 \sqsubseteq E'_1`.

It rests on two plumbing lemmas, which together say what a jump does: a
jump to the successor
$`i` from $`E` goes to $`b` in $`E_1` exactly when the successor $`i`
exists, with the label $`l` and the names $`y^*`; $`b` is the first block
of $`f` with the label $`l`; the values $`w^*` of $`y^*` are found in $`E`;
they are as many as the arguments of $`b`, and of their types; and
$`E_1 = [z^* \mapsto w^*] \cdot E`, for the names $`z^*` of the arguments
of $`b`.

Which successor a terminator takes is decided by its own rule, before the
jump. Once that is fixed, the target and the source go to the same block
together.
:::

:::readable Koan.Func.enter_eq_ok Koan.Func.enter_isRefinedBy Koan.Env.isRefinedBy_bindParams (pin := Koan.Func.enter) (fingerprint := "9507673971762843740")
*Theorems: a function entered on refined arguments starts where it starts
on the others.* Let $`u^* \sqsubseteq u'^*` be lists of typed values, in
a dialect whose types can be compared for equality. If
{ref "The-koan-specification--Execution--The-interpreter"}[entering]
the function $`f` with $`u'^*` starts at the ops $`p^*` in the environment
$`G'`, then entering $`f` with $`u^*` starts at the same ops $`p^*`, in an
environment $`G` with $`G \sqsubseteq G'`.

It rests on a plumbing lemma that says what entering does: if entering
$`f` with $`u^*` starts at $`p^*` in $`G`, then $`f` has a first block
$`e`, which declares no arguments; the types of $`u^*` are the parameter types of
$`f`; $`p^*` is the body of $`e`; and $`G` binds the parameters of $`f`
to $`u^*`.

A call of the same function in the source and the target, on arguments of
which the target's refine the source's, starts both callees at the same
op, so that the proof can follow them together.

Binding a function's parameters to values that refine others gives an
environment that refines the one that binding them to the others gives.
:::
