import VersoManual
import Koan.Execution.ChoiceTree
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on choice trees, which renders
`Koan.Execution.ChoiceTree` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Choice trees: readable blocks" =>

:::moduleDocs (fingerprint := "4651151396633775333")
:::

:::readable Koan.ChoiceKind (fingerprint := "13932416519606592032")
*Definition: the kind of a choice.* A choice of $`w` bits is for bits of
any use, $`\mathsf{bits}`, such as $`\mathsf{freeze}`'s, or is the sign
and mantissa of a NaN of $`\mathsf{float}\langle e, w - 1\rangle`,
$`\mathsf{nan}~e`, which a float op's NaN result chooses. The kind does
not change what a choice means: only a walk that tries a few NaNs reads it
(ADR-2026-11-16-0855).

```grammar Koan.ChoiceKind
\mathit{kind}
bits  \mathsf{bits}
nan   \mathsf{nan}~e
```
:::

:::readable Koan.ChoiceTree (fingerprint := "8196453976462772010")
*Definition: a tree of choices.* A tree of choices is a computation written
out as a tree, so that a program can walk it. A path from the root to a
leaf is one way the run may go. Its results are in a set $`A`, and $`E` is the set of reasons for which a path
may end with no outcome.

```grammar Koan.ChoiceTree
\mathit{tree}
pure        \mathsf{pure}~a \quad (a \in A)
ub          \mathsf{ub}~\mathit{reason}
noOutcome   \mathsf{no\_outcome}~e \quad (e \in E)
choose      \mathsf{choose}~w~\mathit{kind}~(b \mapsto \mathit{tree}_b)
```

* $`\mathsf{pure}~a`: the path ends with the result $`a`.
* $`\mathsf{ub}~\mathit{reason}`: the path ends with
  {ref "The-koan-specification--Execution--Poison-and-immediate-UB"}[immediate UB].
* $`\mathsf{no\_outcome}~e` (`noOutcome` in the Lean): the path ends with
  no outcome at all, for the reason $`e`. An op without execution rules
  ends its path so, since the set monad gives it the empty set of ways to
  end (`docs/decisions/koan-ref.md#an-op-without-rules`).
* $`\mathsf{choose}~w~c~(b \mapsto \mathit{tree}_b)`: the path chooses $`w`
  bits, of the kind $`c`, and goes on with the subtree $`\mathit{tree}_b` for the bits
  $`b`. The node has one subtree for each of the $`2^w` vectors of $`w`
  bits.
:::

:::readable Koan.ChoiceTree.bind (pin := Koan.ChoiceTree.instMonad) (pin := Koan.ChoiceTree.instMonadChoice) (pin := Koan.ChoiceTree.instMonadUB) (pin := Koan.ChoiceTree.instDialectExtCall) (fingerprint := "16379005503989621378")
*Definition: the steps of a computation, as trees.* To run a tree $`t`,
then $`g` on its result, $`t \mathbin{>\!\!>\!\!=} g` puts $`g(a)` in place
of each leaf $`\mathsf{pure}~a` of $`t`, and keeps its other leaves and
its choices:

$$`\begin{aligned} \mathsf{pure}~a \mathbin{>\!\!>\!\!=} g & = g(a) \\ \mathsf{ub}~r \mathbin{>\!\!>\!\!=} g & = \mathsf{ub}~r \\ \mathsf{no\_outcome}~e \mathbin{>\!\!>\!\!=} g & = \mathsf{no\_outcome}~e \end{aligned}`

$$`\begin{aligned} & \mathsf{choose}~w~c~(b \mapsto t_b) \mathbin{>\!\!>\!\!=} g \\ & \quad = \mathsf{choose}~w~c~(b \mapsto t_b \mathbin{>\!\!>\!\!=} g) \end{aligned}`

With it, trees are a monad: a value $`a` is the leaf $`\mathsf{pure}~a`,
the {ref "The-koan-specification--Execution--Effects-and-op-semantics"}[choice]
of $`w` bits is the node
$`\mathsf{choose}~w~\mathsf{bits}~(b \mapsto \mathsf{pure}~b)`, the NaN
choice of $`\mathsf{float}\langle e,m\rangle` is
$`\mathsf{choose}~(m + 1)~(\mathsf{nan}~e)~(b \mapsto \mathsf{pure}~b)`, and
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[UB]
with a reason $`r` is the leaf $`\mathsf{ub}~r`. An external call is UB,
as in the set monad: trees have no world to answer it. So the
{ref "The-koan-specification--Execution--The-interpreter"}[interpreter],
written once for any monad with these effects, also runs in trees.
:::

:::readable Koan.ChoiceTree.bind_pure Koan.ChoiceTree.bind_assoc (pin := Koan.ChoiceTree.instLawfulMonad) (fingerprint := "5791323555320019361")
*Theorem: trees are a lawful monad.* For every tree $`t`, putting back
each leaf $`\mathsf{pure}~a` as $`\mathsf{pure}~a` gives $`t`, and for
every $`g` and $`h` from results to trees, sequences associate:

$$`\begin{aligned} t \mathbin{>\!\!>\!\!=} \mathsf{pure} & = t \\ (t \mathbin{>\!\!>\!\!=} g) \mathbin{>\!\!>\!\!=} h & = t \mathbin{>\!\!>\!\!=} (a \mapsto g(a) \mathbin{>\!\!>\!\!=} h) \end{aligned}`

With $`\mathsf{pure}~a \mathbin{>\!\!>\!\!=} g = g(a)`, which holds by
the definition of $`\mathbin{>\!\!>\!\!=}`, these are the three monad
laws, so trees are a lawful monad, and so is the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
them. `koan-ref`'s machine, which walks a run with memory, rests on these
laws.
:::

:::readable Koan.ChoiceTree.toSet (fingerprint := "5516195938786965943")
*Definition: the set of a tree.* The set $`\mathrm{set}(t)` of a tree $`t`
holds the ways its paths end, as a computation of the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[set monad]:

$$`\begin{aligned} \mathrm{set}(\mathsf{pure}~a) & = \{ \mathsf{ok}~a \} \\ \mathrm{set}(\mathsf{ub}~r) & = \{ \mathsf{ub}~r \} \\ \mathrm{set}(\mathsf{no\_outcome}~e) & = \emptyset \end{aligned}`

$$`\mathrm{set}(\mathsf{choose}~w~c~(b \mapsto t_b)) = \textstyle\bigcup_b \mathrm{set}(t_b)`

A path with no outcome adds nothing, and a choice gathers the ways of all
its subtrees. This set is the meaning of a tree, and what the theorems
about `koan-ref`'s modes compare their walks against.
:::

:::readable Koan.ChoiceTree.toSet_bind Koan.ChoiceTree.toSetMorphism (pin := Koan.SetM.instMonad) (fingerprint := "5578209327414016267")
*Theorem: the set of a sequence is the sequence of the sets.* For every
tree $`t` and every $`g` from results to trees,

$$`\mathrm{set}(t \mathbin{>\!\!>\!\!=} g) = \mathrm{set}(t) \mathbin{>\!\!>\!\!=} (a \mapsto \mathrm{set}(g(a)))`

where the sequence on the right is the set monad's: every way $`g(a)`
may end for each result $`a` of $`t`, and every UB of $`t`.

*Definition: the set of a tree is a monad morphism.* So $`\mathrm{set}`
keeps the steps of a computation: a value, a sequence, and applying a
function to a result. It is a
{ref "The-koan-specification--Execution--Monad-morphisms"}[monad morphism]
from trees to the set monad. By the previous section, a run of the
interpreter in trees then has, as its set, the run in the set monad, once
each op's semantics in trees has the op's semantics in the set monad as
its set.
:::

:::readable Koan.ChoiceTree.toSet_choose Koan.ChoiceTree.toSet_chooseNaN Koan.ChoiceTree.toSet_ub (pin := Koan.SetM.instMonadChoice) (pin := Koan.SetM.instMonadUB) (fingerprint := "4078583065517212892")
*Theorem: the effects are the same in both monads.* For every width
$`w`, the set of the choice of $`w` bits is the set monad's choice of
$`w` bits, every vector of $`w` bits, and so is the set of a NaN choice of
$`m + 1` bits, whatever its kind; and for every reason $`r`, the set
of UB with $`r` is the set monad's UB with $`r`, $`\{\mathsf{ub}~r\}`.
Op rules that are written once for any monad with these effects, such as
those of the core dialect, therefore have the same meaning in trees as in
the set monad.
:::

:::readable Koan.ChoiceTree.toSet_keeps (pin := Koan.MonadMorphism.KeepsChoiceUB) (fingerprint := "452709140066365759")
*Theorem: the set of a tree keeps choice and UB.* By the two theorems
above, $`\mathrm{set}`
{ref "The-koan-specification--Execution--Monad-morphisms"}[keeps choice and UB].
:::

:::readable Koan.ChoiceTree.toSet_mapsFrame (pin := Koan.ChoiceTree.instMonadFrame) (fingerprint := "17332542858024255166")
*Theorem: the set of a tree keeps frames.* A tree has no memory, so a
frame of a tree is the tree itself, as a frame of the set monad is the
computation itself; $`\mathrm{set}` therefore keeps frames, and the
{ref "The-koan-specification--Execution--Monad-morphisms"}[interpreter's morphism theorem]
applies to it.
:::
