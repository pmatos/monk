import VersoManual
import Koan.Execution.Values
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on values and refinement, which renders
`Koan.Execution.Values` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Values and refinement: readable blocks" =>

:::moduleDocs (fingerprint := "15314884428837340614")
:::

:::readable Koan.PoisonOr (fingerprint := "3067993030459485923")
*Definition: a value that may be poison.* For a set of values $`A`, the
set $`A_{\mathsf{poison}}` holds every value of $`A`, and one more element,
$`\mathsf{poison}`, which stands for a value that a failed op left behind
instead of a result.

```grammar Koan.PoisonOr
A_{\mathsf{poison}}
poison   \mathsf{poison}
value    a \quad (a \in A)
```

The integers of the core dialect are such values: a value of
$`\mathsf{i}N` is $`\mathsf{poison}` or a vector of $`N` bits. In the Lean,
a value $`a` of $`A` is written $`\mathsf{value}~a`, as LeanMLIR writes it.
Poison exists so that an op can fail without making the whole run
undefined; the
{ref "The-koan-specification--Execution--Poison-and-immediate-UB"}[next section]
says why koan needs both poison and immediate UB.
:::

:::readable Koan.HRefinement (fingerprint := "15886001457099863611")
*Definition: refinement.* Refinement is the relation that says when one
thing may stand in for another. It is written

$$`a \sqsubseteq b`

and read "$`a` is refined by $`b`": $`b` does nothing that $`a` does not
allow. A compiler is correct when the program it produces refines the
program it was given. The relation is defined level by level: for values
and lists of values in this section, then for outcomes, behaviours and
functions in the section on
{ref "The-koan-specification--Execution--Refinement"}[refinement]. The two
sides may be of different kinds, though every instance in this chapter
relates things of one kind.
:::

:::readable Koan.PoisonOr.IsRefinedBy (fingerprint := "14767790605656084257")
*Definition: refinement of values that may be poison.* Poison is refined by
every value, and a value other than poison only by itself:

$$`v \sqsubseteq w \iff v = \mathsf{poison} \,\lor\, v = w`

So a compiler may replace a poison by any value it likes, such as whatever
a register happens to hold, but it may never change a value that is not
poison. In particular, a value is never refined by poison.
:::

:::readable Koan.TyRefinement (fingerprint := "14702781235173007560")
*Definition: how a dialect refines its values.* Each dialect says, for each
of its types $`t`, when one value of $`t` is refined by another. Write
$`\llbracket t \rrbracket` for the set of values of type $`t`, which the
dialect gives
({ref "The-koan-specification--Abstract-syntax--Dialects"}[dialects]). The
dialect gives a relation $`\sqsubseteq_t` on $`\llbracket t \rrbracket` for
each $`t`. For the core dialect it is the refinement of values that may be
poison, above.
:::

:::readable Koan.DVal Koan.instHRefinementDVal Koan.DVal.isRefinedBy_trans (fingerprint := "16459697040859974558")
*Definition: a typed value, and its refinement.* An op consumes and
produces typed values: pairs $`(t, v)` of a type $`t` and a value
$`v \in \llbracket t \rrbracket`. A typed value is refined by a value of the
same type that refines it:

$$`(t, v) \sqsubseteq (t', v') \iff t = t' \,\wedge\, v \sqsubseteq_t v'`

*Theorem: typed values refine transitively when values do.* If, for every
type $`t`, $`\sqsubseteq_t` is transitive, then so is the refinement of
typed values: $`x \sqsubseteq y` and $`y \sqsubseteq z` give
$`x \sqsubseteq z`. With the theorem on lists below, it makes the
refinement of what a function returns transitive.
:::

:::readable Koan.List.IsRefinedBy Koan.List.isRefinedBy_trans (fingerprint := "11234822946683603071")
*Definition: refinement of lists.* A list is refined by a list of the same
length whose elements refine its own, position by position:

$$`\begin{aligned} & [a_1, \dots, a_n] \sqsubseteq [b_1, \dots, b_m] \\ \iff\ & n = m \,\wedge\, \forall i.\ a_i \sqsubseteq b_i \end{aligned}`

A function returns a list of values, so this is how what it returns is
compared.

*Theorem: lists refine transitively when their elements do.* If the
refinement of elements is transitive, then
$`[a_1, \dots, a_n] \sqsubseteq [b_1, \dots, b_n]` and
$`[b_1, \dots, b_n] \sqsubseteq [c_1, \dots, c_n]` give
$`[a_1, \dots, a_n] \sqsubseteq [c_1, \dots, c_n]`, for lists of one kind
of element. This is what makes refinement of returned lists, and so of a
pipeline of passes, transitive.
:::

:::readable Koan.List.IsRefinedBy.length_eq Koan.List.isRefinedBy_refl Koan.List.IsRefinedBy.append Koan.List.IsRefinedBy.drop Koan.List.IsRefinedBy.take Koan.List.IsRefinedBy.getElem? Koan.List.IsRefinedBy.set Koan.List.IsRefinedBy.modify Koan.instHRefinementProd (pin := Koan.List.IsRefinedBy) (fingerprint := "7386331026025740564")
*Theorems: lists that refine element by element, and pairs.* A list
$`l'` refines $`l` when they have the same length and each element of
$`l'` refines the element of $`l` at the same index. Then:

* $`|l| = |l'|`, and a list refines itself when each element does;
* appending, dropping the first $`n` elements and taking the first $`n`
  keep refinement: $`l \mathbin{+\!\!+} m \sqsubseteq l' \mathbin{+\!\!+} m'`,
  $`\mathrm{drop}_n(l) \sqsubseteq \mathrm{drop}_n(l')` and
  $`\mathrm{take}_n(l) \sqsubseteq \mathrm{take}_n(l')`;
* at each index $`i`, both lists have no element, or elements $`a` and
  $`a'` with $`a \sqsubseteq a'`;
* replacing the elements at $`i` by $`a \sqsubseteq a'` keeps refinement,
  and so does changing them by a map $`g` that keeps refinement.

*Definition: refining pairs.* A pair refines another when each part refines
the other's part: $`(a, b) \sqsubseteq (a', b') \iff a \sqsubseteq a' \land b \sqsubseteq b'`.
What a run from given memories returns, its values with the memories it
ends with, refines so.
:::

:::readable Koan.PoisonOr.poison_isRefinedBy Koan.PoisonOr.isRefinedBy_refl Koan.PoisonOr.isRefinedBy_trans (fingerprint := "2162805722549214100")
*Theorem: poison is refined by every value, and refinement of values that
may be poison is reflexive and transitive.* For all $`v`, $`w` and $`x` in
$`A_{\mathsf{poison}}`:

$$`\mathsf{poison} \sqsubseteq w \qquad v \sqsubseteq v`

$$`v \sqsubseteq w \,\wedge\, w \sqsubseteq x \implies v \sqsubseteq x`

The first is the rule that lets a compiler choose any value for a poison.
Reflexivity says that leaving a value alone is always correct, and
transitivity that two correct replacements in a row are correct, which is
what lets a compiler run one pass after another.
:::
