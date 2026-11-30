import VersoManual
import Koan.Execution.Environment
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the environment of a run, which
renders `Koan.Execution.Environment` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "The environment of a run: readable blocks" =>

:::moduleDocs (fingerprint := "9032068495378011322")
:::

:::readable Koan.find?_of_nodup Koan.Func.typeOf_of_mem (pin := Koan.Func.typeOf) (fingerprint := "11239363641025974047")
*Theorem: in a list with distinct first parts, the first pair for $`x`
is the pair $`(x, t)` that the list holds; so a name of a function with
distinct value names has the type of its definition.* If the first parts
of a list of pairs are distinct and $`(x, t)` is in the list, the first
pair whose first part is $`x` is $`(x, t)`. So, if the names of the definitions $`\mathrm{defs}(f)` of a
function $`f` are distinct and $`x : t` is one of them, then
$`\mathrm{type}_f(x) = t`.

Here $`\mathrm{defs}(f)` is the
{ref "The-koan-specification--Validation--Scope-and-symbols"}[definitions]
of $`f`, each a value name with its type, and $`\mathrm{type}_f(x)` is the
type of the first definition of $`x` among them, so the second fact is
the first applied to $`\mathrm{defs}(f)`. A
{ref "The-koan-specification--Validation--The-general-rules"}[valid function]
has distinct names, so the type it gives a name is the type of the name's
only definition.
:::

:::readable Koan.lookup_of_mem Koan.lookup_append_of_not_mem (fingerprint := "18257381724651662442")
*Lemmas: looking a name up in a list of pairs.* If $`x` is the first part
of some pair of a list, looking $`x` up in the list gives a value $`v`, and
$`(x, v)` is a pair of the list. If no pair of $`l` has the first part
$`x`, looking $`x` up in $`l` followed by $`r` is looking it up in $`r`.
The proofs below use them to look a name up in an environment, whose
latest bindings come first.
:::

:::readable Koan.HVector.toDVals_types (pin := Koan.HVector.toDVals) (fingerprint := "13819304387620630836")
*Theorem: the typed values of a vector have the vector's types.* For
values $`v_1, \dots, v_n` of the types $`t_1, \dots, t_n`, the typed values
$`(t_1, v_1), \dots, (t_n, v_n)` have the types $`t_1, \dots, t_n`. The
interpreter turns an op's results into
{ref "The-koan-specification--Execution--Values-and-refinement"}[typed values]
this way before it binds them, and this says that their types are the
op's result types.
:::

:::readable Koan.Env.Holds (pin := Koan.Env) (fingerprint := "5249407798246378360")
*Definition: an environment holds a list of names.* An
{ref "The-koan-specification--Execution--The-interpreter"}[environment]
$`E` binds names to typed values, the latest first, and $`E(x)` is the
typed value of the latest binding of $`x` in $`E`, when there is one. For
a function $`f`, $`E` _holds_ the names $`X` when it binds each name of
$`X` to a value of the type that $`f` gives it:

$$`\begin{aligned} & \mathrm{holds}_f(E, X) \\ \iff\ & \forall x \in X. \\ & \quad \exists v.\ E(x) = (\mathrm{type}_f(x), v) \end{aligned}`

So $`f` gives $`x` a type, and $`E` binds $`x` to a value of it. This is
the invariant of a run that the next sections keep: before an op, the
environment holds every name the run has defined so far, so the op's
operands are found, with the types that validation checked.
:::

:::readable Koan.Env.bind_ok (pin := Koan.Env.bind) (fingerprint := "7301631581426500160")
*Theorem: binding as many names as values succeeds.* For every environment
$`E`, names $`x_1, \dots, x_n`, typed values $`w_1, \dots, w_n`, as many as
the names, and reason $`s`, binding the names to the values gives

$$`[x_1 \mapsto w_1, \dots, x_n \mapsto w_n] \cdot E`

Binding puts the new pairs in front of $`E`, and is stuck, for the
reason $`s` that its caller gives, only when the numbers of names and
values differ.
:::

:::readable Koan.mem_zip_types Koan.Env.holds_bind (fingerprint := "5228499274083755027")
*Theorem: pairing names with values of their types, and binding them,
keeps what an environment holds.* Let $`p^* = (x_1 : t_1) \dots (x_n : t_n)`
be names with types, and $`w_1, \dots, w_n` typed values of the types
$`t_1, \dots, t_n`.

* For each pair $`(x, w)` of the pairing
  $`(x_1, w_1), \dots, (x_n, w_n)`, $`x : t` is one of $`p^*`, where $`t`
  is the type of $`w`.
* Let the function $`f` give each $`x_i` the type $`t_i`, let
  $`\mathrm{holds}_f(E, X)`, and let no name of $`X` be one of
  $`x_1, \dots, x_n`. Then the environment
  $`E' = [x_1 \mapsto w_1, \dots, x_n \mapsto w_n] \cdot E` holds $`X`
  followed by $`x_1, \dots, x_n`.

A run binds an op's results this way: the new names are found with
their types, and the names it held before are still found as they were.
:::

:::readable Koan.Env.operands_ok (pin := Koan.Env.operands) (fingerprint := "16521609251930254318")
*Theorem: an op's operands are found with their types.* For types
$`t_1, \dots, t_n` and names $`x_1, \dots, x_k`, let the function $`f` give
the names the types $`t_1, \dots, t_n`: $`k = n` and
$`\mathrm{type}_f(x_i) = t_i` for each $`i`. If
$`\mathrm{holds}_f(E, x_1 \dots x_k)`, then looking the operands up in
$`E` succeeds, with values $`v_1, \dots, v_n` of the types
$`t_1, \dots, t_n`.

Looking the operands $`x_1, \dots, x_k` up for the operand types
$`t_1, \dots, t_n` takes $`E(x_i)` for each $`i`, from the first, and
checks, with the dialect's test of equality of types, that its type is
$`t_i`. It is stuck when a name is not bound, when a type differs, or
when there are more names than types or fewer. The theorem says none of
these happens where the run's invariant holds and validation has checked
the operand types.
:::
