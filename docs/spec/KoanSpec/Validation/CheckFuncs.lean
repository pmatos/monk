import VersoManual
import Koan.Validation.CheckFuncs
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on checking functions, which renders
`Koan.Validation.CheckFuncs` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Checking functions: readable blocks" =>

:::moduleDocs (fingerprint := "14986881377081410263")
:::

:::readable Koan.Func.problem Koan.Func.blockProblem (fingerprint := "12962184773168477144")
*Definition: a problem about a function, and about a block.* A
{ref "The-koan-specification--Validation--The-validation-check"}[problem]
about the function $`f` is placed at the symbol of $`f`. A problem about
its block $`b` is placed at the symbol of $`f`, the label of $`b`, and the
location reference of the first op of $`b`, when $`b` has an op.
:::

:::readable Koan.Func.kindProblems Koan.Func.kindProblems_eq_nil Koan.Func.entryProblems Koan.Func.entryProblems_eq_nil (fingerprint := "17935864414685100949")
*Definitions and theorems: the checks of the body's kind and of the entry
block.* The check of the body's kind gives "the function's body is a region
of kind $`k`: a function's body is a region of the core's kind" when the
body names the kind $`k`, and nothing when it names none. The check of the
entry block gives "the function has no entry block" when the body has no
block, and "the entry block `^e` declares arguments: its arguments are the
function's parameters" when its entry block $`e` declares any.

*Theorems:* for every function $`f`, the check of its body's kind gives no
problem exactly when its body names no kind, and the check of its entry
block gives no problem exactly when $`\mathrm{blocks}(f) = e~b^*` for some block $`e`
that declares no arguments, the first premise of the
{ref "The-koan-specification--Validation--The-general-rules"}[rule of a valid function].
:::

:::readable Koan.Func.ruleProblem (fingerprint := "13044177254417301854")
*Definition: the problem of a broken function rule.* A function has no
location of its own. So when a function breaks its dialect's own rule over a
whole function, the problem "the function breaks a rule of its dialect"
names the function and its entry block, and has the location reference of
that block's first op. A function with no blocks has only its symbol.
:::

:::readable Koan.Func.sigProblems Koan.Func.sigProblems_eq_nil (fingerprint := "12696385572442551252")
*Definition and theorem: the check of a signature.* The check of the
signature of a function $`f`, given the layouts of its table, gives, in
this order:

* "the function's parameters end in ...: a koan function is not variadic,
  only an external declaration is" when $`f` is variadic;
* "the function holds the attributes of its parameters or results in
  another form than the text reads" when it holds more lists than places,
  or a list of attributes for parameters or results that ends in an empty
  one;
* "the attributes of parameter `%x` are not ones its type allows" for each
  parameter whose dialect does not allow its attributes in a parameter's
  place;
* "the attributes of a result of the function are not ones its type
  allows" for each result whose dialect does not allow its attributes in
  the place of one of the function's results.

It gives no problem exactly when the
{ref "The-koan-specification--Validation--A-function___s-signature"}[signature of $`f`]
is valid.
:::

:::readable Koan.Func.problemsIn Koan.Func.problems (fingerprint := "8735297361831461704")
*Definition: the check of a function.* Given a
{ref "The-koan-specification--Validation--The-validation-check"}[lookup] and
a list of the function's blocks at any depth, the check of the function
$`f` builds its
{ref "The-koan-specification--Validation--Checking-ops"}[tables] once, and
gives, in this order:

* "the function's body is a region of kind $`k`: a function's body is a
  region of the core's kind" when its body names the kind $`k`;
* the problems of the entry block;
* "block `^l` is not reachable from the entry" for each top-level block
  that the
  {ref "The-koan-specification--Validation--Reachability-and-dominance___-decided"}[search]
  from the entry does not find;
* "label `^l` names more than one block" for each label that repeats one
  before it;
* "value `%x` is defined more than once" for each name that repeats one
  before it among the parameters and the definitions of the blocks;
* a problem for each value name and each label that is not spelled with
  name characters;
* "a result type of the function is not valid" for each result type that
  its dialect rejects, and a problem for each definition whose type it
  rejects;
* "block `^l` holds no ops" for each top-level block without ops;
* the problems of each op of each top-level block, in order;
* the problems of the ops inside the regions of each op of each block of
  the list, in order;
* "the function breaks a rule of its dialect" when the function breaks its
  dialect's own rule over a whole function, at its entry block;
* the problems of its signature.

The check of $`f` in its module, $`\mathrm{problems}(f)`, runs this with
the list $`\mathrm{allblocks}(f)`.
:::

:::readable Koan.Func.valid_iff Koan.Func.reached_all Koan.Func.ops_all Koan.Func.inner_all Koan.Func.types_all (fingerprint := "11532820895798471519")
*Theorems: the rule of a valid function, taken apart.* For every function
$`f`, module context $`C` and lookup:

* $`C \vdash f~\text{valid}` holds exactly when all of its premises hold,
  so the check can test them one by one;
* the search from the entry finds every top-level block exactly when every
  top-level block is reachable;
* when the lookup agrees with $`C`, the check of every op of every
  top-level block gives no problem exactly when every such op is valid,
  and the check of the ops inside the regions of every op of every block at
  any depth gives no problem exactly when every such op is valid inside;
* every type in $`\mathrm{types}(f)` is valid exactly when every result
  type of $`f` is valid and the type of every definition in
  $`\mathrm{defs}(f)` is valid.

Each turns one premise of the rule into the shape of a line of the check.
:::

:::readable Koan.Func.problems_eq_nil (fingerprint := "9960049393154102691")
*Theorem: the check of a function decides its validity.* For every dialect
whose types can be compared and whose own rules can be decided, every
module context $`C`, every lookup that agrees with $`C`, and every
function $`f`, the check of $`f` gives no problem exactly when $`f` is
valid in $`C`:

$$`\mathrm{problems}(f) = \epsilon \iff C \vdash f~\text{valid}`

So the check never rejects a valid function, and never accepts one that
breaks a rule.
:::
