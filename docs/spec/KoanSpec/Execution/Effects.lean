import VersoManual
import Koan.Execution.Effects
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on effects and op semantics, which
renders `Koan.Execution.Effects` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Effects and op semantics: readable blocks" =>

:::moduleDocs (fingerprint := "17628515426450514698")
:::

:::readable Koan.MonadChoice (fingerprint := "12027920047840264711")
*Definition: the choice effect.* A computation may choose bits:
$`\mathrm{choose}(w)` gives $`w` arbitrary bits, a vector of $`w` bits that
nothing in the program fixes. A run that chooses can go on in
$`2^w` ways, one for each vector. $`\mathsf{freeze}` of poison chooses
once, and every use of the frozen value then sees the bits it chose
(ADR-2026-10-29-2017).

A float op whose result is a NaN chooses the NaN's sign and mantissa,
$`\mathrm{choose}_{\mathrm{nan}}(e, m)`, $`m + 1` bits of the format
$`\mathsf{float}\langle e,m\rangle`. It is $`\mathrm{choose}(m + 1)`
unless a monad says otherwise, and only the
{ref "The-koan-specification--Execution--Choice-trees"}[tree of choices]
does, to label the choice, so that a walk of the tree can try a few NaNs
where it cannot try them all (ADR-2026-11-16-0855).
:::

:::readable Koan.MonadUB (fingerprint := "17916064224415652924")
*Definition: the immediate UB effect.* A computation may end the run with
{ref "The-koan-specification--Execution--Poison-and-immediate-UB"}[immediate UB]:
$`\mathrm{ub}(\mathit{reason})` ends it at once, such as when a branch
condition is poison or a divisor is zero. The reason is text for people;
nothing in the semantics reads it. Unlike poison, UB is not a value: it is
an event, after which the run has no meaning.
:::

:::readable Koan.Exit (fingerprint := "125178908976031462")
*Definition: where control goes when a block ends.* A terminator either
jumps to one of its successors or returns from the function.

```grammar Koan.Exit
\mathit{exit}
goto   \mathsf{goto}~i
ret    \mathsf{ret}
```

* $`\mathsf{goto}~i` goes to the terminator's successor with index $`i`,
  counting from 0.
* $`\mathsf{ret}` returns to the caller the terminator's operands.

The list may grow, for example for unwinding.
:::

:::readable Koan.DialectDenote (fingerprint := "16921947646627308218")
*Definition: the semantics of a dialect's ops.* Each dialect gives each of
its ops a meaning, in terms of the effects the dialect needs. Let the op
$`o` have operand types $`t_1, \dots, t_n` and result types
$`r_1, \dots, r_k`, as its
{ref "The-koan-specification--Abstract-syntax--Dialects"}[signature] says.

* $`\mathrm{denote}_o(v_1, \dots, v_n)`, for values
  $`v_i \in \llbracket t_i \rrbracket`, is a computation that ends with
  result values $`w_1, \dots, w_k`, with
  $`w_j \in \llbracket r_j \rrbracket`, or ends by an effect, such as
  immediate UB. The interpreter runs an op that is not a terminator by it.
* $`\mathrm{exit}_o(v_1, \dots, v_n)` is a computation that ends with an
  $`\mathit{exit}`: where control goes. The interpreter runs a terminator
  by it. On $`\mathsf{goto}~i`, the values passed to the target block are
  the ones the terminator lists for its successor $`i`, one for each
  argument of that block
  ({ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[successors]);
  on $`\mathsf{ret}`, the function returns the terminator's operands.
* $`\mathrm{pick}_o(\mathit{ok}, v_1, \dots, v_n)` is a computation that
  ends with a symbol $`s`, the function that $`o` calls, or ends by an
  effect, such as immediate UB. The interpreter runs it only for an op whose
  callee is picked when it runs (#48), and gives it the test
  $`\mathit{ok}`: $`\mathit{ok}(s)` holds when the module has a function,
  or an external declaration, with the symbol $`s`, that takes the values
  $`v_2, \dots, v_n` and gives the results $`r_1, \dots, r_k`.

The dialect also says what a call does at each place of its callee's
signature, by the place's type and the attributes after it, such as an
aggregate that passes by value (ADR-2026-11-09-1550). It says so place by
place, so that a sum of dialects gives each place to the dialect of its
type. Each does nothing unless the dialect says otherwise.

* $`\mathrm{resultSlot}(\mathit{as}, r)` runs in the caller's frame, before
  the callee's frame is entered, for a result of the type $`r` with the
  attributes $`\mathit{as}`. It ends with the memory that the call fills
  for that result, if any, a value of the type $`r`; by default, none.
* $`\mathrm{enterArg}(\mathit{as}, t, v)` runs in the callee's frame before
  its first op, for the argument $`v` of a parameter of the type $`t` with
  the attributes $`\mathit{as}`. It ends with the value of the type $`t`
  that the callee receives; by default, $`v`.
* $`\mathrm{leaveResult}(\mathit{as}, r, \mathit{slot}, w)` runs in the
  callee's frame before the frame is left, for the value $`w` that the
  callee returns for a result of the type $`r` with the attributes
  $`\mathit{as}`, and the slot that $`\mathrm{resultSlot}` made for it. It
  ends with the call's result, of the type $`r`; by default, $`w`.

Each keeps the type of its place, so the interpreter's checks of a call's
types hold after it as before.

The interpreter gives an op only values of its operand types. It checks
each operand's type before it runs the op, and the path is
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[stuck]
when one does not match, which validation rules out. The shape follows
LeanMLIR's (ADR-2026-10-29-2009).
:::

:::readable Koan.Callee (fingerprint := "10930461077625804964")
*Definition: the callee of an op.* An op that calls a function names its
callee, $`\mathsf{fixed}~s` for the symbol $`s`, as $`\mathsf{call}~@g`
names $`@g`; or its callee is $`\mathsf{picked}`: the op's rule picks the
symbol when the op runs, from its operands, as a call through a pointer
does (#48), and the op passes its operands but the first to the callee.
:::

:::readable Koan.DialectCall (fingerprint := "17825161095087966142")
*Definition: the ops that call a function.* Each dialect says which of its
ops call a function of the module: for an op $`o`, $`\mathrm{callee}(o)`
is $`\mathsf{fixed}~s` when $`o` names the symbol $`s` of the function it
calls, $`\mathsf{picked}` when the rule $`\mathrm{pick}_o` picks the
symbol when $`o` runs, from its operands (#48, the human's ruling of
2026-11-19), or nothing when $`o` calls none. An op whose callee is picked
passes its operands but the first to the callee. In the core dialect,
$`\mathsf{call}~s` and $`\mathsf{tail\_call}~s` name $`s`,
`call_indirect` and `tail_call_indirect` pick their callee, and no other op
calls a function.

The interpreter runs the callee with the fuel that the caller has left, as
the call effect above explains. It asks for the callee only of an op that is
not a terminator: a terminator runs by its exit, whatever
$`\mathrm{callee}` says of it.

Nothing ties $`\mathrm{callee}` to validation. The dialect's own
validation rule for a call must check that its callee is a function of the
module, and that the types of its operands and results match the callee's
signature, as the
{ref "The-koan-specification--Validation--Core-rules"}[core rule] for
$`\mathsf{call}` does.

A call may also mark the arguments it passes, $`\mathrm{siteAttrs}(o)`, one
list of attributes for each argument (#53, stage 7b): an extra operand of a
call to a variadic declaration has no parameter to carry a marker. The run
gives such an argument the place of a parameter with the call's attributes
(`Koan.Extern.atSite`). In the core, $`\mathsf{call}~s~b^*` marks operand
$`i` with $`[\mathsf{byval}(@L)]` for each marker $`\mathsf{byval}(i, @L)`
of $`b^*`; a dialect whose calls mark nothing gives none.

A dialect also says, with $`\mathrm{extMarker?}(t, A)`, which extension
the attributes $`A` of a signature place of the type $`t` ask for:
$`\mathsf{some}\ \mathsf{true}` to extend by sign,
$`\mathsf{some}\ \mathsf{false}` with zeros, or none. The core's `sext`
and `zext` do; a dialect whose signatures carry no such markers marks
nothing. A tail call whose callee is picked admits only a function that
marks its caller's marked results the same way (#248, the human's ruling of
2026-12-09).
:::
