import VersoManual
import Koan.Execution.Summary
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on function summaries, which renders
`Koan.Execution.Summary` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Function summaries: readable blocks" =>

:::moduleDocs (fingerprint := "2674779058991441323")
:::

:::readable Koan.MemSet.Sub Koan.Effects.Le (pin := Koan.MemSet.Has) (pin := Koan.instLEEffects) (fingerprint := "13644726120555162739")
*Definition: one effect set below another.* A set of memories $`M` is
_below_ $`N`, $`M \subseteq N`, when $`N` holds every memory that $`M`
holds. An effect set $`e` is below $`e'`, $`e \le e'`, when
$`\mathsf{reads}~e \subseteq \mathsf{reads}~e'`, and so for writes and
allocation, and each other effect of $`e` is an effect of $`e'`: $`e'`
has every effect that $`e` has.
:::

:::readable Koan.Effects.callerView (fingerprint := "2953254763326336913")
*Definition: what a caller sees.* $`\mathrm{caller}(e)` is $`e` without
$`\mathsf{control}`. A terminator of a callee ends a block of the callee,
so a call of it is not a terminator for its caller.
:::

:::readable Koan.MemSet.join Koan.Effects.join Koan.Effects.joinAll (fingerprint := "18120748838216011069")
*Definition: the join of effect sets.* The join of two sets of memories
is $`\top` when either is, and otherwise lists the memories of both. The
join $`e \sqcup e'` of two effect sets joins their sets of memories for
reads, writes and allocation, and has each other effect that either has.
The join of a list, $`\bigsqcup_i e_i`, joins its sets from the left,
from the empty set $`\emptyset`.
:::

:::readable Koan.Operation.call? Koan.Operation.picks Koan.SymbolTable.func? (fingerprint := "1195067061710120176")
*Definition: the call of an op, and the function of a symbol.* An op $`o`
_calls_ $`s`, $`\mathrm{call}(o) = s`, when its dialect gives it the callee
$`\mathsf{fixed}~s`: in place, or as a terminator, a proper tail call
(ADR-2026-11-09-1553), which carries its callee's summary as a call does.
It _picks_ its callee when its callee is $`\mathsf{picked}`, in place or
as a tail call: its rule names the callee only when it runs (#48). The function of a symbol
table $`t` that $`s` names, $`t(s)`, is its first function with that
symbol, as the interpreter finds a callee.
:::

:::readable Koan.SymbolTable.callees (fingerprint := "5165803609444503106")
*Definition: the callees of a function.* The callees of a function $`f`
in a table $`t` are the symbols that the ops of $`f`, at any depth, call
and that name a function of $`t`, in order.
:::

:::readable Koan.SymbolTable.unseen Koan.countP_lt_of_mem Koan.SymbolTable.unseen_lt (fingerprint := "4372987112988316777")
*Definition and theorems: the functions left to see.* For a list of
symbols $`S`, $`\mathrm{unseen}_t(S)` counts the functions of $`t` whose
symbol is not in $`S`. A test that holds of no more elements than another,
and fails of an element of a list that the other holds of, counts fewer
elements of the list. So adding to $`S` a symbol not in it that names a
function of $`t` leaves fewer unseen.
:::

:::readable Koan.SymbolTable.reach (fingerprint := "715857194600984573")
*Definition: the functions that a call may reach.* From a list of work
$`W` and a list of seen symbols $`S`, the walk $`\mathrm{reach}_t(W, S)`
takes the first symbol $`s` of $`W`:

* if $`s \in S`, or $`s` names no function of $`t`, it goes on with the
  rest of $`W`;
* otherwise it goes on with the callees of $`t(s)` before the rest of
  $`W`, and with $`s` seen, after $`S`.

When $`W` is empty it gives $`S`. Each step leaves one more function seen,
or shortens $`W`, so the walk ends, and it keeps its work in two lists,
so it needs no stack per call. $`\mathrm{reach}_t([s], [])` are the
functions that a call of $`s` may run: $`s`, and every function that a
function it reaches calls.
:::

:::readable Koan.SymbolTable.opOwn Koan.SymbolTable.funcOwn (fingerprint := "6066877073480880694")
*Definition: what a caller sees of an op and of a function's ops.* For an
op $`o` of a function of $`t`, $`\mathrm{own}_t(o)` is
$`\mathrm{caller}(\mathrm{eff}(o))`, or
$`\mathrm{caller}(\mathrm{eff}(o) \sqcup \top_{\mathit{eff}})` when $`o`
calls a symbol with no definition, including a declared external callee, or picks its callee:
nothing narrower is known of such a call. For a function $`f`,
$`\mathrm{own}_t(f) = \bigsqcup_{o} \mathrm{own}_t(o)` over the ops of
$`f` at any depth, joined with the effects at the places of $`f`'s
signature.
:::

:::readable Koan.signatureEffectsOf Koan.signatureEffectsOf_control Koan.Func.signatureEffects Koan.Func.signatureEffects_control (pin := Koan.DialectEffects.placeEffects) (fingerprint := "14006013609346206014")
*Definition and theorem: a function's signature effects.* A function's
signature effects are the effects its dialect declares at the places of its
parameter types and its result types, joined over all of them. They cannot
turn the control answer on: a signature declares no control there.
:::

:::readable Koan.SymbolTable.summary (fingerprint := "246890756128665653")
*Definition: the summary of a function.* The summary of the function of
$`t` that $`s` names is the join of what a caller sees of the ops of every
function that it reaches:

$$`\mathrm{sum}_t(s) = \bigsqcup_{g \in \mathrm{reach}_t([s], [])} \mathrm{own}_t(t(g))`

A symbol that names no function has the empty summary. Recursion adds
nothing: a function that a walk has seen is not seen again.
:::

:::readable Koan.SymbolTable.opEffects (fingerprint := "18114841241543336633")
*Definition: the effects of an op in place.* An op $`o` of a function of
$`t` has $`\mathrm{eff}_t(o) = \mathrm{eff}(o)` when it calls nothing,
$`\mathrm{eff}(o) \sqcup \mathrm{sum}_t(s)` when it calls a function
$`s` of $`t`, and
$`\mathrm{eff}(o) \sqcup \mathrm{caller}(\top_{\mathit{eff}})` when it
calls a symbol that names no function of $`t`, or picks its callee, which
may be any function. So a call carries its callee's effects
(ADR-2026-11-09-1541).
:::
