import VersoManual
import Koan.Execution.MemoryTotal
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on totality with memory, which renders
`Koan.Execution.MemoryTotal` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Totality with memory: readable blocks" =>

:::moduleDocs (fingerprint := "16502246838808293528")
:::

:::readable Koan.HasOutcome Koan.HasOutcome.map Koan.hasOutcome_lift Koan.HasOutcome.of_lift Koan.HasOutcome.pure Koan.OpHasOutcome Koan.HooksHaveOutcome (fingerprint := "6558807503494970712")
*Definition and theorems: a computation with an outcome.* A computation
$`c` of the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] _has
an outcome_ when, from every state $`S`, $`c(S)` may end in some way: with
a result and the state after it, or in UB.

$$`\mathrm{HasOutcome}(c) \iff \forall S.\ \exists e.\ c(S) \leadsto e`

Mapping the results of $`c` keeps an outcome. A computation $`x` of the
set monad that may end in some way, run in the state layer, has an outcome
from every state, which it keeps; and when, so run, it has an outcome from
some state, $`x` may end in some way. A computation that returns at once
has an outcome.

What a call does at the places of a signature _has an outcome_ when
$`\mathrm{resultSlot}`, $`\mathrm{enterArg}` and $`\mathrm{leaveResult}`
each have an outcome on every input.

In a semantics of a dialect in the state layer, an op _has an outcome_ when
what it runs by its own rule has one, on every operand vector: its meaning
when it is not a terminator, its exit when it is.
:::

:::readable Koan.MemTotal Koan.MemPickTotal Koan.MemHooksTotal Koan.LawfulDialectTotal (pin := Koan.OwnRuleHas) (fingerprint := "12859570907228597234")
*Definitions: total with memory, and a dialect lawful in its totality.* An
op $`o` is _total with memory_ when, wherever a run names the dialect's
memories, by any names $`N`, layout entries, map $`\rho` from the
dialect's memories to $`N` and items $`L` that the run gives, what $`o` runs by its own rule has an outcome
from any memories, on every operand vector: its meaning when it is not a
terminator, its exit when it is.

A dialect is _lawful in its totality_ when every valid op instance that is
a terminator or calls no function is total with memory, and every valid op
instance whose callee is picked has a rule to pick it with an outcome,
wherever a run names the dialect's memories, from any memories, on every
operand vector, whatever the run says it can call, and what its calls do
at the places of a signature has an outcome wherever a run names its
memories, from any memories. The class asks for
no semantics in the set monad, so a dialect whose ops touch memory can
meet it. It is what progress with memory asks of a dialect
({ref "The-koan-specification--Memory--Progress-and-no-stuck-path___-with-memory"}[progress with memory]),
as {ref "The-koan-specification--Execution--Poison-classes"}[totality] in
the set monad is what progress asks of runs in the set monad.
:::

:::readable Koan.MemTotal.ofLifts Koan.MemTotal.setM Koan.MemPickTotal.ofLifts Koan.MemPickTotal.setM Koan.MemHooksTotal.ofLifts Koan.MemHooksTotal.setM Koan.MemHooksTotal.of_default Koan.LawfulDialectTotal.ofLawful Koan.MemHooksDefault (pin := Koan.OpTotal) (pin := Koan.OpLiftsSetM) (fingerprint := "6204309345263654305")
*Theorems: totality with memory, for an op that touches no memory.* An op
that is
{ref "The-koan-specification--Memory--Runs-with-memory"}[tied] and total
in the set monad is total with memory: its rule keeps the memories, and so
has a way to end from every memories, and so does its rule to pick a
callee, when that rule is total in the set monad, and so do a dialect's
places of a signature, when its calls are tied there and total in the set
monad. The defaults are total with memory. In a dialect that lifts the set
monad, every op is tied, and an op total with memory is total in the set
monad too, as are its places. So a lawful dialect that lifts the set monad is lawful in its
totality. The dialects of the tests are; the core dialect is lawful in its
totality op by op, from each op's own tie, and $`\mathsf{alloca}`, the
loads and stores, $`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the
copies and moves, the fills, $`\mathsf{ptr\_expose}` and
$`\mathsf{ptr\_from\_int}`, which have none, by their own rules.

A dialect's calls _do the default with memory_ when, wherever a run names
its memories, they do the default at the places of a signature in its
semantics with memory.
:::
