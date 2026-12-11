import VersoManual
import Koan.Execution.MemoryHasPath
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on runs with memory that have a path, which renders
`Koan.Execution.MemoryHasPath` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Runs with memory have a path: readable blocks" =>

:::moduleDocs (fingerprint := "5378116309838739765")
:::

:::readable Koan.Module.memTail_hasPath Koan.Module.calls_memHasPath (pin := Koan.HasOutcome) (pin := Koan.Module.tailTyped) (pin := Koan.Module.tailCallable) (fingerprint := "16330712900479012595")
*Theorem: in a module whose functions are all valid and run within it with
memory, the run from any op of any of its functions, from any memories,
has a path when every op that runs by its own rule has an outcome.* Let
every function of the module $`M` be valid and run within $`M` with
memory, and let every op of every block of every function of $`M` that calls no
function have an outcome from any memories, on
every operand vector, and so the rule of every op that picks its callee.
Then the run of the ops of any block of any function of $`M`, from any of
its ops on, in an environment that holds the values in scope there, from
any memories, at any budget, has a path. The proof is the one of
{ref "The-koan-specification--Memory--Progress-and-no-stuck-path___-with-memory"}[no stuck path with memory],
by induction on the budget: a call's callee, and a proper tail call's,
has a path by the induction, from the memories its call enters it with.
:::

:::readable Koan.NoStuck.finish Koan.HasPath.finish (pin := Koan.Result.finish) (fingerprint := "3804152348528577354")
*Theorems: what a function does with its ops' run.* A function returns
what its entry block's ops return, or runs out of fuel when they do; it has
no stuck path when they have none, and a path when they have one.
:::

:::readable Koan.Func.memNeverStuck Koan.Func.memProgress (pin := Koan.NeverStuck) (pin := Koan.Progress) (fingerprint := "12782212126035693237")
*Theorem: every function of a module whose functions are all valid and run
within it with memory has no stuck path with memory, and has progress
with memory when its dialect is lawful in its totality, calls and recursion
included.* Take a naming $`\rho` of a dialect's memories, with layout
entries $`\ell`. Let every function of the module $`M` be valid in a module context
$`C` and run within $`M` with memory at that naming. For every function
$`f` of $`M` and every vector $`v^*` of values of its parameter types, let
$`R` be the
{ref "The-koan-specification--Memory--Runs-with-memory"}[runs with memory]
of $`f` on $`v^*`:

* $`R` has no stuck path: at every budget $`n`, no path of $`R_n` is
  stuck;
* if the dialect is lawful in its totality, $`R` has progress: at every
  budget $`n`, $`R_n` has some outcome.

This holds whatever the ops do to the memories. A dialect whose ops touch
no memory meets the hypotheses when its module's functions are valid and
run within the module, as the
{ref "The-koan-specification--Memory--Core-functions-with-memory"}[core dialect]
does.
:::
