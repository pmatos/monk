import VersoManual
import Koan.Execution.TraceMoves
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on configurations of a traced run of ops and their moves, which renders
`Koan.Execution.TraceMoves` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Configurations and their moves: readable blocks" =>

:::moduleDocs (fingerprint := "8565315973605545099")
:::

:::readable Koan.TCfg Koan.TCfg.exh Koan.TCfg.ub (fingerprint := "6783983168419680753")
*Definitions: configurations.* A configuration of a traced run of ops is a
function $`f`, its environment, the ops still to run and the traced state.
Its run in $`M` at each budget is $`f`'s traced run of those ops. The paths
that run out of fuel are those that end $`\mathsf{fuelExhausted}`, by their
marked traces; it hits UB at the budget $`n` for the reason $`r` after a
marked trace $`m` when a path ends so.
:::

:::readable Koan.TCfg.Move (fingerprint := "11331078423893241273")
*Definition: a move.* A configuration goes on to the next in $`M` after the
marked trace $`t` with $`F` steps of fuel:

* by its first op, which runs by its own rule, with one of its outcomes after
  $`t`, binding its results, with $`F = 1`;
* by its terminator, which jumps after $`t` to a block of the function, with
  $`F = 1`;
* by a call to a declaration, which runs by the external-call rule with one
  of its outcomes after $`t`, binding its results, with $`F = \delta + 1`;
* by a call, which enters the callee's entry block with a frame entered,
  with $`F = \delta + 1`;
* by a proper tail call (ADR-2026-11-09-1553), which enters the entry
  block of a callee whose results are the caller's, with the caller's
  frame left and a fresh one entered, with $`F = \delta + 1`;
* by a call whose callee returns at the budget $`U` after $`t`, in a traced
  state with its frame left, binding its results, with
  $`F = U + \delta + 1`.

In the last four, the op calls the symbol after the marked trace $`t_0`
and $`\delta` steps of fuel: with $`t_0` empty and $`\delta = 0` when it
names its callee, and after its rule's trace and $`\delta = 1` when the rule
picks it (#48); the move's marked trace is $`t_0` followed by the call's.
:::

:::readable Koan.TCfg.exh_zero Koan.Func.TCallsAt.ticks Koan.TCfg.Move.tStep Koan.TCfg.Move.ub Koan.TCfg.Move.callHead Koan.Func.TTailsAt.ticks (fingerprint := "15813678950416378187")
*Theorems: moves move runs.* With no fuel a run runs out of fuel after no
marked trace. When every path of every op, of every external call and of
every rule that picks a callee shows exactly one step, the acts of a call
before its callee show as many steps as the call takes before its callee's,
none or one, and each move
of a configuration is a move, in the sense of runs, of the paths of its run
that run out of fuel. UB of the configuration a move goes on to is UB of the
configuration after the move's marked trace. A move that shows no step
enters a callee: it goes on to the entry block of its first op's callee.
So do the acts of a tail call before its callee.
:::
