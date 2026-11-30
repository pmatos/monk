import VersoManual
import Koan.Execution.TraceEscapeLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the closure that an external call
lets escape, which renders `Koan.Execution.TraceEscapeLaws`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What an external call lets escape is the closure: readable blocks" =>

:::moduleDocs (fingerprint := "2612207908109328232")
:::

:::readable Koan.TraceState.Reaches (fingerprint := "9647450120719529948")
*Definition: reachable allocations.* In the traced state $`s`, from the
pointers $`\vec{q}`:

```grammar Koan.TraceState.Reaches
\mathit{reaches}
escaped   (x, a) \in s.\mathrm{escaped}
arg   (n, p) \in \vec{q},\ p.\mathrm{prov} = a,\ (\mu(n), a)\ \text{live}
unit   (x, a)\ \text{reachable},\ (n, p) \in \mathrm{ptrs}_s(x, a),\ p.\mathrm{prov} = b,\ (\mu(n), b)\ \text{live}
```

an allocation is reachable when it had escaped, when it is the live
allocation of one of the pointers, or when it is the live allocation of a
pointer that a unit of a reachable allocation holds.
:::

:::readable Koan.TraceState.live_congr Koan.TraceState.ptrsIn_congr Koan.TraceState.mem_escape Koan.TraceState.mem_escapePtrs Koan.TraceState.escapePtrs_sound Koan.TraceState.reach_sound (fingerprint := "14435221860153991957")
*Lemmas: the steps of the walk.* Traced states with the same memories
agree on which allocations are live and on the pointers each holds. A live
allocation has a handle once it escapes, so after pointers' allocations
escape, each of their live allocations has one. Letting pointers'
allocations escape adds only their live allocations, and the walk adds
only the live allocations that pointers in escaped allocations point into.
:::

:::readable Koan.TraceState.escapeCall_sound (fingerprint := "15423809545272422918")
*Theorem: an external call lets escape only what it reaches.* Every
allocation in $`\mathrm{escapeCall}_s(\vec{q}).\mathrm{escaped}` is
reachable from $`\vec{q}` in $`s`.
:::

:::readable Koan.TraceState.Covered Koan.TraceState.reach_covered (fingerprint := "18375435643951739791")
*Lemma: the walk covers the escaped list.* The escaped allocations below
the handle $`k` are covered when the live allocation of every pointer that
one of their units holds has a handle. A walk from a handle below which
the escaped allocations are covered ends with all of them covered.
:::

:::readable Koan.TraceState.escapeCall_closed (fingerprint := "4215990180234764224")
*Theorem: an external call lets escape all it reaches.* Every allocation
reachable from $`\vec{q}` in $`s` is in
$`\mathrm{escapeCall}_s(\vec{q}).\mathrm{escaped}`. With the theorem
above, the allocations that have a handle after the call are exactly the
reachable ones.
:::
