import VersoManual
import Koan.Core.Event
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core's events, which renders
`Koan.Core.Event` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The core's events: readable blocks" =>

:::moduleDocs (fingerprint := "9937302788599840527")
:::

:::readable Koan.Core.Event Koan.Core.Reply (fingerprint := "923445224597749814")
*Definition: the core's events.* An event asks the world a question. The
event and the world's answer together form one act in the trace.

```grammar Koan.Core.Event
\mathit{event}
call          \mathsf{call}~g~\vec{v}~\vec{u}
volatileLoad  \mathsf{volatileLoad}~n~p~t
volatileStore \mathsf{volatileStore}~n~p~v
asm           \mathsf{asm}~r
```

A call shows the declaration $`g`, its arguments $`\vec{v}` and the
units $`\vec{u}` of escaped allocations by handle. The world supplies the
results and may act on escaped memory. A volatile load requests a value of
type $`t` from location $`p` in memory $`n`. Its answer supplies the
value read. A volatile store shows its location and the typed value
$`v` it writes. Its answer is empty. The two accesses project pointers
using world handles. A live private location has no handle and projects to
poison. Observable inline assembly shows its request $`r`: the block, its
result types, its operands, and the handles and units of the escaped
allocations its declared reads can reach. The world answers with the
block's results and its actions on memory.
:::

:::readable Koan.Core.Event.IsRefinedBy Koan.Core.Event.isRefinedBy_refl Koan.Core.Event.isRefinedBy_trans (fingerprint := "3870359376155928951")
*Definition: refinement of events.* A call refines a call to the same
symbol when its arguments and escaped units refine element by element.
Volatile accesses match at the same kind and memory number, with refining
projected locations. Load requests must have the same result type.
Stores compare their typed values by refinement. An observed poison
value may be refined by any value of its type.

Event refinement is reflexive and transitive. The existing refinement of
acts also requires equal world answers. On a return, acts refine at the
same positions in traces of equal length. Deleting, duplicating or swapping
distinguishable accesses can therefore change the outcome even if the
return values and final memory agree. Assembly requests match at the same
block, result types and handles, with refining operands and units.
:::

:::readable Koan.Core.Event.ofCall Koan.Core.Event.ofCall_isRefinedBy (fingerprint := "417733608369900225")
*Definition: the event of an external call.* From the traced state $`s`,
once the call has let escape what it reaches, an external call of $`g` on
$`\vec{v}` shows

$$`\mathrm{ofCall}_s(g, \vec{v}) = \mathsf{call}~g~\mathrm{world}_s(\vec{v})~\mathrm{seen}(s)`

*Theorem: refined calls show refined events.* From traced states
$`s \sqsubseteq s'`, on arguments $`\vec{v} \sqsubseteq \vec{v}'`:

$$`\mathrm{ofCall}_s(g, \vec{v}) \sqsubseteq \mathrm{ofCall}_{s'}(g, \vec{v}')`
:::

:::readable Koan.Core.Event.ofVolatileLoad Koan.Core.volatileLoadAct Koan.Core.Event.ofVolatileLoad_isRefinedBy Koan.Core.volatileLoadAct_isRefinedBy (fingerprint := "6093493986367188142")
*Definition: a volatile load.* The request projects the location through
the traced state's `worldPtr` and gives the requested type. This leaves
the escaped list alone. Its completed act pairs that request with one
world value of the requested type and an empty action list. A pointer
in this answer already uses a world handle.

*Theorem.* At the same address, memory and type, refining states give
refining requests. The same world answer gives refining acts.
:::

:::readable Koan.Core.volatileStoreAct Koan.Core.volatileStoreAct_mem Koan.Core.volatileStoreAct_isRefinedBy (fingerprint := "1884730645777460473")
*Definition: a volatile store.* Given a stored value $`v`, the store
first grants handles to live allocations named by pointers in $`v`.
It uses this updated state to project the location through `worldPtr`
and $`v` through `worldVal`. It returns the act and that state. Its memory
is unchanged by projection. The execution rule supplies the write. If
$`v` points into the destination, the location uses the handle just
granted by storing that pointer.

*Theorem.* At the same address and memory, stores of refining values
from refining states give refining acts and states when both grant the
same handles in the same order. For example, a poison source value can
refine to a pointer that grants a fresh handle only in the target.
:::
