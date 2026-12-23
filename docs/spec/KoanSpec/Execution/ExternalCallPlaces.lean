import VersoManual
import Koan.Execution.ExternalCallPlaces
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the frame of a marked external call,
which renders `Koan.Execution.ExternalCallPlaces`. Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The frame of a marked external call: readable blocks" =>

:::moduleDocs (fingerprint := "9225269121325344476")
:::

:::readable Koan.requestedResults Koan.hiddenSlots Koan.fillSlots Koan.Func.extCallAwait Koan.Func.extCallAwait_unmarked Koan.CallInteraction.interactCall Koan.CallInteraction.interactCall_unmarked (pin := Koan.Extern.marked) (pin := Koan.Module.externOf?) (pin := Koan.DialectDenote) (fingerprint := "7862860436659536183")
*Definition: the frame of a marked external call, at the world.* A call to
an external declaration may name a signature with an attribute on a place.
When a world answers such a call, the interpreter runs it in a frame of its
own: $`\mathrm{resultSlot}` makes the results' slots in the caller's frame,
$`\mathrm{enterArg}` gives the declaration the arguments it receives, the
world is handed the slots that are memories first and then those arguments
(`hiddenSlots`), so an `sret` slot escapes to it as C passes its hidden
pointer first and the world fills it by its actions, the world is asked
only for the result types whose slots are none (`requestedResults`), and $`\mathrm{leaveResult}` gives the call's results
from the slots' and the world's values (`fillSlots`). An unmarked
declaration runs as the world's rule itself, with no slot and no frame
(`Func.extCallAwait_unmarked`). `CallInteraction.interactCall` makes this
choice from the declaration's `marked` signature, so the interpreter's
ordinary interactive run frames a marked declaration, and
`interactCall_unmarked` rewrites it to the world's rule when no declaration
of the module carries a marker.
:::
