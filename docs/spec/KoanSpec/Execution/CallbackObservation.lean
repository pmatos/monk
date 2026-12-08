import VersoManual
import Koan.Execution.CallbackObservation
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Public prefixes of complete and diverging runs" =>

:::moduleDocs (fingerprint := "18276517751091134561")
:::

:::readable Koan.CallbackWorld.rules_record Koan.CallbackWorld.projects_run Koan.CallbackWorld.projects_marked (fingerprint := "12583440280322913732")
Every path of the callback-aware interpreter has a nested public trace. Erasing timing marks on a marked path gives that same projection. Expanding it recovers the original phase sequence in its exact order, including callbacks still open at the end.
:::

:::readable Koan.CallbackTrace.Projects Koan.CallbackTrace.Projects.prefix Koan.CallbackTrace.rendered (fingerprint := "2105363414636558698")
The rendered phase list erases instruction marks and keeps the events from a return, fault or exhaustion. If a sequence can be projected, so can any prefix. Stopping while a callback is active gives an open callback at that point.
:::

:::readable Koan.CallbackTrace.projects_before (fingerprint := "5389847507749368496")
A finite prefix of an observed return or undefined behavior occurs in a bounded run. Silent divergence eventually shows its whole finite trace. A reacting execution shows any requested finite number of acts at a sufficiently large budget. Each of these prefixes therefore also has a nested public trace.
:::

:::readable Koan.CallbackWorld.observed_projects (fingerprint := "5913342831037531000")
For any externally observable outcome of a function, projecting its prefix through a requested number of phases and then expanding it gives exactly that prefix. An observer can inspect a call whose callback diverges without waiting for its final answer.
:::
