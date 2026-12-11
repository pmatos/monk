import VersoManual
import Koan.Execution.ScriptTree
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "State and paths of a scripted world" =>

:::moduleDocs (fingerprint := "10388157510320706972")
:::

:::readable Koan.Script.State Koan.Script.Fault Koan.Script.M Koan.Script.packResult (fingerprint := "13042899187855940000")
Each branch carries its own memories, remaining answers and history. Program undefined behaviour keeps its history. An ill-fitting input script returns a diagnostic. At a return, the observer also receives the memories after leaving the frame.
:::

:::readable Koan.Script.Consumes Koan.Script.Consumes.append Koan.Script.Records (fingerprint := "4089187313722221484")
An empty sequence of acts consumes no answers. Each subsequent act consumes the next answer if the reader accepts it for that act. Joining two such sequences consumes their concatenation and leaves the suffix of the second. The history in the output is precisely the old history followed by those acts.
:::

:::readable Koan.Script.Sound Koan.Script.Sound.pureVal Koan.Script.Sound.bind (fingerprint := "17836583225177899361")
For a successful scripted computation, the traced rules admit the value, state and recorded acts. For undefined behaviour they admit the same reason and prefix. Returning a value creates no act. Chaining computations joins the two histories and passes the exact remaining answers to the continuation.
:::

:::readable Koan.Script.memoryTree Koan.Script.memoryTree_path Koan.Script.liftMem Koan.Script.Sound.liftMem Koan.Script.liftMem_pure (fingerprint := "15074618142402174607")
An ordinary memory operation runs on the memories of the current path. A returned value installs its resulting memories while preserving the escaped allocations. An access fault preserves the preceding acts. Every program path in this lifted tree comes from a path in the ordinary operation.

A tree that returns at once lifts to a scripted step that returns at once.
:::

:::readable Koan.Script.scriptFrame Koan.Script.Sound.frame Koan.Script.Sound.tail (fingerprint := "15635327988625747086")
Entering and leaving a call frame updates the memories while carrying the current script and all earlier acts. Running the body between those frame operations preserves its simulation by the traced semantics.
A tail call's frame, which takes its caller's place, preserves the
simulation too.
:::
