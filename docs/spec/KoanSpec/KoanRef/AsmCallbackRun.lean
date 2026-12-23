import VersoManual
import KoanRef.AsmCallbackRun
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The callback machine with assembly" =>

:::moduleDocs (fingerprint := "16094149431660533361")
:::

:::readable KoanRef.AsmCallbackCalls.volatileOps KoanRef.AsmCallbackCalls.operations KoanRef.AsmCallbackCalls.operation (fingerprint := "12947653186525296670")
The machine selects two kinds of op. A volatile access, inside a callback or outside one, reads a plain answer from the cursor through the callback reader and resumes its own frame. Assembly is installed over the volatile accesses: an observable block reads the next word through the assembly reader, and a block without `observable` reads its keyed row from the oracle. An external call or a callback reads its word through the callback reader.
:::

:::readable KoanRef.AsmCallbackCalls.volatileOps_record KoanRef.AsmCallbackCalls.operations_record KoanRef.AsmCallbackCalls.operation_records KoanRef.AsmCallbackCalls.run_projects (fingerprint := "3005562327771320171")
A volatile access and an assembly block each record only ordinary phases, so they leave the callback depth unchanged. A call or callback records whether execution entered the world or returned to it, with the actual grant or final answer. So every end that the machine reports has a public projection of its nested trace, and the projection expands to exactly that trace, assembly inside callbacks included.
:::

:::readable KoanRef.AsmCallbackCalls.entry KoanRef.AsmCallbackCalls.operation_implements KoanRef.AsmCallbackCalls.entry_eq KoanRef.AsmCallbackCalls.entry_admitted (fingerprint := "5085047656402186717")
The machine's tree runs a function of any module at a script, a marked external call in its frame included, and observes each end as the world tree does. Reading a word at a call or a callback gives the same typed response, state and act as the semantic scripted world. So the machine's tree is exactly the scripted world tree with callbacks and assembly. For a module whose external declarations carry no marked place, each of its paths has its trace, returned memory, fault or exhausted prefix in the observed callback runs with assembly, at the same budget and oracle, and consumes the words of its script in order.
:::

:::readable KoanRef.AsmCallbackCalls.asmCallbackAnswerJson KoanRef.AsmCallbackCalls.callbackFormat KoanRef.AsmCallbackCalls.callbackLeafFields KoanRef.AsmCallbackCalls.run (fingerprint := "3879359239782197270")
The command-line runner formats an assembly-aware callback trace with the same
event and answer fields as the ordinary world report. Its leaf fields include
the callback path, nested assembly phases, returned values and seen units, so
`--world` reports assembly inside callbacks without a second output protocol.
:::
