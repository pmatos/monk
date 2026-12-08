import VersoManual
import KoanRef.ScriptSpace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A chain of tail calls with a world" =>

:::moduleDocs (fingerprint := "17878074544179370660")
:::

:::readable KoanRef.Machine.ScriptChain KoanRef.Machine.scriptChain_stack KoanRef.Machine.scriptChain_chain (fingerprint := "7723042286944554460")
*Theorem: the world does not add a caller to a chain of tail calls.* A run
of a chain of tail calls under the world-driven machine keeps exactly
$`\mathit{ws}` waiting before the chain returns: an internal choice goes on
with $`\mathit{ws}`; a selected operation that the world answers resumes in
its own frame with $`\mathit{ws}`; a declaration's answer is not followed,
because a chain makes no call that is not a tail call before its return.
:::
