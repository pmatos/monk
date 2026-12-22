import VersoManual
import KoanRef.MachineChain
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A chain of tail calls" =>

:::moduleDocs (fingerprint := "12910786199264680095")
:::

:::readable KoanRef.Machine.Module.TailChain KoanRef.Machine.Cur.TailChainOps KoanRef.Machine.Cur.TailOnlyIn KoanRef.Machine.Cur.ChainState KoanRef.Machine.ChoiceTree.All KoanRef.Machine.ChoiceTree.Picks (fingerprint := "18179073298166110563")
*Definition: a chain of tail calls.* A module whose functions are a chain
of tail calls when none of them makes a call that is not a tail call, and
every function that a named tail call of them reaches is one of them. A
state runs only that chain when it runs a function of it, or gives one its
arguments, from ops of which none is a call that is not a tail call, each of whose tail calls reaches a
function of the chain, and each of whose picked tail calls can return only
such a function, along any path of the rule's choice tree.
:::
