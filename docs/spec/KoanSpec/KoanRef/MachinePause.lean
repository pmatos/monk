import VersoManual
import KoanRef.MachinePause
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The pause of a chain of tail calls" =>

:::moduleDocs (fingerprint := "15463117906098604019")
:::

:::readable KoanRef.Machine.Pause.PopIn KoanRef.Machine.Pause.KeepsChain KoanRef.Machine.pauseWith_keepsChain KoanRef.Machine.PickClosed (fingerprint := "11019394892978991291")
*Theorem: a pause of a chain of tail calls keeps its stack unless it
returns.* `PopIn` names the return independently of the stack that results:
its `ret` rule is a `.ret` state whose caller waits, of the returned values'
types, whose results bind, and the other rules follow the pause's recursion
to it. `KeepsChain` says what a pause does when it does not return: a choice
keeps the stack and a chain state, an operation keeps the stack below it and
the chain. `pauseWith_keepsChain` proves that a pause from a chain state
either does that or returns, so before the return no step of the pause
changes the stack. `PickClosed` is what a picked tail call needs: its rule
returns only functions of the chain, along every path of its choice tree.
:::
