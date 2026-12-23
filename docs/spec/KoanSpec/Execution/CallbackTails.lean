import VersoManual
import Koan.Execution.CallbackTails
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A tail call in the caller’s place" =>

:::moduleDocs (fingerprint := "17065446688280788317")
:::

:::readable Koan.CallInteraction.exitEnd Koan.CallInteraction.tail_enter Koan.CallInteraction.enter_ok Koan.CallInteraction.tailRun Koan.CallInteraction.tail_of_enter (fingerprint := "2299431823530649488")
A tail call’s callee runs from the state with the caller’s frame left and a fresh one entered, receives its arguments there through their places, and keeps that frame: the call that began the chain of tail calls leaves it (#53’s stage 3b). The runs of a tail call's callee in its caller's place are those of its body (`tailRun`). When the places of the caller and of the callee do the default, each path that does not get stuck, its callee’s frame then left, is a path of the callee’s ordinary dispatch from the state with the caller’s frame left, so a path that the dispatch allows is allowed in the caller's place once the innermost frame is left.
:::

:::readable Koan.CallInteraction.TailSelected Koan.CallInteraction.TailSite Koan.CallInteraction.tail_allowed (pin := Koan.TAllowedExit) (fingerprint := "9280476982524220230")
A source tail call that a target tail call selects names the same symbol, on arguments, after acts and from a state that the target’s refine. Its local contract compares the two callees in the caller’s place. A source path that the contract gives, of the target’s path with its callee’s frame left, becomes a path of the source caller, after the acts of the selection, that allows the target’s once the innermost frame is left (`TAllowedExit`).
:::
