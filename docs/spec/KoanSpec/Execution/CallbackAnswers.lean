import VersoManual
import Koan.Execution.CallbackAnswers
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The world's answers to a call that it finishes" =>

:::moduleDocs (fingerprint := "15895237884872362693")
:::

:::readable Koan.CallInteraction.CCfg.Answers Koan.CallInteraction.CCfg.AnswerEnd Koan.CallInteraction.CCfg.Answers.exchange (fingerprint := "13191315494553164645")
The world's answers to a waiting declaration, until it finishes the call, are a `back` for each callback that returns and then the `finish` to the caller's frame, after the marked trace of all of them. The answers to a framed call are its callbacks that return and then its finish, which leaves the slots and the frame. They end in the caller's frame with the values that the declaration's whole exchange returns at some budget, results bound before the caller's environment; a framed call ends with the values that what is left of it inside its frame returns: a callback that returns at one budget returns at every larger one, so one budget serves every callback.
:::
