import VersoManual
import Koan.Execution.CallbackAnswers
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The world's answers to a call that it finishes" =>

:::moduleDocs (fingerprint := "10664804696332014142")
:::

:::readable Koan.CallInteraction.CCfg.Answers Koan.CallInteraction.CCfg.AnswerEnd Koan.CallInteraction.CCfg.Answers.exchange (fingerprint := "12309086431296931262")
The world's answers to a waiting declaration, until it finishes the call, are a `back` for each callback that returns and then the `finish` to the caller's frame, after the marked trace of all of them. They end in the caller's frame with the values that the declaration's whole exchange returns at some budget, results bound before the caller's environment: a callback that returns at one budget returns at every larger one, so one budget serves every callback.
:::
