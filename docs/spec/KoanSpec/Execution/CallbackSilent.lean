import VersoManual
import Koan.Execution.CallbackSilent
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Moves of a callback run that show no step" =>

:::moduleDocs (fingerprint := "13219339256292032392")
:::

:::readable Koan.CallInteraction.program_ret_pos Koan.CallInteraction.enter_ret_pos (fingerprint := "720360217227511657")
When every op and every response of the world shows its step, and what a call does at the places of a signature shows no step, a program that returns shows at least one step, its terminator’s. So does a function that is entered and returns.
:::

:::readable Koan.CallInteraction.CCfg.ops Koan.CallInteraction.CCfg.Move.silent Koan.CallInteraction.CCfg.Move.silent_seq (fingerprint := "13226361050547531960")
A move that shows no step is one of three kinds. A frame enters the callee that its first op names. A frame asks the world to answer a call, and then the next move shows the call’s step. Or the world responds to a callback’s return. So, after the first of them, endless moves that show no step all enter callees: they are an endless chain of calls.
:::

:::readable Koan.CallInteraction.program_silent (fingerprint := "5491337285041219129")
Take ops that start no chain of calls except an endless one. Every path of them that is not stuck runs out of fuel and shows nothing.
:::
