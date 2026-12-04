import VersoManual
import Koan.Core.CallbackRules
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Callback choices in the core dialect" =>

:::moduleDocs (fingerprint := "9398651411227026145")
:::

:::readable Koan.Core.Callback.surface Koan.Core.Callback.surface_monotone (fingerprint := "17371224330337576044")
A core call records its symbol, projected operands and the memory contents visible through escaped handles. Refining those operands and contents refines the event presented to the world.
:::

:::readable Koan.Core.Callback.answer_injective Koan.Core.Callback.finite (fingerprint := "12089046871946859946")
A final answer retains both the typed result values and ordered memory actions. Thus a fixed answer distinguishes the chosen payload, and the core instruction and declaration rules have finitely many outcomes at a fixed budget and answer stream.
:::
