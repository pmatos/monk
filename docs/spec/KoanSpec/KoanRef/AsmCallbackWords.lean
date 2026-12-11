import VersoManual
import KoanRef.AsmCallbackWords
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The words of a world with callbacks and assembly" =>

:::moduleDocs (fingerprint := "2410891472957867023")
:::

:::readable KoanRef.AsmCallbackCalls.Word KoanRef.AsmCallbackCalls.reader KoanRef.AsmCallbackCalls.readAsm (fingerprint := "202313179638837671")
An ordered word of a world with callbacks and assembly is a response, an answer or a callback request as the callback world spells it, or a fault with its reason. The callback reader reads a response as the callback world reads it, and refuses a fault: a fault answers no call, callback or volatile access. The assembly reader, at a block's result types, reads an answer as the block's returned response and a fault as the block's fault. It refuses a callback request, which answers no block.
:::
