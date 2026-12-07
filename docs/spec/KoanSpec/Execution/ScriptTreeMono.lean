import VersoManual
import Koan.Execution.ScriptTreeMono
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Widening how a script answers an act" =>

:::moduleDocs (fingerprint := "10348856763371187092")
:::

:::readable Koan.Script.Consumes.mono Koan.Script.Records.mono Koan.Script.Sound.mono (fingerprint := "10348856763371187092")
A scripted computation follows its traced semantics with respect to a relation that says which raw answer fits which act. Take a wider relation, one that accepts every pair of answer and act that the first accepts. The answers that a trace consumes under the first relation, it consumes under the wider one, and the records of a path carry over too. So a computation that follows its traced semantics under one relation follows it under every wider one. This is how one world's reader is combined with another's.
:::
