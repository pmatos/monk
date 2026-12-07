import VersoManual
import Koan.Execution.ScriptTreeRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Scripted function paths" =>

:::moduleDocs (fingerprint := "14722265527445195301")
:::

:::readable Koan.Script.Sound.ExceptPath Koan.Script.Sound.pureExcept Koan.Script.Sound.check Koan.Script.Sound.liftExceptT Koan.Script.Sound.bindExcept Koan.Script.Sound.callWith (fingerprint := "1182549521481367326")
An evaluator error passes through the same simulation as a value. A failed check ends the current computation. A passed check continues with the remaining script at that point. These rules lift sequencing through the evaluator’s error layer. A {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] is simulated when its callee's bodies are.
:::

:::readable Koan.Script.Sound.OpRules Koan.Script.Sound.Rules Koan.Script.Sound.runOps Koan.Script.Sound.run (fingerprint := "6875995235548692260")
Assume that ordinary operations, exits, branch choices and calls to external declarations are each simulated by their traced rule. Then every scripted path through a list of operations is admitted with the same result and acts at the same fuel. The property holds through loops, internal calls and returns, and therefore at function entry.
:::
