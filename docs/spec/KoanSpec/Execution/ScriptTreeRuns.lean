import VersoManual
import Koan.Execution.ScriptTreeRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Scripted function paths" =>

:::moduleDocs (fingerprint := "7321282206440563387")
:::

:::readable Koan.Script.Sound.ExceptPath Koan.Script.Sound.pureExcept Koan.Script.Sound.check Koan.Script.Sound.liftExceptT Koan.Script.Sound.bindExcept Koan.Script.Sound.callWith Koan.Script.Sound.tailBody (fingerprint := "17339929489604570071")
An evaluator error passes through the same simulation as a value. A failed check ends the current computation. A passed check continues with the remaining script at that point. These rules lift sequencing through the evaluator’s error layer. A {ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] is simulated when its callee's bodies are.
So does a tail call's hop.
:::

:::readable Koan.Script.Sound.OpRules Koan.Script.Sound.Rules Koan.Script.Sound.runOps Koan.Script.Sound.run Koan.Script.Sound.hooks_of_default (fingerprint := "349643576744773223")
Assume that ordinary operations, exits, branch choices and calls to external declarations are each simulated by their traced rule. Then every scripted path through a list of operations is admitted with the same result and acts at the same fuel. The property holds through loops, internal calls and returns, and therefore at function entry.

The rules include the places of a signature: what a call does at each is
simulated by its traced rule. Places that do the default in both layers
are, since a scripted step that returns at once is simulated by a traced
one that returns at once.
:::
