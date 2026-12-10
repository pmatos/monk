import VersoManual
import Koan.Execution.MemoryCallAhead
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a call with memory, from given
memories, which renders `Koan.Execution.MemoryCallAhead`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "A call with memory, from given memories: readable blocks" =>

:::moduleDocs (fingerprint := "10597371763592622716")
:::

:::readable Koan.fromState_bind_result Koan.runFrom_bind_result Koan.runFrom_inFrame Koan.runFrom_inTail (pin := Koan.runFrom) (fingerprint := "350754654983206449")
*Theorems: sequences and frames, from given memories.* Read a computation
of the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer]
from the memories $`S`.

* A run of ops followed by what comes after it: what follows sees each
  return with the memories the run ended with, and a run out of fuel
  stops it, when what follows is out of fuel on such a run.
* A computation of the layer followed by a run of ops that runs out of
  fuel when the computation does: from $`S`, the computation's run, and on
  each return, the rest from the memories that it ended with.
* A run of ops in a call's frame, from $`S`, runs from
  $`\mathrm{enter}(S)`, and each of its returns leaves the frame,
  $`\mathrm{exit}(S')`.
* A tail call's callee, from $`S`, runs from
  $`\mathrm{enter}(\mathrm{exit}(S))`, and keeps that frame for the call
  that began the chain to leave.
:::

:::readable Koan.LeavesAtMost.runFrom_callBody Koan.Ahead.runFrom_callBody Koan.Ahead.bindCallWith Koan.LeavesAtMost.runFrom_tailBody Koan.Ahead.runFrom_tailBody (pin := Koan.LeavesAtMost) (pin := Koan.Ahead) (fingerprint := "6430874054023757363")
*Theorems: a call with more fuel is ahead.* Read what a call does once its
callee is entered
({ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[the places of a signature, then the body])
from any memories.

* It leaves at most $`n` steps when its callee's body does from any
  memories: the places take no fuel.
* It is ahead with $`j` more steps of fuel when its callee's body is, from
  any memories: the slots of its results are made from the caller's
  memories before the frame is entered, and the callee receives its
  arguments and gives its results inside it, the same with more fuel as
  with less.
* A call followed by what its caller does with the result is ahead with
  $`j` more steps of fuel, from the same memories, when its callee's body
  is ahead from any memories and so is what the caller does with a return
  that leaves $`j` more steps, from the memories that return ends with. A
  callee that runs out of fuel ends its caller so. This holds whether or
  not the callee can be entered: a call that cannot is stuck, and is ahead
  of itself.
The same holds of a tail call's hop, run from the memories with its
caller's frame left and a fresh one entered.
:::
