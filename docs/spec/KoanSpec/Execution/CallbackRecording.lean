import VersoManual
import Koan.Execution.CallbackRecording
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Open callbacks during execution" =>

:::moduleDocs (fingerprint := "17263342577654888423")
:::

:::readable Koan.CallbackTrace.RecordedM Koan.CallbackTrace.Post Koan.CallbackTrace.Tracks Koan.CallbackTrace.post_after (fingerprint := "11457565076204720273")
An invariant follows the list of phases, recorded most recent first, from a given number of open callbacks. A normal result can constrain the new depth. A fault or stuck path retains the recorded prefix up to that point.
:::

:::readable Koan.CallbackTrace.Tracks.pure Koan.CallbackTrace.Tracks.liftExcept Koan.CallbackTrace.Tracks.bind Koan.CallbackTrace.Tracks.bindSame Koan.CallbackTrace.Tracks.frame Koan.CallbackTrace.Tracks.tail Koan.CallbackTrace.Tracks.tailBody Koan.CallbackTrace.Tracks.callWith Koan.CallbackTrace.Keeps Koan.CallbackTrace.Keeps.bindRelation Koan.CallbackTrace.HooksKeep (fingerprint := "9311984837805019671")
A pure result and a lifted syntax error leave the depth unchanged. Sequential evaluation starts with the first computation’s resulting depth and its recorded prefix. Entering and leaving local memory frames preserves the same phase history.
So does a tail call's callee, run in its caller's place, and a
{ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[call] whose callee's
bodies preserve it.

A computation _keeps the depth_ when, lifted, it leaves the depth of the
pending callbacks as it is. Computations that keep it are kept by binds,
and a dialect's places of a signature keep it when each place does; then a
call keeps it when its callee's bodies do.
A tail call's hop keeps it when its argument places and its callee's
bodies do.
:::

:::readable Koan.CallbackTrace.returnedAt Koan.CallbackTrace.Tracks.bindResult (fingerprint := "12672387302464632689")
A successful body must restore its entry depth when it returns. A body that exhausts while running inside a deeper callback may leave that callback open. The interpreter continues the caller only on a successful return.
:::

:::readable Koan.CallbackWorld.ordinary_recorded Koan.CallbackWorld.tracks_ordinary Koan.CallbackWorld.tracks_response (fingerprint := "2298373015480114522")
Any finite list of ordinary instructions’ acts preserves the pending callback depth. At a declaration the response rule can finish, open a real callback, or report a fault with the current prefix. A response to a returned callback belongs to the same suspended call.
:::

:::readable Koan.CallInteraction.PublicM Koan.CallInteraction.exchange_tracks Koan.CallInteraction.Recording Koan.CallInteraction.tracks_stuck Koan.CallInteraction.runOps_tracks (fingerprint := "6163277118167753784")
A suspended exchange records each body entry and return at the corresponding depth. Combining those exchanges with ordinary instructions preserves the pending stack through the entire interpreter. An invalid program can get stuck with the trace up to its error intact.
:::

:::readable Koan.CallInteraction.Tracks.interactCall (fingerprint := "10136953265069159509")
An interactive call keeps the depth of its record when the world's rule does, on all arguments and result types: a marked declaration's frame adds only its hooks, which keep it.
:::
