import VersoManual
import KoanRef.CallbackSpace
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A chain of tail calls under callbacks" =>

:::moduleDocs (fingerprint := "13857408359206983826")
:::

:::readable KoanRef.Machine.Callback.Wait.callers KoanRef.Machine.Callback.Control.frames KoanRef.Machine.Callback.Suspended.frames KoanRef.Machine.Callback.space KoanRef.Machine.Callback.space_external KoanRef.Machine.Callback.space_finish KoanRef.Machine.Callback.space_invoke KoanRef.Machine.Callback.space_return KoanRef.Machine.Callback.space_program KoanRef.Machine.Callback.space_respond (fingerprint := "5831741332111774239")
*Definition and theorem: the frames that wait across callbacks.* The
callers of the functions that wait are each one's caller, none for a
function that no koan op called. The space of the callback machine is the
running program's callers, then for each suspended invocation its own frame
and the callers below it. A declaration
that the world answers adds exactly its caller frame; a call that finishes
removes it; a callback parks an invocation's frame and callers without
changing the flat space; a program that returns into a suspension drops its
own callers and keeps the parked frames. A program's frames are its callers
(`space_program`), and a suspension holds its own frame above them
(`space_respond`).
:::

:::readable KoanRef.Machine.Callback.CallbackChain KoanRef.Machine.Callback.callbackChain_space KoanRef.Machine.Callback.callbackChain_stack KoanRef.Machine.Callback.callbackChain_chain (fingerprint := "1745693907479082106")
*Theorem: the whole space of a callback run under one call that is not a
tail call.* While a chain of tail calls runs in a callback program, the
whole space is the chain's base stack followed by the frames that the
suspended invocations hold.
:::
