import VersoManual
import Koan.Execution.PlaceCalls
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a call whose places touch no memory,
which renders `Koan.Execution.PlaceCalls` (#53, stage 3d-1). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "A call whose places touch no memory: readable blocks" =>

:::moduleDocs (fingerprint := "12692340481987072315")
:::

:::readable Koan.PlacesIgnoreMemory Koan.IgnoresMemory.of_pure Koan.IgnoresMemory.bind (pin := Koan.IgnoresMemory) (pin := Koan.DialectEffects.placeEffects) (fingerprint := "10157091439764175786")
*Definition and theorems: places that keep the memories.* A dialect's
hooks at the places of a signature keep the memories where a place touches
no memory: making a slot, giving an argument and giving a result all do
nothing to them. A computation that returns at once keeps them, and a bind
keeps them when both its parts do.
:::

:::readable Koan.resultSlots_ignoresMemory Koan.enterArgs_ignoresMemory Koan.leaveResults_ignoresMemory (pin := Koan.PlacesIgnoreMemory) (fingerprint := "12433830037270079264")
*Theorems: making a signature's places keeps the memories.* When every
place of a signature that touches no memory keeps the memories, its hooks
keep them place by place and for the whole signature: the result slots,
the arguments and the results.
:::

:::readable Koan.Ev.mapRet_eq_self Koan.Func.memCall_ignoresMemory (pin := Koan.Func.memCall) (fingerprint := "12086303354512066780")
*Theorems: a call's frame keeps the memories its callee's places do.* A
run that ends with the memories it started from is its own image under the
image of a return. So a call whose callee's signature touches no memory
keeps the memories: from any memories it ends with them, and from any
others with those others.
:::

:::readable Koan.Func.memOps_returns Koan.Func.memCall_ub_body Koan.Func.memTail_ub_body (pin := Koan.Func.memOps) (fingerprint := "5916703228237703679")
*Theorems: a call returns the callee's results, and its UB comes from the
callee's body.* A run with memory of a call's ops that returns returns the
callee's results. When a call ends in UB under the obligations on the
callee's places, the callee's own ops end in UB from some argument vector:
the frame's hooks cannot be the cause.
A tail call hits UB only in its argument places or where its callee's ops
do, on lawful places.
:::

:::readable Koan.Func.memCall_ret_places Koan.Func.memTail_ret_places (pin := Koan.Func.memCall) (pin := Koan.SlotsClean) (fingerprint := "15225821970888407076")
*Theorem: the places of a call that returns.* A call that returns,
decomposed into its place hooks: the result slots it made, the memories it
ended with, the argument vector it gave, its body's memories, its results,
and the memories it left. The slots and the results are clean, and the
results are the callee's.
A tail call returns what its callee's ops return, on the arguments its
places give.
:::

:::readable Koan.PlacesIgnoreMemory.of_memHooksDefault (pin := Koan.PlacesIgnoreMemory) (pin := Koan.MemHooksDefault) (fingerprint := "5375486298500965574")
*Theorem: places keep the memories under the default call hooks.* When a
dialect's call hooks do the defaults at every naming of its memories, its
hooks keep the memories at every place, since doing nothing does.
:::
