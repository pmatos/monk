import VersoManual
import Koan.Execution.PlaceRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on runs at a signature's places, which
renders `Koan.Execution.PlaceRuns` (#53, stage 3d-1). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Runs at a signature's places: readable blocks" =>

:::moduleDocs (fingerprint := "4230278871005789033")
:::

:::readable Koan.StateT.run_pure_ok Koan.StateT.run_bind_ok (pin := Koan.SetM) (fingerprint := "8504871212503585047")
*Theorems: the set monad's composition.* A computation that returns at
once ends with its result and the state it started from. A computation
that ends with a result after a bind goes through its first part's result:
some pair of a result and the state the first part ends with, from which
the second part ends with the whole.
:::

:::readable Koan.Func.signatureEffects_result_mayUB Koan.Func.signatureEffects_param_mayUB Koan.Func.signatureEffects_result_mayPoison Koan.Func.signatureEffects_param_mayPoison Koan.Func.signatureEffects_result_noMemory Koan.Func.signatureEffects_param_noMemory (pin := Koan.Func.signatureEffects) (fingerprint := "392223917238211857")
*Theorems: projecting a signature's effects.* Where a function's
signature leaves out may-UB, may produce poison or touches no memory, so do
its parameter places and its result places, one by one.
:::

:::readable Koan.NoUB.bind Koan.NoUB.of_pure (pin := Koan.NoUB) (fingerprint := "13725328360263056801")
*Theorems: computations that never end in UB.* A computation that returns
at once never ends in UB. When the first part of a bind never ends in UB
and its second part never does either, the whole never does.
:::

:::readable Koan.resultSlots_noUB Koan.enterArgs_noUB Koan.leaveResults_noUB (pin := Koan.LawfulDialectPlaces) (fingerprint := "10585974227516424337")
*Theorems: making a signature's places never ends in UB.* When a
signature's effects leave out may-UB, the dialect's hooks at its parameter
and result places never end in UB, place by place and for the whole
signature: making the result slots, giving the parameters and leaving the
results.
:::

:::readable Koan.resultSlots_clean Koan.enterArgs_clean Koan.leaveResults_clean (pin := Koan.LawfulDialectPlaces) (pin := Koan.SlotsClean) (pin := Koan.DVals.Clean) (fingerprint := "8480897109847995735")
*Theorems: making a signature's places gives no poison.* When a
signature's effects leave out may produce poison, the hooks at its places
give no poison on operands with none: the result slots it makes are clean,
the arguments it gives are clean, and the results it leaves are clean.
:::
