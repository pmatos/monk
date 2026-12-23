import VersoManual
import Koan.Execution.ExternalCallAllowed
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A marked external call allows another" =>

:::moduleDocs (fingerprint := "2969907987205611130")
:::

:::readable Koan.fillSlots_isRefinedBy (fingerprint := "6391098627498912479")
Filling the same slots with values that refine others gives values that refine the others' filled values.
:::

:::readable Koan.Func.extCallAwait_tAllowed (fingerprint := "16519851385740251026")
Take monotone places of a call and a marked declaration. Then a source call of it allows each path of a target call. This holds on arguments that the target's refine, from a traced state that the target's refines. Two things are needed. Each target entry into the frame needs a source entry with the same slots, whose acts and arguments the target's refine and whose phase the given relation pairs with the target's. And at every pair of related phases the world's answer to the source allows its answer to the target. The source then allows each way the target's call ends: UB at a slot or an argument, an exchange that does not return, wrongly typed values, or the results that leave the slots.
:::
