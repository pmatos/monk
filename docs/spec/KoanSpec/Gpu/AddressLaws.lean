import VersoManual
import Koan.Gpu.AddressLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on gpu's addresses and declared allocations, which
renders `Koan.Gpu.AddressLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Gpu addresses and declared allocations: readable blocks" =>

:::moduleDocs (fingerprint := "7070881838949331546")
:::

:::readable Koan.Gpu.Op.alloc_keepsAddrs Koan.Gpu.lawfulAddresses Koan.Gpu.coreGpu_lawfulAddresses (pin := Koan.LawfulDialectAddresses) (fingerprint := "18195852116602986450")
*Theorems: `gpu`'s declarations cover addresses.* An allocation of
`gpu.work_group_alloca` keeps every address and count, and a question
keeps the memories, so `gpu`'s declarations cover addresses and rebuilds at
every work-item, and so do those of the sum `CoreGpu`.
:::
