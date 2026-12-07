import VersoManual
import Koan.Core.TreeRules
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core dialect in the tree of
choices, which renders `Koan.Core.TreeRules` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "The core dialect in the tree of choices: readable blocks" =>

:::moduleDocs (fingerprint := "18139031883370380699")
:::

:::readable Koan.Core.memTreeDenote Koan.Core.ordinary_memMapsDenote Koan.Core.memTree_toSet_of_no_reachable_assembly Koan.Core.memTreeHooks (pin := Koan.Core.memDenoteIn) (pin := Koan.MemMapsDenote) (fingerprint := "7320318350340411558")
The choice tree enumerates the ordinary memory rule for each core instruction. Taking its set of leaves gives exactly the ordinary interpreter. When no assembly is reachable from the selected entry, this is also the full interpreter at each fuel budget.

The tree does the default at the places of a signature: no slot, and each
argument and result as it is.
:::
