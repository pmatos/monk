import VersoManual
import Koan.Execution.TraceEntryGood
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a diverging run through one of its entries, which renders
`Koan.Execution.TraceEntryGood` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A diverging run through one of its entries: readable blocks" =>

:::moduleDocs (fingerprint := "16859686481638250542")
:::

:::readable Koan.TGood.entry (pin := Koan.TGood) (fingerprint := "16730663381352490840")
*Theorem: a diverging run through one entry.* A function's traced runs from
a traced state enter its entry block's ops through one of its call's
entries, and a call may enter in more than one way (#53). When the runs
see a stream at unboundedly many budgets, and what a call does at the
places of a signature shows nothing and has finitely many outcomes, one
entry is taken at unboundedly many of them, and the stream is seen from
the entry block's ops after that entry. It is the configuration that a
proof of divergence follows.
:::
