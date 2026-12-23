import VersoManual
import Koan.Sum.HookLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on what a sum's calls do at the places of a signature, which renders `Koan.Sum.HookLaws`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "What a sum's calls do at the places of a signature: readable blocks" =>

:::moduleDocs (fingerprint := "471745655475532135")
:::

:::readable Koan.Dialect.sum.hooksDefaultAt Koan.Dialect.sum.placesIgnoreMemory Koan.Dialect.sum.lawfulPlaces Koan.Dialect.sum.memHooksMonotone Koan.Dialect.sum.traceHooksLift (fingerprint := "14458134558019094607")
*Theorems: a sum's places from its sides'.* A sum runs a place of a base
type by the base's rule and a place of a type of the extension by the
extension's. So its places do the default at a function when the base's
do at the function's places of base types and the extension's do
everywhere; what it does at a place that declares no memory ignores the
memories when each side's does, a base place's effects in the sum being
its own with its memories renamed; its places are sound in the effects
they declare, and its hooks are monotone with memory, when each side's
are; and its traced hooks are its rules with memory, lifted, when each
side's are.
:::
