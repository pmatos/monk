import VersoManual
import Koan.Execution.TraceHooksDialect
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a dialect's hooks in the traced layer, which renders
`Koan.Execution.TraceHooksDialect` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A dialect's hooks in the traced layer: readable blocks" =>

:::moduleDocs (fingerprint := "16926426492695304197")
:::

:::readable Koan.TraceRefinedBy.mapActs Koan.Silent.mapActs (fingerprint := "3770594385867635811")
*Theorems: marking each act.* A computation that refines another still
does, and one that shows nothing still does, when each act of its traces
is made an act of the marked trace.
:::

:::readable Koan.TraceHooksSilent Koan.TraceHooksMonotone Koan.TraceHooksSilent.stepAt Koan.TraceHooksMonotone.stepAt Koan.TraceHooksSilent.of_default Koan.TraceHooksMonotone.of_default (pin := Koan.TraceHooksDefault) (fingerprint := "6534751146389865684")
*Definitions and theorems: a dialect's hooks, silent or monotone.* The
traced theorems about a dialect's runs, wherever a run names its memories,
ask of the places of a call (#53) at every naming that what a call does
there shows nothing, or that it is monotone, in the dialect's traced layer.
Each then holds in the traced layer of marked traces, where each act is an
act of the marked trace, and each holds of a dialect whose hooks do the
default in the traced layer.
:::
