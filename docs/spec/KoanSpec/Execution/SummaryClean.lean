import VersoManual
import Koan.Execution.SummaryClean
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on values with no poison, which renders
`Koan.Execution.SummaryClean` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Values with no poison: readable blocks" =>

:::moduleDocs (fingerprint := "12177511793733547660")
:::

:::readable Koan.DVals.Clean Koan.Env.Clean (fingerprint := "4402256228320687981")
*Definition: values with no poison.* A list of values is _clean_ when no
value of it is poison, and an environment is clean when no value it binds
is.
:::

:::readable Koan.HVector.clean_toDVals Koan.mem_of_lookup Koan.Env.Clean.value Koan.Env.Clean.bind Koan.Env.Clean.params Koan.Env.Clean.mapM_value Koan.Env.Clean.operands (pin := Koan.HVector.Any) (fingerprint := "5502465060366218849")
*Theorems: a clean environment gives clean values.* The values of an
operand vector are clean exactly when no element of it is poison. A name
that a list looks up is bound in it, so a value that a clean environment
binds is not poison, and neither are the values or the operands found in
it. Binding clean values in a clean environment leaves it clean, so
parameters bound to arguments with no poison make a clean environment.
:::
