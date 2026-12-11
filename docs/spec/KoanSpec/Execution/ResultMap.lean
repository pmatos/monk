import VersoManual
import Koan.Execution.ResultMap
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on mapping what a run returns, which
renders `Koan.Execution.ResultMap` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "Mapping what a run returns: readable blocks" =>

:::moduleDocs (fingerprint := "4491416876927200750")
:::

:::readable Koan.Result.mapVal Koan.SetM.run_map Koan.LeavesAtMost.mapVal Koan.Ahead.mapVal (fingerprint := "14788403965568741238")
*Definition and theorems: mapping what a run returns.* $`\mathrm{mapVal}_F`
maps the value that a return carries by $`F` and keeps the steps it leaves,
and keeps $`\mathsf{fuel\_exhausted}` as it is. A path of $`f \mathbin{<\$>} s` ends with $`f(a)` for a result $`a` of
$`s`, or where $`s` ends with an error or UB. Mapping keeps a bound on the
steps a run leaves, and keeps one run
{ref "The-koan-specification--Execution--The-runs-of-a-function___-and-fuel-monotonicity"}[ahead]
of another.
:::
