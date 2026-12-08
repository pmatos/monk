import VersoManual
import Koan.Sum.TraceOperation
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Injecting an operation into a traced sum" =>

:::moduleDocs (fingerprint := "18064002612037025149")
:::

:::readable Koan.TraceEnd.inject Koan.TraceEnd.flatMap_one Koan.TraceM.inject_iff (fingerprint := "9954505088751946300")
Inject the result of a successful path and map each act in order. A fault keeps the same reason and its mapped trace prefix. Every outcome of the injected operation arises from an outcome of the original operation in this way.
:::

:::readable Koan.MemoryTrace.FollowsMem.mapResult Koan.MemoryTrace.FollowsMem.mapActs Koan.Dialect.sum.traceHooksDefault (fingerprint := "7672769686100215660")
Mapping the result on both sides preserves the correspondence between memory and traced execution. Mapping acts preserves an empty trace on both success and genuine UB.

A sum's calls do the default at the places of a signature in the traced
layer when each side's do: mapping the acts of a computation that returns
at once returns at once.
:::

:::readable Koan.TraceEnd.inject_list_refines Koan.TraceEnd.Allows.inject Koan.TraceFinitelyMany.injectLeft (fingerprint := "1843964804918932189")
A map preserving the refinement of each result and act preserves refinement of outcomes, including the prefix allowed by a source fault. Restrict a sum’s answer stream to its left answers and inject the finite list of corresponding outcomes.
:::
