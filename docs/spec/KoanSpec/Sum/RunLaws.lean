import VersoManual
import Koan.Sum.RunLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the runs of a sum, op by op, which
renders `Koan.Sum.RunLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Runs of a sum, op by op: readable blocks" =>

:::moduleDocs (fingerprint := "6512972313616292822")
:::

:::readable Koan.Dialect.sum.mapsDenote Koan.Dialect.sum.hooksDefault Koan.Dialect.sum.memHooksDefault (fingerprint := "14613470082729815479")
*Theorem: a morphism maps a sum's semantics.* Let $`\varphi` be a monad
morphism from $`m` to $`n`. If $`\varphi` maps the base's semantics in
$`m` to its semantics in $`n`, op by op, and maps the extension's so too,
then it maps the sum's: a base op's results are mapped to the sum's types,
and a morphism keeps mapping. So the tree of a run of the sum, which the
modes walk, has the sum's run with memory as its set when each side's tree
has its side's.

A sum's calls do the default at the places of a signature, in a monad and
wherever a run names its memories, when each side's do: a place of a base
type is the base's, and one of an extension type the extension's.
:::

:::readable Koan.Dialect.sum.opLiftsSetM_inl (fingerprint := "14058556821695190382")
*Theorem: a tied base op is tied in the sum.* An op of the base that runs
with memory by its rule in the set monad and keeps the memories does so in
the sum, wherever a run names the sum's memories: mapping its results to the
sum's types commutes with lifting it into the state layer.
:::

:::readable Koan.Dialect.sum.opExitLiftsSetM_inl (fingerprint := "1681819143402126241")
*Theorem: a base op whose exit is tied has a tied exit in the sum.* The exit
of an op of the base is its exit in the sum too. So when it goes where it
goes in the set monad and keeps the memories, it does so in the sum,
wherever a run names the sum's memories.
:::

:::readable Koan.FinitelyMany.map Koan.Dialect.sum.opsFinite (fingerprint := "6399487032032923604")
*Theorems: a sum's ops have finitely many outcomes.* Mapping the results of
a computation with memory keeps finitely many outcomes. So when each op of
the base has finitely many outcomes with memory, where the run names the
base's memories as the sum does, and each op of the extension does, each op
of the sum that runs by its own rule does.
:::

:::readable Koan.Dialect.sum.opsIgnoreMemory (fingerprint := "7376654779038020414")
*Theorem: a sum's ops ignore the memories where they touch none.* A base
op's effects in the sum are its own, with each memory renamed to the sum's
name for it, so a base op that declares no memory effect in the sum
declares none in the base; and mapping the results keeps a computation that
ignores the memories. So when each op of the base ignores
the memories where it declares no memory effect, where the run names the
base's memories as the sum does, and each op of the extension does, each
op of the sum that runs by its own rule does.
:::
