import VersoManual
import Koan.Execution.MemoryObligationLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on meeting the memory obligations, which
renders `Koan.Execution.MemoryObligationLaws` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "Meeting the memory obligations: readable blocks" =>

:::moduleDocs (fingerprint := "11665746297583506221")
:::

:::readable Koan.MemSet.map_map Koan.prefix_refl (fingerprint := "14434500156946886191")
*Theorem: renaming twice.* Renaming the memories of a set by $`f` and then
by $`g` renames them by $`g \circ f`. A list is a prefix of itself.
:::

:::readable Koan.SetM.lift_apply Koan.SetM.stateMap_apply (fingerprint := "6402222827394604994")
*Theorem: how a lifted or mapped computation ends.* A computation $`x` of
the set monad, run in the state layer from $`S`, ends in
$`\mathsf{ok}~(a, S)` for each $`\mathsf{ok}~a \in x`, and in
$`\mathsf{ub}~r` for each $`\mathsf{ub}~r \in x`. A computation $`c` of the
state layer with its results mapped by $`f` ends in
$`\mathsf{ok}~(f(a), S')` for each $`\mathsf{ok}~(a, S') \in c(S)`, and in
UB as $`c` does.
:::

:::readable Koan.writesNot_lift Koan.allocatesNot_lift Koan.readsNot_lift (fingerprint := "15622782982062346601")
*Theorem: a computation with no memory meets every memory obligation.* A
computation of the set monad, run in the state layer, ends with the
memories it started with. So it writes no unit of any memory, neither
allocates nor frees in any memory, and reads no memory: from
$`S[x := m]` it ends as it ends from $`S`, with $`S[x := m]`, which agrees
with $`S` off $`x` and whose units of $`x` are those of $`m`.
:::

:::readable Koan.WritesNot.map Koan.AllocatesNot.map Koan.ReadsNot.map (fingerprint := "415617342447490108")
*Theorem: mapping the results keeps the obligations.* If $`c` writes no
unit of $`x`, neither allocates nor frees in $`x`, or does not read $`x`,
then so does $`f \mathbin{<\$>} c`, for every $`f`: mapping changes the
results and not the memories.
:::

:::readable Koan.DialectMemDenote.ofSetM Koan.DialectMemDenote.ofSetM_writesNot Koan.DialectMemDenote.ofSetM_readsNot Koan.DialectMemDenote.ofSetM_allocatesNot (fingerprint := "14350252813686485218")
*Definition: the semantics with memory of a dialect whose ops touch no
memory.* At every naming $`\rho`, each op runs, exits and picks its
callee by its rules in the set monad, lifted into the state layer, and
keeps the memories.

*Theorem: such a dialect meets the memory obligations.* At every naming
$`\rho` and for every memory $`x` of the run, what each of its ops runs by
its own rule writes no unit of $`x`, does not read $`x`, and neither
allocates nor frees in $`x`, whatever the op declares.
:::

:::readable Koan.NoUB.map Koan.noUB_lift Koan.NoUB.of_lift (fingerprint := "5292463865919319001")
*Theorems: no UB through mapping and lifting.* Mapping the results of a
computation that never ends in UB gives one that never does. A computation
$`x` of the set monad with $`\mathsf{ub}~r \notin x` for every $`r` never
ends in UB in the state layer; and if, lifted into the layer, it never ends
in UB from some memories, then $`\mathsf{ub}~r \notin x` for every $`r`.
:::

:::readable Koan.DialectMemDenote.ofSetM_liftsSetM Koan.NeverUB.ofSetM Koan.MakesNoPoison.ofSetM (pin := Koan.LiftsSetM) (fingerprint := "7407151641160354436")
*Theorem: a dialect whose ops touch no memory lifts the set monad.* Its
semantics with memory is its semantics in the set monad, lifted, at every
naming: the two are
{ref "The-koan-specification--Memory--Runs-with-memory"}[tied].

*Theorem: its effects with memory are its effects in the set monad.* An
op of such a dialect that never ends in UB in the set monad never ends in
UB with memory, at every naming and from every memories, and one that
makes no poison in the set monad makes none with memory.
:::

:::readable Koan.OwnRuleHas.ofLifts Koan.NeverUB.ofLifts Koan.MakesNoPoison.ofLifts (pin := Koan.OpLiftsSetM) (fingerprint := "13889633910952418953")
*Theorems: the obligations of an op that touches no memory.* What an op
that is
{ref "The-koan-specification--Memory--Runs-with-memory"}[tied] runs by its
own rule has every property that each computation of the set monad, lifted
into the layer, has: so it writes, reads and allocates in no memory, at
every layout and naming. If it never ends in UB in the set monad, it never
does with memory, and if it makes no poison in the set monad, it makes none
with memory. The core dialect meets its effect obligations so, op by op.
:::

:::readable Koan.NeverUB.setM Koan.MakesNoPoison.setM (pin := Koan.LiftsSetM) (fingerprint := "13108731797329271365")
*Theorem: back to the set monad.* In a dialect whose semantics with memory
lifts its semantics in the set monad, an op that never ends in UB with
memory never ends in UB in the set monad, and one that makes no poison
with memory makes none in the set monad. The proof runs the op from the
empty memories of a run whose one memory name is $`()`. So the theorems
over runs in the set monad, such as the soundness of function summaries,
use the obligations through this tie.
:::
