import VersoManual
import Koan.Execution.TraceShowsObs
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on streams of acts and the outcomes that diverge, which renders
`Koan.Execution.TraceShowsObs` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Streams and outcomes that diverge: readable blocks" =>

:::moduleDocs (fingerprint := "2345836209213421109")
:::

:::readable Koan.Stream.IsRefinedBy Koan.Stream.ShowsRefined Koan.Stream.IsRefinedBy.cat Koan.Stream.ShowsRefined.cat Koan.List.isRefinedBy_of_getElem? (fingerprint := "14149462908398638674")
*Definitions: refinement of streams.* The stream $`S` is refined by $`T` when
the same places have acts and each act of $`S` is refined by $`T`'s at its
place. The trace $`l` is refined by the first acts of $`T` when each act of
$`l` is refined by $`T`'s at its place.

*Theorems.* With $`l \sqsubseteq l'`, a stream $`S` refined by $`T` gives
$`l \cdot S` refined by $`l' \cdot T`, and a trace $`m` refined by the first
acts of $`T` gives $`l \mathbin{+\!\!+} m` refined by the first acts of
$`l' \cdot T`. Lists with acts at the same places, each refined by the
other's, refine each other.
:::

:::readable Koan.TOutcome.Diverges Koan.TOutcome.act?_closed Koan.TRun.exh Koan.TShows.ofObservable (fingerprint := "7283241767033361077")
*Definitions.* An outcome diverges when it is $`\mathsf{diverge}~t` or
$`\mathsf{reacts}~T`. The paths of a run that run out of fuel are taken by
their marked traces at each budget.

*Theorems.* The stream of an outcome that diverges is closed. A run whose
observable behaviour includes an outcome that diverges shows its outcome's
stream at every budget.
:::

:::readable Koan.Nat.exists_least Koan.Stream.exists_list Koan.Stream.Closed.eq_list (fingerprint := "3228959973160111751")
*Theorems: lemmas on numbers and streams.* A property that some
number has, a least number has. A stream with acts at its first $`q` places
has them as those of a list of length $`q`. A closed stream with no act at
some place has acts exactly at the places of a list.
:::

:::readable Koan.TShows.toObservable Koan.TOutcome.isRefinedBy_of_stream Koan.TOutcome.stream_isRefinedBy (fingerprint := "11915418726174225474")
*Theorems: from streams to outcomes.* A run that shows a closed stream at
every budget diverges: silently, after the stream's acts, when the stream
ends, and with the stream as its infinite trace when it does not. Its
outcome's stream is the stream. An outcome that diverges is refined by
another that diverges exactly when its stream is refined by the other's.
:::
