import VersoManual
import Koan.Execution.MemoryExposeLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on exposing in the state layer, which
renders `Koan.Execution.MemoryExposeLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Exposing in the state layer: readable blocks" =>

:::moduleDocs (fingerprint := "17962936261336186309")
:::

:::readable Koan.ExposesNot (pin := Koan.Memory.Memory.addrOf) (fingerprint := "14254481781652606516")
*Definition: exposes nothing in a memory.* A computation $`c` of the state
layer over the set monad exposes nothing in the memory $`x` when, on each
path that ends, from $`S` to $`S'`, every allocation $`b` has the same
address in $`S'(x)` as in $`S(x)`: $`\mathrm{addr}_{S'(x)}(b) = \mathrm{addr}_{S(x)}(b)`.
A new allocation has none, as an id that $`S(x)` does not have.
:::

:::readable Koan.exposesNot_lift Koan.ExposesNot.map Koan.ExposesNot.bind (fingerprint := "13345751933874229206")
*Theorems: building computations that expose nothing.* A computation with
no memory exposes nothing, and mapping the results of one that exposes
nothing, or sequencing two that expose nothing, exposes nothing.
:::

:::readable Koan.expose_apply Koan.expose_ub Koan.expose_ok (pin := Koan.instMonadMemoryStateT) (pin := Koan.Memory.Memories.expose) (fingerprint := "16614238192200483687")
*Theorems: how an exposure ends.* In the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad, the
{ref "The-koan-specification--Memory--The-memory-effect"}[memory effect]'s
exposure of $`p` in the memory $`x` ends from the memories $`S` in one of
two ways: with the integer and memories that
{ref "The-koan-specification--Memory--Address-policies"}[exposing] gives, or
in UB, for the reason that no address fits. It ends in UB exactly when the
pointer's allocation is one of $`x`, has no address, and no address may be
given to it. The memories it
ends with are $`S`, or $`S` with an allocation of $`x` that had no address
exposed.
:::

:::readable Koan.expose_hasOutcome Koan.expose_finitelyMany (pin := Koan.HasOutcome) (pin := Koan.FinitelyMany) (fingerprint := "14674055372986501757")
*Theorems: an exposure has one outcome.* From any memories an exposure has
an outcome, so it
{ref "The-koan-specification--Memory--Totality-with-memory"}[always has an outcome],
and at most one that ends, so it has
{ref "The-koan-specification--Memory--Ops-of-finitely-many-outcomes"}[finitely many].
:::

:::readable Koan.expose_writesNot Koan.expose_allocatesNot Koan.expose_exposesNot (pin := Koan.WritesNot) (pin := Koan.AllocatesNot) (fingerprint := "1607648520272235556")
*Theorems: exposing changes only an address.* For every memory $`y`, $`x`
included, an exposure in $`x` meets the
{ref "The-koan-specification--Memory--Memory-obligations"}[obligations]
that it writes no unit of $`y` and neither allocates nor frees in $`y`:
every block keeps its units and its shape, and the frames are kept. For
every memory $`y \ne x`, it exposes nothing in $`y`.
:::

:::readable Koan.ReadsNot.match_ok Koan.expose_readsNot_ne (pin := Koan.ReadsNot) (pin := Koan.ReadsNot.Match) (fingerprint := "9016326073186869046")
*Theorems: an exposure reads no other memory.* Results that differ only in
the memory $`y`, as it was in one and replaced in the other, match. So for
every memory $`y \ne x`, an exposure in $`x` meets the
{ref "The-koan-specification--Memory--Memory-obligations"}[obligation] that
it does not read $`y`: replacing $`y` changes neither the integer nor
whether no address may be given. It reads its own memory: the address it gives
depends on the addresses there.
:::

:::readable Koan.expose_refines (pin := Koan.StateRefinedBy) (fingerprint := "7628962332723050716")
*Theorem: exposing is monotone.* From memories that refine others, an
exposure gives the same integer and memories that refine the others', or
UB in both.
:::

:::readable Koan.alloc_exposesNot Koan.free_exposesNot Koan.load_exposesNot Koan.store_exposesNot (fingerprint := "8863274994310940561")
*Theorems: the other operations expose nothing.* Allocating, freeing,
loading and storing in $`x` expose nothing in any memory, $`x` included:
every allocation keeps its address, and a new one has none.
:::
