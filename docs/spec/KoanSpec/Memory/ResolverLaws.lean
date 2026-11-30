import VersoManual
import Koan.Memory.ResolverLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on address resolver laws, which renders
`Koan.Memory.ResolverLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Address resolver laws: readable blocks" =>

:::moduleDocs (fingerprint := "9891947359198367717")
:::

:::readable Koan.Memory.Memory.lt_of_holds Koan.Memory.Memory.holds_iff (pin := Koan.Memory.Memory.holds) (fingerprint := "11215496774709444923")
*Theorems: holding an address.* An allocation that holds an address is
one of the memory. The allocation $`a` holds $`z` exactly when
$`M[a] = (k, \alpha, \vec{x}, \top, y)` with
$`y \le z \le y + |\vec{x}|`.
:::

:::readable Koan.Memory.Memory.pick_holds Koan.Memory.Memory.pick_eq_none Koan.Memory.Memory.resolve_holds Koan.Memory.Memory.resolve_eq_none Koan.Memory.Memory.resolve_of_holds (pin := Koan.Memory.Memory.pick) (pin := Koan.Memory.Memory.resolve) (fingerprint := "10812248639000131041")
*Theorems: the allocation picked holds the address.* The memory model's
pick holds the address, and it picks none exactly when no allocation
holds it. So whatever the proposal, the allocation an address resolves to
holds it; it resolves to none exactly when no allocation holds it; and an
allocation that holds it is the one it resolves to when it is proposed.
:::

:::readable Koan.Memory.Memory.IsRefinedBy.holds Koan.Memory.Memory.IsRefinedBy.resolve Koan.Memory.Memory.IsRefinedBy.rebuild (fingerprint := "10394309011749523141")
*Theorems: refinement keeps the allocation picked.* Memories that refine
each other hold the same addresses, resolve an address to the same
allocation on the same proposal, and rebuild the same pointer.
:::

:::readable Koan.Memory.Memories.fromAddr_mem Koan.Memory.Memories.fromAddr_frames Koan.Memory.Memories.fromAddr_rebuilds_self Koan.Memory.Memories.fromAddr_rebuilds_ne Koan.Memory.Memories.fromAddr_prov (pin := Koan.Memory.Memories.fromAddr) (fingerprint := "3152714045300617816")
*Theorems: what turning an integer into a pointer changes.* It keeps every
memory and the frames, and counts one more call in its own memory, and
none in any other. The pointer has the
provenance of an allocation that holds the address, or none, and then no
allocation holds it.
:::

:::readable Koan.Memory.Memories.fromAddr_of_holds Koan.Memory.Memories.fromAddr_transfer (fingerprint := "16425434234465356880")
*Theorems: every allocation that holds the address.* At each call, every
allocation $`a` with the address $`y` that holds the address $`z` is the
one picked under the resolver that proposes $`a`, which gives
$`(a, z - y)`. So the union over resolvers holds every choice at each call.
Two memories of a run with the same memory $`x` and the same count of
$`x` give the same pointer.
:::

:::readable Koan.Memory.Memories.IsRefinedBy.fromAddr (fingerprint := "10444960353799389024")
*Theorem: turning an integer into a pointer keeps refinement.* Under the
same resolver, in memories $`S \sqsubseteq S'`, it gives the same pointer
in both, and memories that refine each other.
:::

:::readable Koan.Memory.Memories.fromAddr_expose (fingerprint := "17166299817281767540")
*Theorem: a round trip.* When exposing $`(a, o)` gives the integer $`v`,
and after it $`a` has the address $`y`, with $`0 \le o` and
$`y + o < 2^P`, and $`a` holds $`v`, then turning $`v` back under the
resolver that proposes $`a` gives $`(a, o)` again.
:::
