import VersoManual
import Koan.Memory.PolicyLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on address policy laws, which renders
`Koan.Memory.PolicyLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Address policy laws: readable blocks" =>

:::moduleDocs (fingerprint := "9511245045956408905")
:::

:::readable Koan.Memory.alignUp_le (fingerprint := "7377809321286103324")
*Theorem: aligning up.* A multiple of $`\alpha` that is at least $`c` is
at least $`\lceil c \rceil_\alpha`.
:::

:::readable Koan.Memory.Memory.admits_of_fits Koan.Memory.Memory.lt_of_admits Koan.Memory.Memory.fallback_admits Koan.Memory.Memory.admits_alignUp Koan.Memory.Memory.fallback_eq_none (pin := Koan.Memory.Memory.admits) (pin := Koan.Memory.Memory.fallback) (fingerprint := "10229819901527249548")
*Theorems: the fallback.* An address that fits may be given, and only to
an allocation of the memory. The fallback may be given. When no address
fits a freed allocation but some may be given, $`\lceil lo \rceil_\alpha`
may be given, so the fallback is none exactly when no address may be
given.
:::

:::readable Koan.Memory.Memory.choose_admits Koan.Memory.Memory.choose_eq_none Koan.Memory.Memory.choose_of_admits (pin := Koan.Memory.Memory.choose) (fingerprint := "12548931501018294662")
*Theorems: the address given may be given.* Whatever the proposal, the
address given may be given; none is given exactly when no address may be;
and an address that may be given is the one given when it is proposed.
:::

:::readable Koan.Memory.Memory.IsRefinedBy.places Koan.Memory.Memory.IsRefinedBy.admits Koan.Memory.Memory.IsRefinedBy.choose (pin := Koan.Memory.Memory.places) (fingerprint := "3971750834621872268")
*Theorems: refinement keeps the places.* Memories that refine each other
have the same places, so a policy proposes the same address in both, the
same addresses may be given in both, and the same address is given on the
same proposal.
:::

:::readable Koan.Memory.Memories.expose_of_some Koan.Memory.Memories.expose_of_none Koan.Memory.Memories.expose_transfer Koan.Memory.Memories.expose_eq_none Koan.Memory.Memories.expose_cases (pin := Koan.Memory.Memories.expose) (fingerprint := "2332447429432010339")
*Theorems: what exposing gives.* Exposing $`(a, o)` when $`a` has the
address $`y` gives $`y + o`, wrapped, and changes nothing. When $`a` has no
address, it gives the address that $`\mathrm{choose}` gives, and the
memories with $`a` exposed there. Exposing in two memories of a run with
the same memory $`x` gives the same integer, or none in both, and keeps
both or replaces $`x` in both by the same memory. Exposing gives none
exactly when $`a` is an allocation of $`x` with no address and no address
from $`1` to $`2^P - 1` may be given to it. So exposing either changes
nothing, or gives an allocation that had no address one that may be given.
:::

:::readable Koan.Memory.Memories.expose_of_admits Koan.Memory.Memories.expose_expose (fingerprint := "8463936285990801872")
*Theorems: every address that may be given, once.* At each exposure, every
address $`y` that may be given to an allocation with no address is the one
given under the policy that proposes $`y`. Exposing the same pointer again,
under any policy, gives the same integer and changes nothing.
:::

:::readable Koan.Memory.Memories.IsRefinedBy.expose (fingerprint := "9351313714432927271")
*Theorem: exposing keeps refinement.* Exposing the same pointer under the
same policy in memories $`S \sqsubseteq S'` gives none in both, or the same
integer in both with memories that refine each other.
:::
