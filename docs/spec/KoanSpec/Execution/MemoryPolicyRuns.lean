import VersoManual
import Koan.Execution.MemoryPolicyRuns
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on runs under every address policy,
which renders `Koan.Execution.MemoryPolicyRuns` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "Runs under every address policy: readable blocks" =>

:::moduleDocs (fingerprint := "5636141654167731847")
:::

:::readable Koan.Func.memBehaviour (pin := Koan.RunItems.withAddrs) (pin := Koan.observable) (fingerprint := "7640756250847220637")
*Definition: the behaviour under every policy.* The observable behaviour
with memory of the function $`f` of $`M` on the arguments $`\vec{a}`,
with the items $`L`, is

$$`\mathrm{beh}(f, \vec{a}) = \bigcup_{g} \mathrm{obs}(\mathrm{runs}_{L[\mathrm{addrs} := g]}(f, \vec{a}))`

the outcomes of its runs with memory under some address policy $`g` for
each memory, chosen once for every budget of fuel, with the resolvers of
$`L`. The spec's behaviour also lets the run choose its resolvers, below.
:::

:::readable Koan.Func.memBehaviour_of_observable (fingerprint := "10591740566619422362")
*Theorem: a run under one policy.* Each outcome of a run under one policy,
the canonical layout that `koan-ref` runs included, is an outcome of the
behaviour under every policy: the items under their own policies are the
items.
:::

:::readable Koan.Func.memBehaviour_isRefinedBy (fingerprint := "3122119859131926821")
*Theorem: refinement under each policy.* When the runs of $`f` on
$`\vec{a}` are refined by those of $`f'` on $`\vec{a}'` under each
policy, the behaviour of $`f` under every policy is refined by that of
$`f'`.
:::

:::readable Koan.Func.memRunsUnder Koan.Func.Kept (pin := Koan.RunItems.withResolvers) (fingerprint := "13969828519333605145")
*Definitions: the resolvers kept.* The runs of $`f` on $`\vec{a}` under
the policies $`g` and the resolvers $`k` are those with the items
$`L[\mathrm{addrs} := g, \mathrm{resolvers} := k]`. The resolvers $`k` are
kept under $`g` when those runs never end in UB, or when the runs under
$`g` end in UB under every resolver: the choice is angelic, so the spec
keeps the resolvers that avoid UB when one does (the human's ruling of
2026-11-20 on pmatos/funk#232, question A).
:::

:::readable Koan.Func.angelicBehaviour (fingerprint := "3891062271037454886")
*Definition: the spec's behaviour.* The observable behaviour with memory
of $`f` on $`\vec{a}`, with the items $`L`, is

$$`\mathrm{beh}^{\ast}(f, \vec{a}) = \bigcup_{g} \bigcup_{k \text{ kept under } g} \mathrm{obs}(\mathrm{runs}_{L[\mathrm{addrs} := g, \mathrm{resolvers} := k]}(f, \vec{a}))`

a union over the policies, which the implementation chooses, and over the
resolvers kept under each, which the run chooses to keep the program
defined. A union over every resolver would make the program UB when one
resolver ends in UB, which is not angelic.
:::

:::readable Koan.Func.angelicBehaviour_of_observable Koan.Func.angelicBehaviour_of_noUB (fingerprint := "17571383953764642992")
*Theorems: a run under one policy and resolver.* Each outcome of a run
under the policies and resolvers of its items is one of the spec's when
that resolver is kept, and so when those runs never end in UB, on any
path at any budget of fuel. So the outcomes of `koan-ref`, under the
canonical policy and resolver, are the spec's when its runs never end in
UB; when they do, another resolver may avoid the UB.
:::

:::readable Koan.Func.angelicBehaviour_isRefinedBy Koan.Func.angelicBehaviour_isRefinedBy_of_each (fingerprint := "795326193170571556")
*Theorems: refinement of the spec's behaviour.* The spec's behaviour of
$`f` is refined by that of $`f'` when each resolver kept for $`f'` under a
policy is matched by one kept for $`f` under it, whose runs those of $`f'`
refine. So a refinement that holds under each policy and resolver holds
of the spec's behaviour when $`f'` ends in UB under each policy and
resolver under which $`f` does. Without that, $`f'` could avoid UB under a
resolver that $`f` drops for it, and keep its outcomes there.
:::
