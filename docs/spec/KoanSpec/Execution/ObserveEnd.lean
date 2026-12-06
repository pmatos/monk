import VersoManual
import Koan.Execution.ObserveEnd
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the end of a return, which renders
`Koan.Execution.ObserveEnd` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The end of a return: readable blocks" =>

:::moduleDocs (fingerprint := "14159612463700041827")
:::

:::readable Koan.AddrRule Koan.AddrRule.ignore Koan.AddrRule.same Koan.AddrRule.exposed (fingerprint := "200577440686020321")
*Definition: an address rule.* An address rule $`\approx` is a reflexive
and transitive relation on the addresses of two allocations that the
renaming relates, each $`\bot` until its allocation is exposed. The laws
of the end of a return hold for each such rule. Three rules are defined:

* $`\mathsf{ignore}`: every two addresses match;
* $`\mathsf{same}`: two addresses match when they are equal, as
  refinement of blocks compares them;
* $`\mathsf{exposed}`: two addresses match when both are $`\bot` or
  neither is.

The spec takes $`\mathsf{ignore}`: the end of a return does not compare
addresses, and an address is seen only through the integers a run shows.
The human ruled this on 2026-11-20, on pmatos/funk#233. Rejected: $`\mathsf{same}`,
under which a pass could not move an exposed allocation.
:::

:::readable Koan.Memory.Block.SeenIn Koan.Memory.Block.OptSeenIn (fingerprint := "17784182939435805064")
*Definition: an allocation seen in another.* The block $`b` of the source
is seen in the block $`b'` of the target, its pointers replaced by $`f`,
when both have the same kind, alignment, liveness and size, $`b.\mathrm{addr}
\approx b'.\mathrm{addr}`, and, while $`b` is live, the units of $`b` with
their pointers replaced by $`f` are refined by those of $`b'`, one by one.
An allocation is seen in another when both are blocks, the first seen in the
second, or neither is an allocation the run made.
:::

:::readable Koan.End Koan.End.GlobalsMatch Koan.End.GlobalsMatch.nil Koan.End.GlobalsMatch.refl Koan.End.GlobalsMatch.comp Koan.End.SeenUnder (pin := Koan.End.instHRefinement) (fingerprint := "15178755144087777273")
*Definition: the end of a return.* The end of a return is
$`\langle \vec{v}, S, E, G\rangle` consisting of the returned values, the memories,
the ordered list of allocations that escaped, and the exported globals of the
function’s own table with their symbols and allocations.

*Definition: refinement of the ends of returns.* $`\langle \vec{v}, S,
E, G\rangle \sqsubseteq \langle \vec{v}', S', E', G'\rangle` when some one-to-one
renaming $`R` shows the first in the second:

* Each exported symbol in either end binds an allocation in the same memory
  in both ends. The renaming takes the source binding to the target binding.
  Their declaration order is immaterial. The identity satisfies this rule,
  two matching renamings compose, and any renaming matches two empty lists.
* $`|E| = |E'|`, and at each place $`k`, $`E_k = (x, a)` and $`E'_k = (x,
  a')` with $`R_x(a) = a'`;
* $`R` covers each pointer of $`\vec{v}`, and $`R^{S}(\vec{v}) \sqsubseteq
  \vec{v}'`;
* for each $`R_x(a) = a'`, the allocation $`a` of $`S_x` is seen in the
  allocation $`a'` of $`S'_x`, its pointers replaced by $`R^S`, and $`R`
  covers each pointer of its units while it is live.

So the world's handles keep their places, a dangling pointer of the source
is poison wherever it is, and the memory that no observer reaches is never
compared.
:::

:::readable Koan.ObservedEnd (fingerprint := "17153313515122895853")
*Definition: the end of a return, as the spec compares it.* The spec
compares the ends of returns by the address rule $`\mathsf{ignore}`, so
the addresses of the allocations the renaming relates are never compared.
:::

:::readable Koan.End.Reachable Koan.End.SeenUnder.reachable (fingerprint := "1101408034304848377")
*Definition: what an observer reaches.* An allocation is reachable from the
end of a return when an exported symbol names it, when it escaped, when a returned pointer that is not
dangling points into it, or when a pointer that is not dangling, held by a
unit of a live reachable allocation, points into it.

*Theorem: a renaming renames what an observer reaches.* A renaming that
shows the end of a return in another renames each reachable allocation.
:::
