import VersoManual
import Koan.Core.FieldShape
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a field's units and alignment, which
renders `Koan.Core.FieldShape`: the least power of two and a field's units
and alignment, which the core rules of a layout and the System V classes of
an aggregate that a tail call passes by value both read.
-/

#doc (Manual) "A field's units and alignment: readable blocks" =>

:::moduleDocs (fingerprint := "13202350940588773406")
:::

:::readable Koan.Core.pow2AtLeast Koan.Core.pow2AtLeast.go Koan.Core.pow2AtLeast.two_mul_le Koan.Core.pow2AtLeast.go_spec Koan.Core.pow2AtLeast_eq (fingerprint := "4098410353750124288")
*Definition: the least power of two at least a number.* $`\mathrm{pow2}(n)`
doubles $`1` while it is below $`n`, at most $`n` times. It is the least
power of two that is at least $`n`, Lean's `Nat.nextPowerOfTwo`: each
doubling keeps a power of two that no power of two at least $`n` is below,
and $`n` doublings reach $`n`. It is written as a loop of at most $`n`
steps, by structural recursion, so the rules that use it rest on no axiom.
:::

:::readable Koan.Core.Ty.fieldShape (fingerprint := "10494008449699813761")
*Definition: a core field's units and alignment.* In the memory $`n` of a
module whose memories have the entries $`\ell`, with $`e = \ell(n)`, a field
of a core type takes (ADR-2026-11-16-1546):

$$`\begin{aligned} \mathrm{shape}(\mathsf{i}W) &= (u_W,~\mathrm{pow2}(u_W)) \\ \mathrm{shape}(\mathsf{ptr}\langle M \rangle) &= (u_P,~a) \quad\text{where } P = \mathrm{ptr}_{\ell(M)} \end{aligned}`

where $`u_W` is $`W` bits in whole units of $`e`, and $`a` is the alignment
that $`e` gives its pointers when $`M = n` and it writes one, and
$`\mathrm{pow2}(u_P)` otherwise. A float type $`\mathsf{float}\langle e,m \rangle`
takes the units of its $`1 + e + m` bits, as $`\mathsf{i}(1+e+m)` does:
$`\mathrm{shape}(\mathsf{float}\langle e,m \rangle) = (u_{1+e+m},~\mathrm{pow2}(u_{1+e+m}))`.
So every core type may be a field (pmatos/funk#236). These are the units and the
alignment that $`\mathsf{alloca}` gives one value of a field's type.
:::
