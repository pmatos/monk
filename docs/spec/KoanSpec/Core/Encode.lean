import VersoManual
import Koan.Core.Encode
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core's values in memory, which
renders `Koan.Core.Encode` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The core's values in memory: readable blocks" =>

:::moduleDocs (fingerprint := "15075932547387016123")
:::

:::readable Koan.Core.Ty.units? (fingerprint := "17505990364166295820")
*Definition: the size of a type.* In a memory whose units are $`u` bits
wide, under the layout $`l`:

$$`\mathrm{size}(\mathsf{i}N) = \lceil N / u \rceil \qquad \mathrm{size}(\mathsf{float}\langle e,m\rangle) = \lceil (1+e+m) / u \rceil \qquad \mathrm{size}(\mathsf{ptr}\langle N\rangle) = \lceil p_N / u \rceil`

where $`p_N` is the width of the pointers of memory $`N` in $`l`'s entry
for it. A float takes the size of the integer of its width (pmatos/funk#264). A
pointer type whose memory $`l` does not declare has no size.
:::

:::readable Koan.Core.Ty.encode? Koan.Core.Ty.decode? (fingerprint := "2989094744268383")
*Definition: the core's values in units.* A value of $`\mathsf{i}N` is
encoded and decoded as an integer of $`N` bits, a value of
$`\mathsf{float}\langle e,m\rangle` as the integer of its $`1+e+m` bits,
its IEEE bit pattern, and a value of
$`\mathsf{ptr}\langle N\rangle` as a pointer type that takes
$`\mathrm{size}(\mathsf{ptr}\langle N\rangle)` units, in the byte order
$`o`. A type without a size has neither.
:::

:::readable Koan.Core.Ty.encode?_length Koan.Core.Ty.units?_isSome (fingerprint := "13061299198381218515")
*Theorem: an encoding takes its type's size.* When a value of $`t` has an
encoding $`\vec{x}`, $`\mathrm{size}(t) = |\vec{x}|`. Every integer type
and every float type has a size, and so has a pointer type whose memory
the layout declares, and no other type has one.
:::

:::readable Koan.Core.Ty.decode?_encode? (fingerprint := "8020691227405364088")
*Theorem: the core's values round trip.* For a valid layout, a valid type
$`t`, units of $`u > 0` bits and every byte order $`o`, decoding the
encoding of a value $`v` of $`t`, poison included, gives $`v` back.
:::
