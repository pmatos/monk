import VersoManual
import Koan.Memory.Model
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the memory model, which renders
`Koan.Memory.Model` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "The memory model: readable blocks" =>

:::moduleDocs (fingerprint := "11873989888865480222")
:::

:::readable Koan.Memory.AllocId (fingerprint := "11401156343561318334")
*Definition: an allocation id.* An allocation $`a \in \mathbb{N}` is named
by its place in the order of its memory's allocations: the first is
$`0`, the next $`1`, and so on. An id is never reused, so a pointer into a
freed allocation can never reach a later one.
:::

:::readable Koan.Memory.Pointer (fingerprint := "10167674621523614579")
*Definition: a pointer.* A pointer is a pair $`(a^?, o)`: the allocation
$`a` it has _provenance_ for, if any, and an offset $`o \in \mathbb{Z}`
into it, counted in units.

```grammar Koan.Memory.Pointer
\mathit{ptr}
prov,offset   (a^?, o)
```

The offset may be negative or past the end of the allocation: only an
access through the pointer must be in bounds. A pointer with no
provenance, $`(\epsilon, o)`, can access no allocation.
:::

:::readable Koan.Memory.MemUnit (fingerprint := "9519317073822074924")
*Definition: a unit.* A unit of a memory whose units are $`u` bits wide
holds concrete bits, poison, or a fragment of a pointer:

```grammar Koan.Memory.MemUnit
\mathit{unit}
bits     \mathsf{bits}~b
poison   \mathsf{poison}
frag     \mathsf{frag}~m~p~i
```

* $`\mathsf{bits}~b`: the $`u` bits $`b`.
* $`\mathsf{poison}`: poison. Fresh memory holds it.
* $`\mathsf{frag}~m~p~i`: the fragment $`i` of the pointer $`p` of the
  memory $`m`. A pointer stored to memory takes several units, one fragment
  each, so a pointer copied unit by unit keeps its provenance
  (ADR-2026-11-09-1542). A unit has no type, so the fragment records the
  memory its pointer belongs to, and a pointer of one memory is never read
  back as a pointer of another (ADR-2026-11-12-2125).
:::

:::readable Koan.Memory.AllocKind (fingerprint := "4625898687939544652")
*Definition: an allocation kind.* Every allocation has a kind
(ADR-2026-11-09-1542):

```grammar Koan.Memory.AllocKind
\mathit{kind}
stack,global,heap,function   \mathsf{stack} \mid \mathsf{global} \mid \mathsf{heap} \mid \mathsf{function}
```

* $`\mathsf{stack}`: it lives until the call that made it returns
  (ADR-2026-11-09-1548).
* $`\mathsf{global}`: it lives for the whole run (ADR-2026-11-09-1546).
* $`\mathsf{heap}`: it comes from an external call, such as one to
  `malloc`.
* $`\mathsf{function}`: it is the address of a function, with no units,
  made when the run starts and live for the whole run (the human's ruling
  of 2026-11-19 on #48, Q1).

Managed memory can be added as another kind.
:::

:::readable Koan.Memory.Block (fingerprint := "3929066183669887275")
*Definition: an allocation's block.* A block is a tuple
$`(k, \alpha, \vec{x}, \ell, y^?, c)`: its kind $`k`, its alignment
$`\alpha \in \mathbb{N}`, its units $`\vec{x}`, whether it is live,
$`\ell \in \{\mathsf{true}, \mathsf{false}\}`, its address
$`y^?`, a number given once it is exposed, or $`\bot`, and whether it is
constant, $`c \in \{\mathsf{true}, \mathsf{false}\}`. Its size is $`|\vec{x}|`. The alignment
counts units: it is what every address the block may be given is a
multiple of, so that an op that accesses memory can check an access
against it (pmatos/funk#231). The ops that allocate give a power of two, as the human
ruled on 2026-11-11, and validation rejects any other. A freed block keeps
its units, but no access may reach them. A block has no address until it
is exposed, and then keeps the one it was given (pmatos/funk#232;
{ref "The-koan-specification--Memory--Addresses"}[addresses]). A constant
block may be read and not written: a run starts with a constant global's
block so (ADR-2026-11-09-1546), and a store to it faults, so writing a
constant global is UB when the write runs (the human's ruling of
2026-11-20 on #49, Q2). No op allocates a constant block. Below, a block
whose address and constness do not matter is written $`(k, \alpha, \vec{x}, \ell)`.
:::

:::readable Koan.Memory.Block.shape (fingerprint := "13623015109205805042")
*Definition: a block's shape.* The shape of a block is everything but what
its units hold and its address:
$`\mathrm{shape}(k, \alpha, \vec{x}, \ell, y^?, c) = (k, \alpha, |\vec{x}|, \ell, c)`.
Two memories with the same shapes, block by block, have the same
allocations: an access lands or faults in the same way in both.
:::

:::readable Koan.Memory.Memory (fingerprint := "6367441294402966688")
*Definition: a memory.* A memory $`M` is the list of its blocks, in the
order they were allocated, so that the block of the allocation $`a` is
$`M[a]`. Each memory of a module is one such list, with its own
allocations and its own unit width $`u`.
:::

:::readable Koan.Memory.Fault Koan.Memory.Fault.reason (fingerprint := "10032047221345245802")
*Definition: a fault.* An access that fails is immediate UB, for one of
five reasons (ADR-2026-11-09-1542; the human's rulings of 2026-11-11 on
pmatos/funk#231 for $`\mathsf{misaligned}` and of 2026-11-20 on #49 for
$`\mathsf{constant}`):

```grammar Koan.Memory.Fault
\mathit{fault}
noProvenance   \mathsf{noProvenance}
freed          \mathsf{freed}
outOfBounds    \mathsf{outOfBounds}
misaligned     \mathsf{misaligned}
constant       \mathsf{constant}
```

* $`\mathsf{noProvenance}`: the pointer has no provenance for an
  allocation of the memory.
* $`\mathsf{freed}`: the pointer's allocation is freed.
* $`\mathsf{outOfBounds}`: the access touches a unit outside its
  allocation.
* $`\mathsf{misaligned}`: the access is not aligned at every address its
  allocation may be given.
* $`\mathsf{constant}`: the access is a store to a constant allocation.

Each has a reason in words, which a run that faults gives for its UB.
:::

:::readable Koan.Memory.Block.read Koan.Memory.Block.write (fingerprint := "3527199751412236734")
*Definition: reading and writing a block.* Reading $`n` units of a block
from offset $`o` gives $`\vec{x}[o \,..\, o + n]`, its units from $`o` on,
at most $`n` of them. Writing the units $`\vec{y}` at offset $`o` puts
them in place of the units from $`o` on:

$$`(k, \alpha, \vec{x}, \ell)[o := \vec{y}] = (k,~ \alpha,~ \vec{x}[0 \,..\, o]~\vec{y}~\vec{x}[o + |\vec{y}| \,..\,],~ \ell)`

The kind, the alignment, the liveness, the address and the constness stay
as they were, and so does the size when
the units fit, $`o + |\vec{y}| \le |\vec{x}|`. A store writes only units
that fit, as its access checks.
:::

:::readable Koan.Memory.Block.kill (fingerprint := "17944535801004798620")
*Definition: a freed block.* $`\mathrm{kill}(k, \alpha, \vec{x}, \ell) = (k, \alpha, \vec{x}, \mathsf{false})`:
the block, no longer live, with its kind, its alignment, its units, its
address and its constness.
:::

:::readable Koan.Memory.Memory.empty (fingerprint := "854832651740613953")
*Definition: the empty memory.* Before anything is allocated, a memory has
no blocks: $`M = \epsilon`.
:::

:::readable Koan.Memory.Memory.alloc (fingerprint := "6772329482901543017")
*Definition: allocating.* Allocating $`n` units of kind $`k`, aligned to
$`\alpha` units, in $`M` adds one live block of $`n` poisons at the end,
and gives the pointer to its first unit:

$$`\mathrm{alloc}_k(M, n, \alpha) = \big((|M|, 0),~ M~(k, \alpha, \mathsf{poison}^n, \mathsf{true}, \bot, \mathsf{false})\big)`

The new allocation's id is $`|M|`, which no allocation had before, it
has no address, $`\bot`, and it is not constant.
Provenance comes only from allocations: a pointer has provenance for an
allocation because the allocation gave it, or because it was computed from
one that did. A pointer that names an id not yet allocated has none, and
every access through it faults.
:::

:::readable Koan.Memory.Memory.free (fingerprint := "6526311386017672532")
*Definition: freeing.* Freeing the allocation $`a` kills its block,
$`M[a] := \mathrm{kill}(M[a])`, and changes nothing else. The block stays in the memory, so no id is
reused. Freeing never faults: freeing a block that is already freed, or an
id the memory does not have, changes nothing. The run frees a call's stack
allocations when it returns (ADR-2026-11-09-1548), and an external call
frees a heap allocation.
:::

:::readable Koan.Memory.Memory.locate (fingerprint := "12213790466335640577")
*Definition: where an access lands.* An access of $`n` units through the
pointer $`(a^?, o)` lands in the allocation $`a`, at offset $`o`, when all
of these hold; otherwise it faults with the first that fails:

* $`a` is given, and $`M` has a block $`M[a] = (k, \alpha, \vec{x}, \ell)`;
  otherwise $`\mathsf{noProvenance}`;
* the block is live, $`\ell = \mathsf{true}`; otherwise $`\mathsf{freed}`;
* every unit it touches is inside the block, $`0 \le o` and
  $`o + n \le |\vec{x}|`; otherwise $`\mathsf{outOfBounds}`.
:::

:::readable Koan.Memory.Memory.load (fingerprint := "3094630476591316306")
*Definition: loading.* Loading $`n` units through $`p` gives the $`n`
units of its allocation's block from its offset on, $`\vec{x}[o \,..\, o + n]`,
or the fault of its access.
:::

:::readable Koan.Memory.Memory.store (fingerprint := "12325770861507929430")
*Definition: storing.* Storing the units $`\vec{y}` through $`p` gives the
fault of its access, an access of $`|\vec{y}|` units, when it faults;
otherwise it faults with $`\mathsf{constant}` when its allocation's block
is constant, and writes the units into the block at its offset,
$`M[a] := M[a][o := \vec{y}]`, when it is not. No other unit and no other
allocation changes.
:::

:::readable Koan.Memory.Memory.aligned (fingerprint := "16274268681558052325")
*Definition: an aligned access.* An access through the pointer
$`(a^?, o)` aligned to $`\alpha` units is _aligned_ in $`M` when, if
$`M` has the block $`M[a] = (k, \alpha_b, \vec{x}, \ell)`,

$$`\alpha \mid \alpha_b \quad\text{and}\quad \alpha \mid o`

A block has no address. Every address it may be given is a multiple of
its alignment $`\alpha_b`, and the access's address is that plus $`o`. So
the access is aligned at every address its block may be given exactly
when $`\alpha` divides both, and that is what aligned means (the human's
ruling of 2026-11-14 on pmatos/funk#388; rejected: aligned at some address, under
which no pass or backend could rely on an alignment promise). An access through a pointer that names no
block of $`M` is aligned: it faults with $`\mathsf{noProvenance}`.
So an access aligned to 4 into a block aligned to 2 is misaligned, even
at offset 0, and one aligned to 1 is always aligned.
:::

:::readable Koan.Memory.Memory.loadAligned Koan.Memory.Memory.storeAligned (fingerprint := "13393143861382524237")
*Definition: aligned loads and stores.* An op's load or store carries
an alignment, and a misaligned access is immediate UB (the human's ruling
of 2026-11-11 on pmatos/funk#231). The aligned load of $`n` units through $`p`,
aligned to $`\alpha` units, is the plain load, which faults first; when
the plain load succeeds, it gives its units if the access is aligned, and
faults with $`\mathsf{misaligned}` if not. The aligned store of
$`\vec{y}` is the plain store, in the same way.
:::
