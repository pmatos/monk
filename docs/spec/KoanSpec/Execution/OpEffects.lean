import VersoManual
import Koan.Execution.OpEffects
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on effect sets, which renders
`Koan.Execution.OpEffects` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Effect sets: readable blocks" =>

:::moduleDocs (fingerprint := "1528115033074042179")
:::

:::readable Koan.PoisonClass (fingerprint := "11048109357355508538")
*Definition: a poison class.* How an op treats {ref "The-koan-specification--Execution--Poison-and-immediate-UB"}[poison] operands.

```grammar Koan.PoisonClass
\mathit{class}
propagates   \mathsf{propagates}
exception    \mathsf{exception}
```

* $`\mathsf{propagates}`: a poison operand makes every result the op
  returns poison.
* $`\mathsf{exception}`: the op states its own rule for poison operands.
:::

:::readable Koan.MemSet Koan.MemSet.Has (fingerprint := "1065368235216514694")
*Definition: a set of memories.* The memories that an effect touches,
named by the dialect's memory names $`m`:

```grammar Koan.MemSet
\mathit{mems}
these   \{m_1, \dots, m_n\}
every   \top
```

A set of memories $`M` _holds_ $`m` when $`M` lists $`m`, or
$`M = \top`, every memory.
:::

:::readable Koan.Effects (fingerprint := "9922781990769551350")
*Definition: an effect set.* The effects of an op, a set drawn from:

* $`\mathsf{reads}~M`, $`\mathsf{writes}~M` and
  $`\mathsf{allocates}~M`: the op may read, write, or allocate or free in
  the memories of $`M`;
* $`\mathsf{mayUB}`: the op may end in immediate UB;
* $`\mathsf{mayPoison}`: on operands with no poison, a result of the op may
  be poison;
* $`\mathsf{observable}`: the op may add an event to the trace of the run;
* $`\mathsf{control}`: the op is a terminator.

The default is the empty set, $`\emptyset`: reads, writes and allocation
touch no memory, and no other effect is there. An op with the empty set is
_pure_ (ADR-2026-11-09-1541).
:::

:::readable Koan.Effects.all (fingerprint := "2584962810466184625")
*Definition: every effect.* $`\top_{\mathit{eff}}` reads, writes,
allocates and frees in every memory, and has every other effect. It is
what an op declares when nothing narrower is known of it, as of an
external call (ADR-2026-11-09-1541).
:::

:::readable Koan.MemSet.map Koan.Effects.map (fingerprint := "5116624429573479139")
*Definition: renaming memories.* For a map $`f` from one dialect's
memory names to another's, $`f(\{m_1, \dots, m_n\}) = \{f(m_1), \dots,
f(m_n)\}` and $`f(\top) = \top`. An effect set is renamed by renaming the
sets of memories of its reads, writes and allocation, and keeping its
other effects. A dialect's ops are seen so in a larger dialect that holds
its memories among others.
:::

:::readable Koan.DialectEffects (pin := Koan.Effects) (fingerprint := "12046260815458823865")
*Definition: the effect class.* Each dialect names its memories, and gives
each of its ops $`o` a
{ref "The-koan-specification--Execution--Poison-classes"}[poison class],
$`\mathrm{class}(o)`, and a set of effects, $`\mathrm{eff}(o)`, the
effects of the op's own rule. An op with a callee also has its callee's
effects, which $`\mathrm{eff}(o)` leaves out and the effects of an op in
place add ({ref "The-koan-specification--Execution--Function-summaries"}[function summaries]). Every op declares both, so that a dialect
added for new hardware states them too (ADR-2026-10-29-2016,
ADR-2026-11-09-1541).

The poison class says how the op treats poison operands; the effect
$`\mathsf{mayPoison}` says whether a result may be poison when no operand is
(ADR-2026-11-09-1541).

A dialect also states the effects at the places of a signature, by the
place's attributes and type: its parameter and result places, which its
hooks fill. The set is empty by default, so a dialect that states nothing
leaves its summaries as they are (#53). A dialect also says which of its
memories a module's data layout numbers:
$`\mathrm{num}(n)` is its memory that the layout numbers $`n`, if it has
one. Every dialect states it, none for a dialect with no numbered memory,
so that none leaves its globals out of its runs by omission. A run starts with each global's allocation in
the memory of its number
({ref "The-koan-specification--Memory--The-memories-a-run-starts-with"}[the memories a run starts with]).
:::
