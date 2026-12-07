import VersoManual
import Koan.Core.MemRules
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core's rules with memory, which
renders `Koan.Core.MemRules` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The core's rules with memory: readable blocks" =>

:::moduleDocs (fingerprint := "6555393966459597648")
:::

:::readable Koan.Core.Op.memDenote? Koan.Core.Op.memExit? Koan.Core.memDenoteIn (pin := Koan.Core.denoteWith) (pin := Koan.MonadMemory) (pin := Koan.Core.allocaRule) (fingerprint := "10787910201291709483")
*Definition: the core's rules with memory.* Let $`m` be a monad with
choice, UB and the
{ref "The-koan-specification--Memory--The-memory-effect"}[memory effect] on
the memories of a run, where each memory $`y` of the run has the layout
entry $`\ell(y)`, the run names the core's memory $`x` as $`\rho(x)`, and
it gives each op the
{ref "The-koan-specification--Memory--The-items-a-run-gives-each-op"}[items]
$`L`. The core's rules with memory are its rules in $`m`, at $`\ell`,
$`\rho` and $`L`: an op that accesses the core's memory $`x` accesses the run's
memory $`\rho(x)` and reads its unit, byte order and pointer width from the
entry $`\ell(\rho(x))` (ADR-2026-11-13-0906). The rule with memory of
$`\mathsf{alloca}` is its
{ref "The-koan-specification--Memory--Stack-allocation-rules"}[stack allocation rule],
which allocates in the memory $`\rho(N)` of its result $`\mathsf{ptr}\langle N \rangle`,
and that of $`\mathsf{load}` its
{ref "The-koan-specification--Memory--Load-rules"}[load rule], which loads
from the memory $`\rho(N)` of its pointer, and that of $`\mathsf{store}`
its {ref "The-koan-specification--Memory--Store-rules"}[store rule], which
stores to the memory $`\rho(N)` of its pointer, those of the load and
store of a pointer their
{ref "The-koan-specification--Memory--Pointer-load-and-store-rules"}[pointer load and store rules],
those of the load and store of a float their
{ref "The-koan-specification--Memory--Float-load-and-store-rules"}[float load and store rules],
that of $`\mathsf{memcpy}` and $`\mathsf{memmove}` their
{ref "The-koan-specification--Memory--Copy-and-move-rules"}[copy and move rule],
which reads and writes the memory $`\rho(N)` of its pointers, and that of
$`\mathsf{memset}` its {ref "The-koan-specification--Memory--Fill-rules"}[fill rule],
which writes the memory $`\rho(N)` of its pointer, and those of
$`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}` their
{ref "The-koan-specification--Memory--Rules-of-pointers-as-integers"}[rules],
which expose a pointer of the memory $`\rho(N)` or turn an integer back
into one; these and $`\mathsf{asm}` are the core ops that touch memory.
None of the others has a rule without memory, and $`\mathsf{asm}` has no
rule here: the core's semantics with memory runs it by the projection of
every world (below). The rule with
memory of $`\mathsf{fieldaddr}~s~j` is its
{ref "The-koan-specification--Memory--Field-address-rules"}[result] in the
layout $`L.\mathrm{layout}(s)`, given at once, and that of
$`\mathsf{globaladdr}~s` its
{ref "The-koan-specification--Memory--Global-address-rules"}[result] where
the run places the global $`s` under $`\rho`, given at once, and that
of $`\mathsf{funcaddr}~f` its
{ref "The-koan-specification--Memory--Function-address-rules"}[result] where
the run places the function $`f` under $`\rho`, given at once: none
touches memory, but each reads an item, so none has a rule without
memory. Volatile loads and stores stop at the world-free volatile-access UB before consulting memory. Every other op
touches no memory and reads no item, so its
rule with memory, as an op that is not a terminator and as a terminator,
is its
{ref "The-koan-specification--Execution--Core-op-semantics"}[rule].

The core's semantics in $`m` at $`\ell`, $`\rho` and $`L`, with $`z` for an op
with no rule, gives each op its rule with memory, and $`z(p)` to an op
$`p` that has none, and resolves an indirect callee against the same table of module items,
by the ids that the run places functions at under $`\rho`, the ids that
$`\mathsf{funcaddr}` gives.
:::

:::readable Koan.Core.memCopyRule_map Koan.Core.memDenoteIn_mapsDenote (pin := Koan.Core.memCopyRule) (fingerprint := "8276653279229823262")
*Theorem: the core's rules with memory mean the same in both monads.* For
monads $`m` and $`n` with choice, UB and the memory effect, a morphism
$`\varphi` from $`m` to $`n` that keeps choice, UB, allocation, loads,
stores, exposing and turning integers back into pointers maps the core's semantics with memory in $`m` at $`\ell`, $`\rho` and
$`L` to its semantics with memory in $`n`, op by op, when it maps what an
op with no rule does. $`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}` and $`\mathsf{funcaddr}`
map because their rules give their results at once, and $`\varphi(\mathsf{pure}~r) = \mathsf{pure}~r`.
Volatile loads and stores stop at the world-free volatile-access UB before consulting memory. Every other op but $`\mathsf{alloca}`, the loads, the stores, the
copies and moves, the fills, $`\mathsf{ptr\_expose}` and
$`\mathsf{ptr\_from\_int}` follows from the theorem above; $`\mathsf{alloca}` maps because
$`\varphi` maps its allocation to the same allocation in $`n`, and
mapping the pointer to the result comes after it in both.
$`\mathsf{load}` maps because $`\varphi` maps the UB of a poison pointer
to UB for the same reason, and a load to the same load in $`n`, and
decoding its units comes after it in both. $`\mathsf{store}` maps in the
same way, by its UB on a poison pointer and its store, after which it
gives no result in both. A copy or a move maps because $`\varphi` maps
returning no result to the same, UB to UB for the same reason, its load
and its store to the same load and store, and its choice of a poison
length's bits to the same choice; a fill maps in the same way, by its
store and with no load
({ref "The-koan-specification--Memory--Fill-rules"}[the fill rules]).
$`\mathsf{ptr\_expose}` maps because $`\varphi` maps the UB of a poison
pointer to the same UB and an exposure to the same exposure, and
$`\mathsf{ptr\_from\_int}` because it maps turning an integer back into a
pointer to the same. The
{ref "The-koan-specification--Memory--The-state-layer"}[translation through the layer]
keeps allocation, loads, stores, exposing and turning integers back into
pointers.
:::

:::readable Koan.Core.memDenoteAt Koan.Core.instDialectMemDenote (pin := Koan.DialectMemDenote) (fingerprint := "1292436752646745896")
*Definition: the core's semantics with memory.* At the layout entries
$`\ell`, the naming $`\rho` and the items $`L`, the core's
{ref "The-koan-specification--Memory--Memory-obligations"}[semantics with memory]
runs each op by its rule with memory in the
{ref "The-koan-specification--Memory--The-state-layer"}[state layer] over
the set monad; an op with no rule has no way to end, as in the set monad.
It is given op by op, not by lifting the core's semantics in the set
monad, so an op that touches memory joins it with its own rule, as
$`\mathsf{alloca}`, the loads and stores, the copies and moves and the
fills do. An $`\mathsf{asm}` block runs by the projection of every world
(`asmMemoryStep`), as the assembly sections of the traces chapter define.
:::

:::readable Koan.Core.Op.liftsSetM (pin := Koan.OpLiftsSetM) (fingerprint := "17816522136770046878")
*Theorem: every core op that touches no memory and reads no item is tied.*
For every core op $`p` but $`\mathsf{alloca}`, the loads, the stores,
$`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and moves, the
fills, $`\mathsf{ptr\_expose}`, $`\mathsf{ptr\_from\_int}`, $`\mathsf{asm}` and the
indirect calls, tail or not, at every
layout $`\ell`,
naming $`\rho` and record of items $`L`, on every operand vector, $`p`'s meaning with
memory, its exit and its rule to pick a callee are those in the set monad,
lifted into the state layer: it keeps the memories. Lifting
{ref "The-koan-specification--Memory--Runs-with-memory"}[keeps choice and UB],
and maps an op with no rule, which has no way to end in the set monad, to
one with no way to end in the layer, so the theorem above maps the core's
semantics in the set monad to its semantics with memory, op by op. The
core's obligations with memory follow from each op's own tie
({ref "The-koan-specification--Memory--Core-functions-with-memory"}[core functions with memory]).
$`\mathsf{alloca}`, the loads and stores of an integer, a pointer or a
float, the copies and moves, the fills, $`\mathsf{ptr\_expose}` and
$`\mathsf{ptr\_from\_int}` and $`\mathsf{asm}`, the core ops that touch memory, are not tied: none has a rule in the set monad.
$`\mathsf{asm}` runs by the projection of every world, and each of the others meets each
obligation with memory by its own rule
({ref "The-koan-specification--Memory--Stack-allocation-obligations"}[stack allocation obligations],
{ref "The-koan-specification--Memory--Load-obligations"}[load obligations],
{ref "The-koan-specification--Memory--Store-obligations"}[store obligations],
{ref "The-koan-specification--Memory--Copy-and-move-obligations"}[copy and move obligations],
{ref "The-koan-specification--Memory--Fill-obligations"}[fill obligations],
{ref "The-koan-specification--Memory--Pointers-as-integers-obligations"}[pointers as integers obligations]).
$`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}` and $`\mathsf{funcaddr}` are not tied either:
their rules read the layout or the global's start that $`L` gives, so
they have no rule in the set monad, and they meet each obligation with
memory by their own rules
({ref "The-koan-specification--Memory--Field-address-obligations"}[field address obligations],
{ref "The-koan-specification--Memory--Global-address-obligations"}[global address obligations]).
:::

:::readable Koan.Core.Op.exitLiftsSetM (pin := Koan.OpExitLiftsSetM) (fingerprint := "584018919264486467")
*Theorem: the exit of every core op is tied.* The core's terminators exit
by their rules in the set monad, and every other core op, the tail calls
among them, has no exit, so each exit goes where it goes in the set monad
and keeps the memories, whatever the op's own rule does to them.
:::
