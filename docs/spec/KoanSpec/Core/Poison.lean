import VersoManual
import Koan.Core.Poison
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core poison classes, which
renders `Koan.Core.Poison` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Core poison classes: readable blocks" =>

:::moduleDocs (fingerprint := "15808329435647982160")
:::

:::readable Koan.Core.Op.poisonClass (fingerprint := "15796209963113048092")
*Definition: the poison class of each core op.* Forty-seven core ops
{ref "The-koan-specification--Execution--Poison-classes"}[propagate poison],
and thirteen are exceptions:

$$`\begin{aligned} \mathsf{propagates}:\ & \mathsf{const}_N,\ \mathsf{const}_{e,m},\ \mathsf{poison},\ \mathsf{add}, \\ & \mathsf{sub},\ \mathsf{mul},\ \mathsf{sdiv},\ \mathsf{udiv}, \\ & \mathsf{srem},\ \mathsf{urem},\ \mathsf{and},\ \mathsf{or}, \\ & \mathsf{xor},\ \mathsf{shl},\ \mathsf{lshr},\ \mathsf{ashr}, \\ & \mathsf{icmp},\ \mathsf{fcmp},\ \mathsf{zext},\ \mathsf{sext},\ \mathsf{trunc}, \\ & \mathit{fbin},\ \mathit{funary},\ \mathsf{fma},\ \mathsf{bitcast}^{\to \mathsf{i}},\ \mathsf{bitcast}^{\mathsf{i} \to}, \\ & \mathsf{sitofp},\ \mathsf{uitofp},\ \mathsf{fpext},\ \mathsf{fptrunc},\ \mathsf{ptradd}, \\ & \mathsf{fieldaddr},\ \mathsf{globaladdr},\ \mathsf{funcaddr},\ \mathsf{fptosi},\ \mathsf{fptoui},\ \mathsf{alloca}, \\ & \mathsf{load},\ \mathsf{store},\ \mathsf{load}~\mathsf{ptr},\ \mathsf{store}~\mathsf{ptr}, \\ & \mathsf{load}~\mathsf{float},\ \mathsf{store}~\mathsf{float},\ \mathsf{memcpy}, \\ & \mathsf{memmove},\ \mathsf{memset},\ \mathsf{ptr\_from\_int},\ \mathsf{asm} \end{aligned}`

$$`\begin{aligned} \mathsf{exception}:\ & \mathsf{select},\ \mathsf{freeze},\ \mathsf{br}, \\ & \mathsf{cond\_br},\ \mathsf{ret},\ \mathsf{unreachable},\ \mathsf{call},\ \mathsf{call\_indirect}, \\ & \mathsf{tail\_call},\ \mathsf{tail\_call\_indirect},\ \mathsf{ptr\_expose},\ \mathsf{volatileLoad},\ \mathsf{volatileStore} \end{aligned}`

$`\mathsf{alloca}`, $`\mathsf{globaladdr}` and $`\mathsf{funcaddr}`, like
$`\mathsf{const}` and $`\mathsf{poison}`, have no operands, so they propagate poison whatever
their rules. $`\mathsf{load}`
is UB on a poison pointer, since some defined pointer in its place faults,
so it propagates poison too, and so does $`\mathsf{store}`, which gives no
result and is UB on a poison pointer for the same reason; a poison value
it stores as poison units. The load and store of a pointer,
$`\mathsf{load}~\mathsf{ptr}` and $`\mathsf{store}~\mathsf{ptr}`
(`loadPtr` and `storePtr` in the Lean), propagate poison as
$`\mathsf{load}` and $`\mathsf{store}` do, and so do the load and store
of a float, $`\mathsf{load}~\mathsf{float}` and
$`\mathsf{store}~\mathsf{float}` (`loadFloat` and `storeFloat`). Volatile access has its own poison rules. The traced address check faults on a poison pointer, and a scripted load can supply a poison value.
$`\mathsf{memcpy}` and $`\mathsf{memmove}` (`memCopy`) give no result
and do nothing for a length of 0. With another length, a poison pointer is
UB, since a pointer with no provenance in its place faults, and a poison
length runs as some length, chosen, so it is UB only where some length
is: they propagate poison too. So does $`\mathsf{memset}` (`memSet`), in
its pointer and its length as they do, and it writes a poison value as
poison units, as $`\mathsf{store}` does. $`\mathsf{ptr\_from\_int}`
gives a poison pointer for a poison integer, and still counts the call.
$`\mathsf{ptr\_expose}` is an exception: a poison pointer is immediate UB.
Exposing a defined pointer may give its allocation an address, and
memories that refine each other have the same addresses, so a poison
result with the memories as they were would not be refined by the run on a
pointer in its place; and exposing a pointer with no provenance is never
UB, so the UB is not that of some pointer in its place.
An indirect call with a poison selector has immediate UB. Each remaining operand,
including poison, is passed to the selected callee. The tail calls are
exceptions as the calls are: they pass poison operands to their callee.
$`\mathsf{asm}` propagates poison: on a poison operand each answer the
world may give has only poison results.
The definition lists every op, with no case for the rest, so a new core op
does not build until it declares its class (ADR-2026-11-03-0600).
$`\mathsf{cond\_br}` is `condBr` in the Lean. The Lean checks the
exceptions against one instance of every core op.
:::

:::readable Koan.Core.Ty.IsPoison (fingerprint := "13820838493165657280")
*Definition: which core values are poison.* A value of $`\mathsf{i}N`, of
$`\mathsf{float}\langle e,m \rangle` or of
$`\mathsf{ptr}\langle N \rangle` is poison when it is $`\mathsf{poison}`.
These are the poison values of the core dialect's types, which the
obligations speak of.
:::

:::readable Koan.Core.Ty.poison_isRefinedBy (pin := Koan.Core.Ty.IsRefinedBy) (fingerprint := "2572891350940243105")
*Theorem: a poison core value is refined by every value of its type.* For
every core type $`t` and all $`p, v \in \llbracket t \rrbracket`: if $`p` is
poison, then $`p \sqsubseteq_t v`.

This is the first clause of a
{ref "The-koan-specification--Execution--Poison-classes"}[lawful dialect],
for the core dialect: it ties the dialect's refinement of values to its
poison.
:::

:::readable Koan.Core.const_propagatesPoison Koan.Core.const_monotone Koan.Core.fconst_propagatesPoison Koan.Core.fconst_monotone Koan.Core.poison_propagatesPoison Koan.Core.poison_monotone (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (pin := Koan.OpMonotone) (fingerprint := "16447307289313182133")
*Theorem: $`\mathsf{const}` and $`\mathsf{poison}` propagate poison and are
monotone, whatever the semantics of the core ops.* For every width $`w`
and value $`c`, every format $`\mathsf{float}\langle e,m \rangle` and
bits $`v`, the ops $`\mathsf{const}_w~c`, $`\mathsf{const}_{e,m}~v` and
$`\mathsf{poison}_w` propagate poison, and are {ref "The-koan-specification--Execution--Poison-classes"}[monotone], under any meaning that the
core ops are given.

The meaning of the core ops is given separately, by their execution rules
in the sections after the interpreter. The theorems here take it as a
parameter, so they hold for koan's meaning, and also for the candidate
meanings that the
{ref "The-koan-specification--Execution--Semantics-the-obligations-reject"}[next section]
rejects.

None of the three has operands. So no operand vector holds a poison, and both
clauses of propagation hold with nothing to check. And the only operand
vector is the empty one, which only refines itself, so monotonicity asks
only that each op refine itself, which it does. The theorems hold for every
semantics because they never look at what the ops compute. Their totality
and their results on defined operands do depend on it, and are proved with
their rules, in the sections after the interpreter.
:::

:::readable Koan.Core.alloca_propagatesPoison (pin := Koan.PropagatesPoison) (pin := Koan.PoisonOut) (pin := Koan.UBByOwnRules) (fingerprint := "2689639022374881826")
*Theorem: $`\mathsf{alloca}` propagates poison, whatever the semantics of
the core ops.* For every kind, type, count, alignment and memory,
$`\mathsf{alloca}` propagates poison under any meaning that the core ops
are given in the set monad. Like $`\mathsf{const}`, it has no operands, so
no operand vector holds a poison, and both clauses hold with nothing to
check. Its rule needs memory, so its other obligations are those with
memory, proved by
{ref "The-koan-specification--Memory--Stack-allocation-obligations"}[its own rule].
:::
