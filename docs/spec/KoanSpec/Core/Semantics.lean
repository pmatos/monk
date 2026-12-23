import VersoManual
import Koan.Core.Semantics
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core op semantics, which renders
`Koan.Core.Semantics` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Core op semantics: readable blocks" =>

:::moduleDocs (fingerprint := "5387148115128901970")
:::

:::readable Koan.Core.Op.denote? (fingerprint := "9841483451026496590")
*Definition: the rule of each core op that is not a terminator.* For
every way of computing with the
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[choice and UB effects],
each core op that is not a terminator, other than $`\mathsf{call}`,
$`\mathsf{alloca}`, the loads and stores of an integer, a pointer or
a float, $`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, $`\mathsf{memcpy}`,
$`\mathsf{memmove}`, $`\mathsf{memset}`, $`\mathsf{ptr\_expose}` and
$`\mathsf{ptr\_from\_int}`, has the rule of its family, which takes its operand values and gives its
one result:

* $`\mathsf{const}_N~c`, the float constant $`\mathsf{const}_{e,m}~v` and
  $`\mathsf{poison}_N`: the
  {ref "The-koan-specification--Execution--Arithmetic-rules"}[arithmetic rules];
* $`\mathsf{add}_N~\phi`, $`\mathsf{sub}_N~\phi` and
  $`\mathsf{mul}_N~\phi`: the rules with flags of the
  {ref "The-koan-specification--Execution--Wrap-flag-rules"}[wrap flag rules];
* $`\mathsf{sdiv}_N`, $`\mathsf{udiv}_N`, with or without
  $`\mathsf{exact}`, $`\mathsf{srem}_N` and $`\mathsf{urem}_N`: the
  {ref "The-koan-specification--Execution--Division-rules"}[division rules],
  each turned into a rule that may end with UB;
* $`\mathsf{freeze}_N`: the
  {ref "The-koan-specification--Execution--The-freeze-rule"}[freeze rule],
  which chooses bits for a poison operand;
* $`\mathsf{and}_N`, $`\mathsf{or}_N`, $`\mathsf{xor}_N`,
  $`\mathsf{shl}_N`, $`\mathsf{lshr}_N` and $`\mathsf{ashr}_N`: the
  {ref "The-koan-specification--Execution--Bitwise-and-shift-rules"}[bitwise and shift rules];
* $`\mathsf{icmp}_N~p` and $`\mathsf{select}_N`: the
  {ref "The-koan-specification--Execution--Comparison-and-selection-rules"}[comparison and selection rules];
* $`\mathsf{fcmp}_{e,m}~\phi~p`: the
  {ref "The-koan-specification--Execution--Float-comparison-rules"}[float comparison rules];
* $`\mathit{fbin}_{e,m}~\phi`, $`\mathit{funary}_{e,m}~\phi` and
  $`\mathsf{fma}_{e,m}~\phi~r`: the
  {ref "The-koan-specification--Execution--Float-arithmetic-rules"}[float arithmetic rules],
  which choose the bits of a NaN result, and the sign of a zero under
  $`\mathsf{nsz}`;
* $`\mathsf{zext}_{M \to N}`, $`\mathsf{sext}_{M \to N}` and
  $`\mathsf{trunc}_{M \to N}`: the
  {ref "The-koan-specification--Execution--Width-change-rules"}[width change rules];
* $`\mathsf{bitcast}_{e,m}^{\to \mathsf{i}}` and
  $`\mathsf{bitcast}_{e,m}^{\mathsf{i} \to}`: the
  {ref "The-koan-specification--Execution--Bit-cast-rules"}[bit cast rule];
* $`\mathsf{sitofp}_{N,e,m}~r` and $`\mathsf{uitofp}_{N,e,m}~r`: the
  {ref "The-koan-specification--Execution--Conversion-rules"}[conversion rules];
* $`\mathsf{fpext}_{e,m,e',m'}` and $`\mathsf{fptrunc}_{e,m,e',m'}~r`: the
  {ref "The-koan-specification--Execution--Format-conversion-rules"}[format conversion rules],
  which choose the bits of a NaN result;
* $`\mathsf{ptradd}_{N,W}`: the
  {ref "The-koan-specification--Execution--Pointer-offset-rules"}[pointer offset rule];
* $`\mathsf{fptosi}_{e,m,N}` and $`\mathsf{fptoui}_{e,m,N}`: the
  {ref "The-koan-specification--Execution--Integer-conversion-rules"}[integer conversion rules].

The rule of an op that rounds reads its mode $`r` as $`\mathsf{rne}`,
the one mode that validation accepts.

$`\mathsf{call}`, $`\mathsf{alloca}`, the loads and stores of an integer,
a pointer or a float (`loadPtr`, `storePtr`, `loadFloat` and `storeFloat`
in the Lean), $`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`,
$`\mathsf{memcpy}` and
$`\mathsf{memmove}` (`memCopy`), $`\mathsf{memset}` (`memSet`),
$`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}` (`ptrExpose` and
`ptrFromInt`) and the terminators have none here: a call's meaning is the
run of its callee, $`\mathsf{alloca}` allocates, $`\mathsf{load}` reads,
$`\mathsf{store}` and $`\mathsf{memset}` write, $`\mathsf{memcpy}` and
$`\mathsf{memmove}` read and write, $`\mathsf{ptr\_expose}` and
$`\mathsf{ptr\_from\_int}` read the addresses of a memory and change
them or its count, $`\mathsf{fieldaddr}` reads the
layouts that the run gives, $`\mathsf{globaladdr}` where the run
starts its global, and $`\mathsf{funcaddr}` where it starts its function,
so each of
their rules needs the run and is one of the
{ref "The-koan-specification--Memory--The-core___s-rules-with-memory"}[core's rules with memory],
and a terminator's rule says where control goes.
The rules are written once, for every way of computing with these
effects, so the spec's set of the ways a run may end and the tree of
choices that `koan-ref run` walks share them.
:::

:::readable Koan.Core.Op.exit? (fingerprint := "12331848078823450391")
*Definition: the rule of each core terminator.* For every way of
computing with the
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[UB effect],
the terminators $`\mathsf{br}` and $`\mathsf{cond\_br}` have the
{ref "The-koan-specification--Execution--Branch-rules"}[branch rules], and
$`\mathsf{ret}` and $`\mathsf{unreachable}` theirs of the
{ref "The-koan-specification--Execution--Control-flow-rules"}[control-flow rules].
Each takes the terminator's operand values and says where control goes.
Every op that is not a terminator has none here, and neither do the two
tail calls: the interpreter runs their callee in their caller's place.
:::

:::readable Koan.Core.denoteWith Koan.Core.denoteIn (fingerprint := "8669992514906137318")
*Definition: the core dialect's semantics in a monad.* Given two tables
of rules in a monad $`m`, one for the ops that are not terminators and one
for the terminators, and a computation $`z(p)` for each op $`p`, the core's
semantics in $`m` gives each op its rule from the tables, and $`z(p)` to an
op that a table gives none. The indirect call resolves its selector against the supplied table. In a monad with choice and UB, the core's
semantics with $`z` takes the two blocks of rules above as its tables. The
set monad's semantics below is the one with no outcome as $`z`, and the
tree of choices and the state layer use the same tables, or tables with
memory, with their own $`z`.
:::

:::readable Koan.Core.Op.isVolatile Koan.Core.Op.hasRules Koan.Core.Op.touchesMemory Koan.Core.Op.readsItems (pin := Koan.instDialectDenoteCoreDialectSetM) (pin := Koan.instDialectCallCoreDialect) (pin := Koan.Core.Op.callTarget?) (pin := Koan.Core.Op.denote?) (pin := Koan.Core.Op.exit?) (fingerprint := "11103845680627524799")
*Definition: the core ops that touch memory.* $`\mathsf{alloca}`, which
allocates, $`\mathsf{load}`, which reads, and $`\mathsf{store}`, which
writes, an integer, a pointer or a float (`loadPtr`, `storePtr`,
`loadFloat` and `storeFloat` in the Lean), $`\mathsf{memcpy}` and
$`\mathsf{memmove}` (`memCopy`), which read and write,
$`\mathsf{memset}` (`memSet`), which writes, and $`\mathsf{ptr\_expose}`
and $`\mathsf{ptr\_from\_int}` (`ptrExpose` and `ptrFromInt`), which read
addresses and give them or count a call, touch memory, and no other core
world-free operation does. A volatile access stops immediately at its world-free stand-in. Its actual load or store requires a traced world. Each ordinary rule listed here needs the memory effect, so each has one only in a
monad with memory.

*Definition: the core ops that read the run's items.*
$`\mathsf{fieldaddr}` reads the layout it names, $`\mathsf{globaladdr}`
where the global it names starts, and $`\mathsf{funcaddr}` where the
function it names starts. An indirect call, in place or as a tail call, uses its pointer operand to look up
the target function and its signature in the same
{ref "The-koan-specification--Memory--The-items-a-run-gives-each-op"}[items].
These five ops can read items without touching memory. The set monad has
no run that supplies these items. $`\mathsf{ptr\_expose}` and
$`\mathsf{ptr\_from\_int}` consult the address policy or resolver as part
of their memory operations.

*Definition: an op has rules.* A core op has rules when one of the two
blocks above gives it a rule, as an op that is not a terminator or as a
terminator, when it calls a function, whose run is its meaning, or when it
touches memory or reads the run's items, whose rule is its rule with
memory. Every core op
has rules: tests check one instance of each op, $`\mathsf{add}` with each
set of flags, $`\mathsf{icmp}` and $`\mathsf{fcmp}` with each of their
predicates, at a valid format and at one that validation rejects, each
float op of arithmetic, both bit casts, both conversions from integers,
both conversions between formats and both conversions to integers, among
them;
$`\mathsf{call}` and the tail calls count through their callee, and $`\mathsf{alloca}`, the
loads and stores, $`\mathsf{fieldaddr}`, $`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the
copies and moves, the fills, $`\mathsf{ptr\_expose}` and
$`\mathsf{ptr\_from\_int}` through their rules with memory.

*Definition: the core dialect's semantics.* In the
{ref "The-koan-specification--Execution--Outcomes-and-behaviours"}[set monad], the
{ref "The-koan-specification--Execution--Effects-and-op-semantics"}[meaning]
of a core op $`o` on the operand values $`v^*` is its rule:

$$`\mathrm{denote}_o(v^*) = \begin{cases} r(v^*) & \text{if } o \text{ has a rule } r \\ \emptyset & \text{otherwise} \end{cases}`

and $`\mathrm{exit}_o(v^*)` likewise, from the rules of the terminators.
$`\emptyset` is the computation with no outcome: it has no way to end.

*Definition: the core ops that call a function.* $`\mathrm{callee}(o)` is
the function that the
{ref "The-koan-specification--Execution--Call-rules"}[call rules] give:
$`\mathsf{fixed}~f` for $`\mathsf{call}~f : t^* \to r^*` and for
$`\mathsf{tail\_call}~f : t^*`, a picked callee for `call_indirect` and
`tail_call_indirect`, and none for other operations. The two tail calls are
terminators: the interpreter runs their callee in their caller's place, never
an exit of their own, so they have no rule here either. A signature place
marked `sext` asks for the extension by sign and one marked `zext` for the
extension with zeros ($`\mathrm{extMarker?}`), which a picked tail call's
callee must agree with.

An op with no rule has no outcome. That is not a stand-in meaning: the
{ref "The-koan-specification--Execution--Poison-classes"}[totality obligation]
rejects it, so the poison obligations of a dialect cannot be proved while
one of its valid op instances that runs by its own rule lacks its rules,
unless one of its operand types has no value
(`docs/decisions/koan-ref.md#an-op-without-rules`).
$`\mathsf{call}` has no rule here, and its meaning has no outcome, but no
run reaches it: the interpreter runs the callee of an op that has one
instead. So a call has no op-level obligation (ADR-2026-10-29-2006).
$`\mathsf{alloca}`, the loads and stores, $`\mathsf{fieldaddr}`,
$`\mathsf{globaladdr}`, $`\mathsf{funcaddr}`, the copies and moves, the fills,
$`\mathsf{ptr\_expose}` and $`\mathsf{ptr\_from\_int}` have no rule here
either: their meaning in the set monad has no outcome, and their rules and their
obligations are those with memory.
:::

:::readable Koan.Core.Op.picked_iff Koan.Core.Op.isVolatile_of_picked Koan.Core.Op.pickIn (fingerprint := "7196305716876989483")
Only `call_indirect` and `tail_call_indirect` take their callee from an operand,
so no volatile access picks one. It consults the module allocation table and
checks the signature before dispatching. Direct calls retain their fixed callee.
:::
