# Current decisions: semantics, M1 function addresses

This page continues [semantics.md](semantics.md) with the address of a
function and, from #48's later stages, the call through a pointer. It is
the record: when this page and an ADR disagree, the page wins, and the ADR
is fixed or deleted (ADR-2026-11-09-1610).

## What holds today

#48 is built in stages
([the stage plan on the issue](https://github.com/pmatos/monk/issues/48)).
Stage 1 lets an op pick its callee when it runs
([semantics-interpreter.md](semantics-interpreter.md)). Stage 2 adds the
value of a function's address and the op that gives it, `funcaddr`, to
the spec, `koan-ref`, monk's IR and verifier and the corpus. Stage 3 applies that calling rule to pointers, and stage 4 lowers both operations on x86-64.

## Function linkage

A definition written `func @f` has internal linkage. The canonical spelling
of an exported definition is `func export @f`. The marker precedes the
symbol and applies to the whole function, so it remains distinct from
attributes on individual parameters and results. Calls inside the module
can name a function of either linkage. A native object exposes each exported
definition to its linker by name. Both kinds can be run from the command line.

The human ruled on 2026-11-10 that the world may call an exported function
or an internal one whose address has escaped to it. Giving every function
public linkage would expose private functions by name. The external-call
execution work on #51 implements the callback rule. See
[the callback decision](semantics-m1-trace.md).

## The value of a function's address

A function's address is a pointer to an allocation of the kind `function`
(`Memory.AllocKind.function`): one for each function of a table, in memory
0, with no units, made when a run starts and live for the whole run. A load
or a store through it, or through a pointer that `ptradd` moves from it,
is out of bounds, so UB when it runs. Pointer comparison and `ptr_expose`
work as for data. The human ruled this on 2026-11-19, on #48 (Q1).
Rejected: the kind `global`, under which every later rule about globals
must exclude functions by hand; a pointer with no provenance that carries
the code address, which every program would see without exposure; and a
provenance that names a symbol, which changes what a pointer is in every
memory law (ADR-2026-11-23-0906).

- **One address each.** An allocation of no units takes no address
  ([semantics-m1-addresses.md](semantics-m1-addresses.md)), so two of
  them may share one. A function's allocation is the exception: where the
  model asks which addresses a block takes (`Block.extent`), a block of
  the kind `function` with no units takes one. So exposing `@f` and `@g`
  gives two different integers, as the ruling asks, and the canonical
  layout puts the second two addresses after the first. Every law of
  `lean/Koan/Memory/AddressLaws.lean`, `CanonicalLaws.lean`,
  `ExposeLaws.lean` and `PolicyLaws.lean` is stated over the extent, and
  refinement keeps it (`Block.IsRefinedBy.extent`). This is the agent's
  design. Rejected: one unit in the block, which a load of one byte would
  read.
- **Back from an integer.** The resolvers (`lean/Koan/Memory/Resolver.lean`)
  still read a block's units: a function's allocation holds its address
  as its end, as any allocation of no units does. So `ptr_from_int` of an
  exposed function's address may give the function's pointer, since the
  run's resolver is angelic, as for data. `koan-ref`'s own pick prefers an
  allocation whose units hold the address, then the first whose end it is,
  so it gives another allocation only when one made before the function
  ends at that address. The canonical layout leaves a gap after every
  block, so that happens only when a memory is too narrow for it and the
  lowest fit places the function at another block's end. A call through
  the pointer it then gives is UB, since its provenance is not a
  function's allocation (`Core.indirectTarget`).
- **The run's start.** A run starts memory 0 with its table's globals of
  memory 0, then its definitions in table order and its external
  declarations in declaration order (`RunItems.ofTable`, `funcStart`). So
  every global keeps the id that #49 gave it, and an `addr(@g, K)`
  piece keeps its units. A run of a nested module's function holds that
  module's functions only, as it holds its globals (#49 Q3). Each block
  is constant and aligned to 1 unit. A run's own allocations in memory 0
  take the ids after the functions', so a module of nine functions and no
  global gives its first `alloca` the id 9; the corpus's expected pointers
  changed so when stage 2 landed. This is the agent's design. Rejected:
  functions before globals, which would move every global's id.
- **The guarantees.** Every pmatos/funk#384 guarantee and its `CoreGpu` counterpart
  keeps its statement and gains no hypothesis: each holds for every record
  of the items a run gives (`RunItems`), so for every list of starting
  allocations. What they speak of changes: a module's runs
  (`Module.runItems`) now start with the functions' allocations in memory
  0, so a pointer result or an end that names a run's allocation names it
  by an id that counts them.

## The op

`%p: ptr = funcaddr @f` gives the address of the function `@f`
(`Core.Op.funcAddr`, `lean/Koan/Core/FuncAddr.lean`). It has one attribute,
the symbol, no operands and one pointer result. A result of another memory
decodes, and validation rejects it.

- **Validation.** `@f` names a definition or an external declaration of
  the op's own table, the first with that symbol, as `call` names its
  callee: the op refers to its symbol in the callee role
  (`Op.symbolRefs`), so the generic rule checks it. The result is `ptr`,
  memory 0 (`Op.Valid`). A call through a declaration's address runs the
  external-call rule, as a direct call to it does: the human ruled on
  2026-11-21, on #51 (Q1), that indirect calls reuse that rule
  ([external calls](semantics-m1-extcalls.md)).
- **Rule.** It reads the run's items (`Op.readsItems`), as `globaladdr`
  does: `RunItems.func?` gives each callable symbol's allocation id,
  filled by `callableId?` (`lean/Koan/Execution/FunctionAddresses.lean`).
  Definitions keep the ids they had before declarations had addresses,
  and the declarations follow them, in the table's order. The op places
  that id in the run memory (`RunItems.funcAt`, as `StartAlloc.placedId`
  places globals), and the pointer has the placed allocation as its
  provenance and offset 0. An indirect call maps a placed id back
  through `RunItems.placeFunctions`. A record that gives no allocation
  for `@f`, or an op whose result is not of memory 0, gives the pointer
  with no provenance at offset 0, so the op is never UB and never gives
  poison for every record, and its laws hold with no hypothesis on the
  record. Validation
  and the run read a table's functions alike (`RunItems.ofTable_func`),
  and two symbols get different allocations (`RunItems.ofTable_func_ne`).
- **Effects.** Pure. Poison class: propagates, with no operand.

monk's IR registers the op (`src/monk_ir/dialects/core/func_addr.mojo`)
with the same effects and checks, and its well-formed generator writes it,
of a definition, of the module's external declaration, three times in
four with a `call_indirect` through it, or of a symbol that names none
(`generate/wellformed/func_addr.mojo`, #182).
The native backend uses RIP-relative address materialization for a
definition and loads a declaration's address from its GOT entry
([the ABI](x86-64-backend-abi.md#indirect-calls-to-external-declarations)).
The differential harness checks addresses against the linked bases of the
module's own functions and of its declarations: a canonical PLT entry, or
the stub in a scripted test build
([the harness](testing-and-harness.md#native-runs-report-memory)).

## Calling through a pointer

A site states both halves of the signature, for example
`%r: i32 = call_indirect params(i32) results(i32) %p, %x @0`.
Both parsers require a memory-zero pointer in the first position and the
written signature to agree with the remaining operands and result definitions.
The first operand selects the target. The callee receives the other operands.

`Core.indirectTarget` checks the pointer's provenance, requires offset zero
and looks up the function allocation in the current table, a definition's
or an external declaration's. A picked declaration runs the external-call
rule of [external calls](semantics-m1-extcalls.md), and it accepts the
site's types exactly when it would accept a direct call with them
(`Module.callable`, `Module.declares`). It checks the
selected symbol against the call site's signature. Poison, absent provenance,
a data allocation, a nonzero offset or a mismatched signature causes UB.
A function allocated in a nested module is resolved in that module's table.
The reference interpreter and the formal rule use the same lookup.

The effects summary covers every candidate's caller-visible effects. On
x86-64, the caller places arguments and reserves any result area according
to the site signature, loads the saved function pointer into a register
and issues an indirect call. A caller extends a marked argument
([the ABI](x86-64-backend-abi.md#calls-between-monk-functions)), so the
site first compares the pointer with each definition or declaration of
its types that marks a parameter and calls a match with those extensions;
the other targets take one call that sets `%al` when a variadic
declaration is among them, and each declaration among the targets counts
as a call into C for the stack bound. Stack sizing includes each
compatible function in the module. The corpus checks two different targets
through a single table load, a call with no results, a call returning
three values, and a marked and an unmarked target of one signature.
`tests/mojo/test_x86_64_it_indirect_foreign.mojo` calls libc's `abs` and
`printf` through their addresses, and has a C host pass two marked
declarations' addresses to one site.
