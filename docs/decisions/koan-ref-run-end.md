# Current decisions: koan-ref, the end of a run and scripted worlds

This page continues [koan-ref-command-line.md](koan-ref-command-line.md). It
says what `koan-ref run --world` takes and prints: a scripted world, and the
trace and the end of each path as an observer sees them
([semantics-m1-trace.md](semantics-m1-trace.md),
ADR-2026-11-09-1540). It is the record: when this page and an ADR disagree,
the page wins, and the ADR is fixed or deleted (ADR-2026-11-09-1610). #46,
the harness judging memory and external calls by refinement, reads the
format below; ADR-2026-11-22-1336 records how native runs report theirs
([testing-and-harness.md](testing-and-harness.md#native-runs-report-memory)).

## The option

`koan-ref run --world WORLD ...` runs the function at the scripted world that
the file WORLD holds. A WORLD of `-` is standard input, and `-` may be given
once, for the module or the world. Without `--world`, `koan-ref run` prints
what it printed before, byte for byte: M0's outputs, and every output of the
corpus, the harness and `check-koan-ref-run.sh`, are unchanged.

With `--world`, every mode walks the same bounded scripted tree. Which tree
depends on the entry (`KoanRef.runWorldInput`). `KoanRef.ReachWalk` decides
whether it reaches inline assembly with copies of the spec's walks that
take no stack per op, proved equal to them.

An entry that reaches no inline assembly (`SymbolTable.reachesOp`) walks the
tree of the callback world (`Gpu.Callback.worldTree`), also when the script
holds no `callback` line. Each branch consumes a response when it reaches an
external declaration. Internal calls, ordinary operations and choices
continue with the current memories and remaining responses.
`KoanRef.CallbackCalls.entry_eq` proves that the call-frame machine computes
precisely this tree. `KoanRef.CallbackCalls.entry_admitted` proves that every
reported return, undefined behaviour, stuck instruction or fuel limit has the
same result and visible acts in the spec’s traced run at that fuel.
`KoanRef.Machine.Callback.entry_tracksUB` proves that every program fault goes
through this tracked path.

An entry that reaches inline assembly walks `Gpu.worldAsmTree`, and its
script is read by `KoanRef.readWorld`, which has no `callback` lines. Each
branch consumes an answer when it reaches an external declaration or an
observable `asm` block, and looks up a keyed row at an `asm` block without
`observable`. `KoanRef.worldAsmTree_eq` proves that the call-frame machine
computes precisely this tree. `Gpu.worldAsmTree_admitted` proves that every
reported return, undefined behaviour, stuck instruction or fuel limit has the
same result and visible acts in the spec’s run with assembly (`Gpu.asmRunAt`)
at that fuel and at the world's keyed rows, with its external calls answered
as the traced run answers them, and that every supplied answer matches its
act. `KoanRef.worldAsmTree_tracksUB` proves that every program fault goes
through this tracked path. A callback in such a run, and `asm` inside a
callback, wait on #197.

The human ruled on 2026-11-20 (pmatos/funk#466, Q1) that `koan-ref run` prints the end
of a run only with `--world`, and the harness passes `--world` with the
empty script on every run
([testing-and-harness.md](testing-and-harness.md#the-end-of-a-return)).
Rejected: printing the end of a run with no option, or only when it is not
empty. Either changes outputs that tests compare today, such as a kernel
that returns a pointer into work-group memory.

## Results

Each object that reports how a path ends gets, after its `values` or its
`reason`, a field `trace`. A return also gets `escaped`, the optional `globals`, and
`memory` before `choices`.

```json
{"kind":"return","values":["ptr(1, 0)"],"trace":[],"escaped":[],
 "memory":[{"memory":0,"alloc":1,"kind":"global","align":8,"size":8,"live":true,
            "units":["frag(0, ptr(0, 0), 0)", "..."]},
           {"memory":0,"alloc":0,"kind":"global","align":1,"size":1,"live":true,
            "units":["0xff"]}],"choices":0}
```

- `trace` lists the acts in program order. A declaration call records its
  symbol, typed arguments in world handles and the units of the escaped
  allocations as seen before the answer. The answer records its typed values
  and ordered actions. For example, a call to `@count` with no operands or
  escaped memory can produce this act:

  ```json
  {"event":{"kind":"call","callee":"count","args":[],"seen":[]},
   "answer":{"values":[{"type":"i32","value":"7"}],"actions":[]}}
  ```

  A trace unit is `0x` followed by its bits in hexadecimal, `poison` or
  `frag(M,H,O,I)` for a pointer fragment. A store action has fields `kind`,
  `handle`, `offset` and `units`. An allocation has `kind`, `memory`, `size`
  and actual `align` in units. A free has `kind` and `handle`.
- `escaped` lists the allocations in the order they escaped, each as
  `{"memory":N,"alloc":A}`. The entry’s index is the world handle. It can
  denote an allocation created by the current answer or an earlier call.
- `globals` lists the exported globals of the function's own symbol table.
  Each entry gives the canonical printed symbol and its allocation, for example
  `{"name":"@counter","memory":0,"alloc":2}`. This field is omitted when
  the table has no exports. The observer identifies each global by symbol.
  An export consumes no escape handle.
- `memory` lists each allocation that an observer reaches (`End.Reachable`):
  every exported or escaped allocation, each allocation that a returned pointer points
  into, and each that a unit of a live allocation reached points into. A
  pointer into a freed allocation is dangling and reaches nothing. Each entry
  gives the memory, the allocation id, the kind (`stack`, `global`, `heap`
  or `function`; `gpu.work_group_alloca` allocates a `global`), the alignment in
  units, the size in units and whether it is live. A live allocation also
  gives its `units`; a freed one does not, since only live allocations are
  compared. An id that the memory never made has `"kind":null` and nothing
  more. `KoanRef.reach_iff` proves that the list is exactly the reachable
  allocations, when the walk ends within its bound of steps, which is argued,
  not proved; past it, `memory` is `null`.
- A unit is `0x` and its bits in hexadecimal, `⌈u/4⌉` digits for a unit of
  `u` bits, or `poison`, or `frag(N, ptr(A, O), I)`, the fragment `I` of a
  pointer of the memory `N`. A pointer is spelled as in `values`
  (`KoanRef.ptrText`). No address is printed (`AddrRule.ignore`).

The order of `memory` is the order in which a depth-first walk first
reaches each allocation. Its roots are the escaped ones in handle order, the
returned pointers in value order, then the exports in declaration order. It
follows each live block’s pointers in unit order (`KoanRef.Reach`). It
takes no stack per allocation; `check-koan-ref-world.sh` runs a chain of
10,000 on a 256 KiB stack.

### How a judge compares two ends

The ids are the run's own labels, as in `values`, and are never compared.
A judge compares two ends as `End.SeenUnder` does: it builds a one-to-one
renaming from the source's side, starting from the escaped lists, which
must have the same length and are matched place by place, and from the
returned values. Both ends have the same set of exported symbols. Each symbol
binds its source allocation to its target allocation under that same renaming.
A returned or stored pointer of the source with
provenance whose allocation is not in its `memory` is dangling, and any
value of the target refines it. A pointer of the source is matched with the
target's pointer at the same place; each pair of matched allocations must
agree on kind, alignment, size and liveness, and, while live, each unit of
the source must be refined by the target's, a `poison` by anything. The
target may reach more allocations than the source, where the source has
poison; the judge ignores them.

Rejected: renumbering allocations by the order of the walk, so that equal
ends print the same text. A target that holds a pointer where the source
has poison reaches more allocations, and its numbering would then differ
from the source's after it.

## The scripted world

WORLD is UTF-8 text with one response or action per line.

- `answer V...` supplies the final values of the current event, each
  spelled as `koan-ref run` spells a value, with pointers as described below.
- `callback @name V...` asks the current external invocation to run that
  function. Nested declarations consume subsequent responses from the same
  file. After the callback returns, the world can request another callback
  or supply the enclosing call’s final answer.
- `store H O U...` writes the units `U...`, spelled as above but with
  `frag(M,H,O,I)` naming the escaped allocation by its handle `H`, or `none`,
  into the escaped allocation of handle `H`, from the offset `O`;
- `alloc M N K` creates a heap allocation of `N` units aligned to `2^K` in
  the memory `M`, which escapes at once;
- `free H` frees the escaped heap allocation of handle `H`;
- `ub "REASON"` answers the next observable `asm` block with a fault;
- `key asm(...) ...` answers an `asm` block without `observable`, wherever
  the line is ([Assembly responses](#assembly-responses)).

`callback` lines are read only for an entry that reaches no inline
assembly, and `ub` and `key` lines only for one that does
(`KoanRef.runWorldInput`); #197 joins the two. An entry that reaches both
inline assembly and a volatile access is refused, whatever its script. A script that neither
reader accepts is refused before the module is read.

Each action belongs to the preceding answer or callback request (`WorldAct`,
`lean/Koan/Execution/TraceWorld.lean`). A blank line, or one whose first
word starts with `#`, says nothing. An action before any response, or a line
that is none of these, is an error: `koan-ref: WORLD: line N: ...` on
standard error and exit status 2.

A script fits a path when the path takes exactly its responses, in order:
an answer or a callback request each time a declaration waits on the world.
With answers only, this is following the script (`TOutcome.Follows`,
`TOutcome.follows_iff`, `lean/Koan/Execution/TraceScript.lean`). A script that does not fit is an
argument error, as a choice sequence that does not fit is: `koan-ref: @f:
the world's script does not fit the run: ...` on standard error, nothing on
standard output, and exit status 2. Every path explored by a mode must consume exactly its responses. A path that
runs out of fuel or reaches UB with responses left is reported as this misfit.

The call reads the answer at its exact result types. An integer or float uses
its ordinary CLI spelling. At pointer type, `poison`, `ptr(none, O)` and
`ptr(H, O)` are available. The offset is signed. The call first lets its
arguments escape, then performs the answer’s actions in order. Finally it
resolves each handle in the pointer’s named memory. A script can therefore
allocate a block and return a pointer into it in the same answer. A missing
handle, a handle in another memory, an invalid action, or a reply of the wrong
shape is an argument error. A later program access to a freed block reports
undefined behaviour with the acts already performed. The CLI gate
`scripts/check-koan-ref-world.sh` exercises both results.

Rejected: a JSON script. Lean's JSON reader takes stack per level of
nesting, and `koan-ref` must take none per element of its input.

### Assembly responses

#52 makes `asm` an event of the trace that the world answers
(ADR-2026-11-09-1552, [semantics-m1-trace.md](semantics-m1-trace.md)).
An observable block consumes the next ordered line when it runs. An
`answer` line and its action lines answer it as they answer a call: the
values at the block's result types, then the actions its effects allow. The
line `ub "target exception"` answers a block that declares `may_ub` with a
program fault. The fault consumes the line and keeps the block's event in
the trace. A `ub` line answers no external call. A response that the block's
types, effects or memory do not admit makes the script ill-fitting
(`Core.consumeAsm`).

The event's `kind` is `asm`. The `target`, `template` and `constraints`
fields are strings. `clobbers` lists the clobber names. `effects` is the
printed Koan attribute. `results` lists the declared result types, and
`args` holds typed world values. Each entry of `reads` pairs its `handle`
with its visible `units`, spelled as a call's. A returning answer has
`values` and `actions`, as a call's does. A fault has the single field `ub`
with its reason.

A block without `observable` looks up its response by key, and the lookup
adds nothing to the trace and keeps the ordered cursor in place. Each keyed
row is one line, in Koan attribute syntax
(`KoanRef.AsmKeyInput`). This row supplies 7 to an effects-free byte result:

```text
key asm("host", "pure", "", clobbers(), effects()) results(i8) args() reads() returned(values(7), actions())
```

The `asm` fields are the block's attributes. `results` lists types, and
`args` lists operands as `val(type, value)`. A key names allocations by
their program IDs in `ptr(id, offset)`, including a dangling pointer. The
`reads` field holds one `read(memory, id, units...)` per live allocation
the block may read. A unit is `bits(n)`, `poison` or `frag(memory,
id-or-none, offset, index)`. The order of the reads does not matter, and a
repeated allocation or a repeated key is an error.

A keyed response is `returned(values(...), actions(...))`, or `ub("reason")`
for a block that declares `may_ub`. In a pointer result or a stored
fragment, a provenance is `existing(memory, id)` for an allocation
accessible on entry, or `fresh(index)` for the allocation made earlier by
this response's actions at that zero-based index. The actions are
`alloc(memory, count, alignment-log)`, `store(reference, offset, units...)`
and `free(reference)`. One row answers every run of a block with that key,
in every frame of the run (`Core.AsmOracle.ofTable`).

Rejected: answering a block without `observable` from the ordered lines.
Its answer must not depend on where in the trace it runs.

An entry that reaches inline assembly runs on the assembly machine, whose
script has no `callback` lines, and an entry that reaches none runs on the
callback machine (`KoanRef.runWorldInput`). A script with a callback to a
function that reaches inline assembly is refused before the run, so no
callback reaches an `asm` block. The assembly machine selects no volatile
access, so an entry that reaches both inline assembly and a volatile access
is refused before the run. Running `asm` inside a callback or beside a
volatile access, with one keyed table and one ordered cursor for the whole
run, waits on #197.

Rejected: running such a volatile access by its world-free stand-in on the
assembly machine. That reports a UB that the traced semantics does not give.

Rejected: routing by the script's lines. An answer-only script for an
observable block reads the same as one for an external call.

## Callback observations

The human ruled on 2026-11-10 in #61 that a callback runs inside its external call’s
event (ADR-2026-11-09-1540). The callback-aware scripted evaluator in
`Gpu.Callback.worldTree` and its checked stack implementation in
`KoanRef.CallbackCalls` implement this part of #51. An external call can
hold several callbacks. Each has a callee, typed arguments, ordered world
actions and the nested events produced by the actual function body. On a
successful return, `returned` carries its typed values and the exposed
memory units. The final `answer` belongs to the enclosing external call.
An exhaustion or UB inside a callback preserves its nested prefix and
leaves the callback open. A void return or answer carries an explicit empty
value list. A callback return as a fourth public event would lose its
association with the suspended invocation.

A volatile access inside a callback reads the next word as its answer, as
it does outside one, and its event joins that callback's `trace`. A
`callback @name` word does not answer a volatile access: the traced rule of
#50 gives the access a reply and world actions, never a callback.
Rejected: letting the world run a callback while it answers a volatile access.
No traced rule admits that path, so the scripted run would leave the
semantics.

The callback reader accepts `callback @name ARG...` in place of `answer`.
The name has Koan symbol syntax, including quoted names. Actions following
that response run before its typed arguments are resolved. They may allocate
and initialize memory whose handle is then passed to the callback. A
callback pointer identifies a granted allocation in its named memory.
Function eligibility uses the module’s exported names and its already
escaped function allocations. Requesting an eligible callback from a
`nocallback` declaration records the attempted callback and faults before
the body runs. All four `koan-ref run --world` modes read these permissions from the
current module. An exported function can be named directly. A private
function must already have an escaped function address. A pointer
argument with a grant must name its escaped handle, including one created
by the actions on this request. #51 still tracks the theorem that replacing
a callee's body preserves the runs that call back into it, at every budget.

For example, the following script passes the callback a newly allocated
byte containing `0x7f`. The new allocation takes the next free handle, 0
here, because the declaration takes no pointer and nothing escaped before.
The script then answers a declaration inside the callback's body with 9 and
finishes the enclosing call with 37.

```text
callback @"read again" ptr(0, 0)
alloc 0 1 0
store 0 0 0x7f
answer 9
answer 37
```

`KoanRef.CallbackCalls.entry_admitted` connects the executable callback
tree to the relational function observation at the same fuel. A returned
end retains its values and reachable memory. Undefined behavior and
exhaustion retain the nested trace actually reached. Each recorded phase
consumes the corresponding word of the supplied script.
