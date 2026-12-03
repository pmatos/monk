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

With `--world`, it runs the spec's modes that see the end of each return
(`Gpu.scriptedEnd`, `Gpu.exhaustiveEnd`, `Gpu.exhaustiveNaNEnd`,
`Gpu.sampledEnd`, `lean/Koan/Gpu/EndModes.lean`) by the machine
(`KoanRef.Run`, [Running](koan-ref-fast-paths.md#running)). Every mode takes
it. `Gpu.observedRuns_of_memEnd` proves that each return and each UB other
than the external-call stand-in also occurs in the spec's traced runs
(`Func.observedRuns`), with an empty trace. The memory path producing it
makes the same choices in the traced interpreter, including inside calls
to functions of the module.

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

- `trace` is the acts of the path, in order. The core and `gpu` show no
  event, so it is `[]` today. #51's external calls add the first event and
  its spelling: the callee, its arguments and the reachable bytes, and the
  world's answer.
- `escaped` lists the allocations that escaped, in the order they escaped,
  each as `{"memory":N,"alloc":A}`. Its place is the handle that the world
  names it by. Nothing escapes today.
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

WORLD is UTF-8 text, one line at a time:

- `answer V...` starts the answer to the next event: its results, each
  spelled as `koan-ref run` spells a value;
- `store H O U...` writes the units `U...`, spelled as above but with
  `frag(M,H,O,I)` naming the escaped allocation by its handle `H`, or `none`,
  into the escaped allocation of handle `H`, from the offset `O`;
- `alloc M N K` creates a heap allocation of `N` units aligned to `2^K` in
  the memory `M`, which escapes at once;
- `free H` frees the escaped heap allocation of handle `H`.

Each action belongs to the answer before it (`WorldAct`,
`lean/Koan/Execution/TraceWorld.lean`). A blank line, or one whose first
word starts with `#`, says nothing. An action before any answer, or a line
that is none of these, is an error: `koan-ref: WORLD: line N: ...` on
standard error and exit status 2.

A script fits a path when it answers exactly the events that the path
shows, in order (`TOutcome.Follows`, `TOutcome.follows_iff`,
`lean/Koan/Execution/TraceScript.lean`). A script that does not fit is an
argument error, as a choice sequence that does not fit is: `koan-ref: @f:
the world's script does not fit the run: ...` on standard error, nothing on
standard output, and exit status 2. The executable modes currently run the memory semantics, so they accept
an empty script. Stage 4 of #51 applies the script at each external call.

The core's traced external-call rule reads answers at their result types
and applies the world's actions. Stage 4 gives `koan-ref` access to the
resulting trace and escaped allocations. The spec's tests of answers in
order and of writes into escaped memory are in `lean/KoanTest/WorldScript.lean`.

Rejected: a JSON script. Lean's JSON reader takes stack per level of
nesting, and `koan-ref` must take none per element of its input.
