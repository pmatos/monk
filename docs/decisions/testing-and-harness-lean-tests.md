# Current decisions: how the Lean tests run

This page continues [testing-and-harness.md](testing-and-harness.md#lean-tests-and-the-checks-of-koan-ref).
It says how the Lean tests in `lean/KoanTest/` run their code. It is the
record: when this page and an ADR disagree, the page wins, and the ADR is
fixed or deleted (ADR-2026-11-09-1610).

## Compiled code for the tests

The library `KoanTest` sets `precompileImports := true` in
`lean/lakefile.lean`. Lake builds the shared libraries of `Koan` and `KoanRef`
and loads them when it elaborates a module of `KoanTest`. So a `#guard` that
calls a function of `Koan` or `KoanRef` runs that function's compiled code,
the code that the `koan-ref` binary runs, not Lean's interpreter. A function
that `KoanTest` defines, such as a helper of `KoanTest.Modes` or
`KoanTest.OverCore`, still runs in the interpreter: Lake loads a library of
another library's modules, never one of the importing library's own. The human
approved this performance ticket on 2026-11-09 (pmatos/funk#256, now #57).

A `#guard` was never a proof. It trusted Lean's compiler before, and it now
trusts its C backend too, as `koan-ref` does. The kernel checks theorems
without running compiled code, and `native_decide` in `KoanTest` keeps its
axiom. The checks of depth and stack that run the `koan-ref` binary
(pmatos/funk#36, pmatos/funk#47), in `scripts/check-koan-ref.sh` and
`scripts/check-koan-ref-deep.sh`, ran compiled code already, so they test what
they tested before.

Measured on 2026-12-23 on a 4-core machine, from clean build directories:

| | `lean/` | `docs/spec/` |
| --- | --- | --- |
| Before | 9 min 57 s, 11 min 3 s | 10 min 40 s |
| `precompileImports` on `KoanTest` | 5 min 6 s | 11 min 40 s |
| `precompileModules` on `Koan` and `KoanRef` | 6 min 3 s | 13 min 42 s |

`KoanTest.Validate` went from 329 s to 90 s, `KoanTest.ReadDeep` from 123 s
to 7 s and `KoanTest.Dominance` from 75 s to 7 s. `lean/.lake/build` grew
from 704 MB to 714 MB.

Rejected: interpreting the tests, as before. It took twice as long, and what
ships, `koan-ref`, is compiled code. Rejected too: `precompileModules` on `Koan`
and `KoanRef`, which pmatos/funk#256 proposed. Every module that imports them
then loads their libraries, the spec document's included, and Lake compiles
each of their modules a second time, as position-independent code, for a
library of its own. The spec document's build took 3 minutes longer, and on
CI the job that builds it took about 12 minutes longer (`koan-spec`, 1,819 s
on `main` and 2,531 s on #369's first run).

## The tests' stack is pinned

`KoanTest` also sets `moreLeanArgs := #["--tstack=16384"]`, so each of its modules
elaborates on a thread stack of 16 MiB. The deep checks of `KoanTest.ReadDeep`,
`KoanTest.Print`, `KoanTest.Decode`, `KoanTest.Validate`,
`KoanTest.ValidateNested` and `KoanTest.LocTable` say that they pass only
because `koan-ref`'s loops, which take no stack per level, run in place of the
spec's functions, which do. That holds only if the spec's functions overflow
the tests' stack at those depths.

Compiled code takes much less stack per level than the interpreter. On Lean's
default stack, the compiled spec readers read attributes 4,000,000 levels
deep, and the spec's readers, its decoder on 3,000,000 operands and its check
of location tables all get through their checks' inputs without overflowing. A lost `@[csimp]` would then go
unnoticed. With the stack pinned, every one of those functions overflows on
its check's input, measured on 2026-12-23 at 16 MiB and at 32 MiB, by calling
each from a module that imports `Koan` alone. All of `KoanTest` passes at 8 MiB
and at 16 MiB. At 4 MiB the interpreter overflows in `KoanTest.Interpreter`.
So 16 MiB leaves a factor of two each way. A test that needs more stack, or a
spec function that needs less, is a reason to measure again, not to drop the
pin.

An agent chose this on 2026-12-23, in #57, as easy to change later; the human
has not ruled on it.

Rejected: raising the deep checks above where the compiled spec functions
overflow on the default stack, about 10,000,000 levels. The checks would take
longer and more memory, and would still depend on a stack that no file sets.
Rejected too: accepting that the `#guard`s no longer catch a lost fast path,
and leaving that to the `koan-ref` binary's checks alone.
