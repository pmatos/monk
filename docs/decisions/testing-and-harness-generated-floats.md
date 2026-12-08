# Generated float functions and fast-math flags

The float functions that each generated program adds, and the fast-math
flags one op of them may carry (`floats.mojo` and `flags.mojo`, #47,
pmatos/funk#219 and #242). They are part of the programs
[testing-and-harness-generated.md](testing-and-harness-generated.md) describes.

## Float functions

Each program also has one or two float functions (`floats.mojo`, pmatos/funk#219), at
`f32` or `f64`. A float function is one block: a chain of one to five ops
that may give a NaN (the arithmetic ops, `fpext` and `fptrunc`), each on the
value before it, so every value reaches `ret`. It may also return an earlier
float and an `fcmp` result. Its arguments are often zeros, infinities, quiet
and signalling NaNs with payloads, and boundary values. It has no fast-math
flag, no integer op on a NaN's bits and no UB, so its runs are compared with
native code by the rules of
[testing-and-harness-floats.md](testing-and-harness-floats.md#how-a-nan-result-is-judged).
Each of their runs reaches native code, so they count towards the share that
the hook's floor asks for.

A second run of `koan-ref` that tries native code's NaNs charges every NaN
choice. A float function has at most two float results and five ops that
may choose a NaN, so it charges at most 2 bits for each, 10 in all, within
the budget of a generated run, since the human ruled on 2026-11-16 that NaN
tries count against the budget (pmatos/funk#219 Q2). Rejected: making a run past the
budget interpreter-only, which would hide a native NaN that no NaN choice
gives.

## Fast-math flags

Each program also has `@flags.op` (`flags.mojo`, #47, pmatos/funk#242). It
applies one float op of arithmetic, which carries `nnan`, `ninf` or both and
maybe `nsz`, to its `f32` or `f64` parameters. It also compares the first two
with an `fcmp` that carries the same `nnan` and `ninf`. Its first run passes
a NaN or an infinity that a flag forbids as the first argument, so
`koan-ref` must return two poisons. Its other runs are on special floats and
are compared with native code, whose any value refines poison. `nsz` and a
NaN result cost at most 3 bits of the run's budget. Since native code
refines poison with any value, only a bug in `koan-ref` that drops a flag
shows, and only the run with stated results can catch it.
