# Current decisions: the koan explorer

This page continues [testing-and-harness.md](testing-and-harness.md). It says
what holds today for the koan explorer. It is the record: when this page and
an ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610).

## The koan explorer

The human asked on 2026-11-08 for a local web app to write koan and see what it
compiles to and means (pmatos/funk#216). The koan explorer is a local Python
server over `monk` and `koan-ref`: the package `scripts/harness/explorer/`,
started by `scripts/explorer.sh`. It imports the harness's modules, and the
`koan-harness-test` hook runs its tests. It has no dependencies and no build
step.

It has no semantics of its own. It runs the tools and shows what they report. A
verdict on a native run comes from `differential.evaluate`. A native run is
reported as unavailable, with no alarm, in two cases. The backend cannot lower
the module, or `koan-ref` cannot run the call.

Exhaustive mode runs `koan-ref` as the harness's first run does, with
`--nans` and no NaNs given, so each NaN choice tries the positive quiet NaN
alone. A run that makes a NaN choice then gets a part of its set, not "past
the budget", and the page says that the list is partial. The comparison with
native code reruns `koan-ref` with native code's NaNs, inside
`differential.evaluate` (ADR-2026-11-16-1630), so the explorer and the harness
judge a run alike (pmatos/funk#424, moved to #94). Rejected: a NaN field on the
page, since the native comparison already tries the NaNs that matter.

It binds to the loopback address, with no option to change that. Every request
must name a loopback `Host`, which stops DNS rebinding. Every POST must carry
the page's own `Origin` and be `application/json`. It serves one request at a
time, because native runs use `preexec_fn`. Native runs keep the harness's data
limit. Each tool and native program has 10 seconds by default, set by
`--timeout`.

Rejected: a Rust server, which would need a web dependency and a second copy of
the harness's judgement.
