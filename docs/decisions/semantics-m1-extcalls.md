# Current decisions: semantics, external calls in M1

This page continues semantics-m1-trace.md, which says what an M1 run shows
and how the world answers it. It says how a call to an external declaration
runs, in each layer, and the conditions under which poison handed to the
world keeps the refinement theorems. It is the record: when this page and
an ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610). ADR-2026-11-09-1540 holds the direction decision,
and ADR-2026-10-29-2009 the run's rule for a call.

## External calls

The human ruled on 2026-11-21, on #51, how an external call runs. The
spec states the core's events and its traced semantics op by op
(`lean/Koan/Core/Event.lean`, `lean/Koan/Core/Trace.lean`), and the run
hands a call to a declaration to the external-call rule
(`lean/Koan/Execution/ExtCall.lean`), UB in the layers with no world. The core and CoreGpu use the traced external-call rule at every declaration
call. A direct call resolves in its enclosing module. A definition takes
its exact argument and result types. In the absence of a definition, a
fixed declaration takes exactly its declared inputs, a variadic declaration
requires its fixed prefix, and both require the exact result list. A
definition and a declaration each have a function address (`funcaddr`),
and a `call_indirect` that picks a declaration runs this rule, under the
same acceptance test ([function addresses](semantics-m1-functions.md)).
Each valid external call carries
the effects described on semantics-effects-summaries.md. Native code
calls a declaration with the C ABI, directly or through its address
([the ABI](x86-64-backend-abi.md#indirect-calls-to-external-declarations)).

- **The core's traced rule.** The spec defines the core's
  traced external-call rule (`lean/Koan/Core/ExtCallRule.lean`): the call
  lets escape what it reaches, shows its event from there, asks the
  world, and reads the reply back as its results, each pointer by its
  handle in the traced state the world's actions leave. A reply whose
  values do not have the call's result types, or that names a handle of
  no escaped allocation of the pointer's memory, is one the world cannot
  give, as an action it cannot take is, so the call has no outcome for
  it; a poison of each result type is always one it can give. The rule
  has finitely many outcomes given the world's answers, and is monotone
  when both calls let escape the same allocations in the same order. The reading
  of a reply is an agent's choice, made in stage 3b-2a, not a ruling.
  Rejected: read a bad handle as poison, which lets a reply that names no
  allocation stand for one that does.
- **One `call` op.** When `call` names an external declaration, the run
  hands the call to a new external-call rule of the dialect, given the
  symbol, the arguments and the result types. In the traced layer the
  core's rule shows the event and asks the world. An indirect call (#48)
  whose pointer names a declaration reuses it. Rejected: a separate op,
  `call_extern`, valid only on a declaration.
- **The layers with no world.** In the set-monad and memory layers an
  external call is UB, as a stand-in. Every guarantee with memory keeps
  its statement and stays true, but says nothing of code that calls
  outside the module: the traced guarantees are the ones that cover
  external calls. Rejected: any results and any memories, which breaks
  the finiteness that congruence in the callee needs; and guarantees
  with memory that cover only modules that call no declaration.
- **Congruence in the callee over traced runs** takes its hypothesis over
  traced runs from every traced state (`Func.traceRunsFrom`), the form the
  traced layer's own theorem takes. Rejected: the hypothesis with memory,
  plus no external call, volatile access or assembly block in either body
  of the callee.
- **Poison handed to the world.** Alive2's rule: a target may not let
  escape what the source did not, so refined arguments over traced runs
  gains that condition. Rejected: the call freezes the poison it hands
  out, which gives a call infinitely many outcomes; and handing poison to
  the world is UB, which an uninitialised buffer or struct padding passed
  to C would hit.
- **Poison handed to the world, in the callee.** Congruence in the callee
  over traced runs gains the condition that refined arguments gains: the
  new module may not let escape what the old one did not. The human ruled
  this on 2026-11-22, on #51 (Q5). Rejected: keep the theorem
  unconditional, and ask that the new callee hold no pointer wherever the
  old one returned or left poison.
- **The condition binds the source path the proof picks.** The traced
  engine's obligation for the external-call rule takes an agreement of the
  two calls (`ExtTraceMonotone`, `lean/Koan/Execution/TraceObligations.lean`),
  by default the one that always holds; the core uses equality of the ordered lists after escape
  (`ExtAgree.escaped`), as does CoreGpu. A
  guarded obligation can hold at every symbol, so a call whose callee is
  picked is asked it at every symbol, and a call that names its callee at
  that symbol, with no narrowing to the declared symbols. The run-level
  condition is a _guard_ (`TCfg.Guard`,
  `lean/Koan/Execution/TraceGuard.lean`): a set of pairs of configurations,
  the source's and the target's, holding the pair the run starts from and
  closed under the source's choices. Where the source has a step that
  matches the target's, the guard has one; where the target enters a
  callee both modules run, the guard pairs the two entries, and where the
  target tail-calls one, the two entries in their callers' place, after
  each leaves its caller's frame (#54). At a changed
  callee the selected inputs have an entry guard for the old body in the
  old module. Where the
  target calls a declaration, the guard has a source call where the two
  agree, which shows that the source has a matching step. No clause says
  the source has a step, so the guard restates no conclusion. In one
  module, under an agreement that every call has with itself, and when
  refinement of values and acts is reflexive, the pairs of equal
  configurations form a guard, so equal arguments meet the condition. The
  engine of returns and UB (`Func.traceOps_tAllowed`) takes the source's step
  from the guard. This form is an agent's choice, made in #51's stage
  3b-2b-1, not a ruling. Rejected: every source path that goes in step
  agrees at each external call, which fails for equal arguments when the
  source chooses, as `memcpy` with a poison length does. Stage 3b-2b-2 uses the same guard at every move of a diverging run
  and at each selected callee entry. Congruence compares the old body on
  the two guarded inputs, then applies Q3 on identical arguments and
  traced state.
- **What "the same" escapes means.** The no-new-escape condition of Q4
  and Q5 compares the escaped lists as ordered lists: the same
  allocations, in the same order, since the world names each by its
  place. The human ruled this on 2026-11-22, on #51 (Q6). Rejected: the
  same set of allocations plus a renaming of handles, which needs
  refinement of traces up to a permutation.
