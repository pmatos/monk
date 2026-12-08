# Current decisions: semantics, refinement over M1 traced runs

This page continues semantics-m1-trace.md, which says what an M1 run shows.
It says how the refinement theorems, refined arguments and congruence in
the callee, hold over traced runs. It is the record: when this page and an
ADR disagree, the page wins, and the ADR is fixed or deleted
(ADR-2026-11-09-1610). ADR-2026-11-09-1540 holds the direction decision.

These are decided designs. The spec states the core's and CoreGpu's traced
runs (`lean/Koan/Execution/TraceLift.lean`, `lean/Koan/Core/Trace.lean`,
`lean/Koan/Gpu/Trace.lean`), and, for every dialect with no event, refined
arguments and congruence in the callee over its traced runs from the
theorems with memory (`TraceRefine.lean`).
For a dialect that shows events, the spec defines the obligation of its
ops and proves that refined arguments allow each return, each UB and each
path out of fuel at its budget (`lean/Koan/Execution/TraceObligations.lean`
to `TraceArgs.lean`), and, when its ops have finitely many outcomes given
the world's answers, divergence too, so refined arguments in full
(`TraceSteps.lean` to `TraceDiverge.lean`) under unconditional op
monotonicity. The core and CoreGpu use the guarded theorem from a traced
state (`Func.traceRunsFrom_isRefinedBy_of_args`), then observe the end
of each return. For congruence in the callee over the traced runs of such
a dialect, the spec proves that replacing a callee's body by one that
refines it makes the new module run each call as the old one does, and
that each return and each UB of a caller in a module that does is allowed
by the old (`TraceAhead.lean` to `TraceReplace.lean`), and, when its ops
have finitely many outcomes given the world's answers, that each divergence
is too, so congruence in the callee in full (`TraceBranch.lean` to
`TraceReplaceDiverge.lean`). For the core and CoreGpu the guard pairs each external
call with a source call that preserves the ordered list of escaped
allocations. Congruence compares the two bodies from identical arguments
and traced states.

## Refinement over traced runs

These are pmatos/funk#233's choices of form for its third stage, within the rules of
semantics-m1-trace.md.

- **A dialect with no event.** Its traced semantics is its semantics with
  memory, lifted onto the memories of the traced state
  (`DialectTrace.ofMem`), so it lifts it (`LiftsMem`) by construction.
  `gpu` has this traced semantics.
- **The core's traced semantics, op by op.** The core's is its own
  (`Core.instDialectTrace`, #51): its events are external calls
  (`Core.Event`), and each op runs by its rule with memory, lifted
  (`OpLiftsMem`), since under the human's ruling of 2026-11-21 an external
  call runs by a rule of its own, not an op's. The core's ordinary ops inherit monotonicity and finiteness
  from memory. Declaration calls show an event and apply the world's
  reply. The sum embeds that core event and the returned values since the
  GPU dialect adds no types (`Gpu.extCall_iff`). Rejected: keep
  `DialectTrace.ofMem` for the core, whose events are none, so a run of the
  core could never show an external call.
- **From memory to the end of a return.** Returned values that refine
  others and memories that refine others, with the same allocations
  escaped, give ends of returns that refine each other under the renaming
  of every allocation to itself (`End.isRefinedBy_of_mem`). So, for a
  dialect with no event, refinement from the memories a run starts with,
  the memories each run ends with included, gives refinement of its traced runs
  (`Func.traceRuns_isRefinedBy_of_from`), and refined arguments and
  congruence in the callee from given memories hold over its traced runs
  and at every world (`Koan.Execution.TraceRefine`). For the core and CoreGpu,
  every return and every UB other than the external-call stand-in has a
  matching traced path with no acts (`Func.traceObservable_of_internalMemEnd`). Rejected: keep the core's
  guarantees over its runs with memory alone until the traced layer's own
  theorems exist, so the spec's traced runs would have none meanwhile.
- **A dialect with events.** Its refined arguments and congruence in the
  callee are the traced layer's own theorems (pmatos/funk#233, stages 3b and 3c),
  specialized in the core and CoreGpu to a guard that pairs the ordered
  escaped lists and a callee hypothesis over traced states. Divergence needs one source trace at every
  budget. An op with infinitely many outcomes `c` can show, on a poison argument, an event
  that differs with each `c` and is refined by the target's, then take `c`
  silent steps and return. The target then falls silent after its event,
  and no source outcome allows it. So the generic theorems of stages 3b
  and 3c take a hypothesis: each op has finitely many outcomes given the
  world's answers, as congruence with memory takes `OpsFinite`. The core's
  and CoreGpu's statements discharge that finiteness hypothesis
  (`Core.opsTraceFinite`, `Gpu.opsTraceFinite`). The human ruled this on
  2026-11-20, on pmatos/funk#233. Rejected: change how stage 1 judges divergence
  (`traceObservable`), a definition already merged.
- **The hypothesis, by position.** An op has finitely many outcomes given
  the world's answers (`OpsTraceFinite`) when, from each traced state and
  for each answer stream, its results whose acts agree with the stream
  place by place lie in one finite list: the agents' reading of the
  ruling. Rejected: finitely many for each list of answers, which an op
  showing `k` events for every `k` meets; then, on paper (not in Lean), a
  target could show acts forever that no source run shows.
- **Divergence by König's lemma.** A call shows no step, so the fuel
  between two steps is bounded by the module's chains of calls into entry
  blocks (`Module.exists_callBound`); a cycle never shows a step again
  (`Func.traceOps_silent`). A path cut at a budget `W (N + 1)` keeps its
  first `N` steps (`Func.traceOps_cut`, `Func.traceRuns_truncates`). With finitely many traces at one budget, the
  pigeonhole principle and König's lemma give the source's trace
  (`TRun.diverge_allowed`, `TRun.reacts_allowed`). Rejected: a hypothesis
  bounding that fuel, which every core module needs.
- **The obligation of an op with events.** An op is monotone in the traced
  layer (`OpTraceMonotone`): from operands and a traced state that refine
  others, each way it may end is allowed by a way it may end on those
  others. For nonterminators running their own rules, the guard compares
  the operands and states of its selected pair by an operation-specific
  agreement. This separates the handle a volatile store can grant for the
  stored value from the location it accesses. The existing external-call
  agreement still compares escaped call arguments in order. One traced state refines another when its memories refine the
  other's and the same allocations escaped, in the same order, so the
  world names each by the same handle. A result allows a result that
  refines it, after acts that refine its own one by one, with a traced
  state that refines its own. UB after the acts `t` allows any way of
  ending that first shows acts refining `t`. The step before each op and
  the lift of a semantics with memory keep the obligation, so the core and
  CoreGpu meet it from their monotonicity with memory
  (`Core.traceOpsMonotone`, `Gpu.traceOpsMonotone`). Rejected: escaped
  lists related only by the renaming of allocations, which refined
  arguments do not need: both runs allocate the same ids, in step.
- **The core's external-call rule, on its own.** On arguments and traced states
  that refine others, the core's rule (`Core.traceExtCall`) is monotone
  when the two calls
  leave equal escaped lists, the same allocations in the same order
  (`Core.traceExtCall_isRefinedBy`), and not otherwise (Q4, Q6). It has an
  outcome from every traced state, gives values of the call's result
  types, and has finitely many outcomes given the world's answers
  (`Core.traceExtCall_finite`), so it meets the hypothesis of divergence
  as it is. For runs from given traced states, `Func.GuardedEntry`
  places the successful entries in a guard. The refinement theorem for
  two modules uses an agreeing call to establish a matching step, then
  selects a matching successor inside the guard. The same choice is made
  at every configuration of an infinite branch. Both the core and CoreGpu
  instantiate this guard with `ExtAgree.escaped` using the run's names
  for the memories of pointer arguments.
- **Refined arguments run in step.** On arguments that refine others, a
  function's traced runs and its runs on those others run the same ops at
  the same budget, with the same steps left after each return. So each
  path of the first that is not stuck is allowed by a path of the second
  at the same budget (`Func.traceRun_allowed`). Each return and each UB
  of the traced runs is allowed, and so is each path out of fuel, at its
  budget (`Koan.Execution.TraceArgs`). Rejected: allow a path by one at a
  smaller budget, as the theorems with memory do for black boxes, which
  only congruence in the callee needs (stage 3c).

## Congruence in the callee over traced runs

These are pmatos/funk#233's choices of form for stage 3c, within the rules of
semantics-m1-trace.md.

- **Runs from a traced state.** A callee runs from the traced state its
  caller reached, and its caller goes on from the one it leaves. So the
  hypothesis compares the new callee with the old one on their traced runs
  from every traced state, which return their values with the traced state
  they end in (`Func.traceRunsFrom`), as congruence with memory compares runs
  from every memories. Rejected: compare them only from the memories a run
  starts with, which says nothing of a call made from another traced state.
- **A traced black box.** Each call of the replaced callee is a black box:
  on refining arguments and states selected by the caller's guard, the new callee's traced
  behaviour, the traced states it ends in included, refines the old one's
  (`TraceBlackBox`). Replacing a body gives one from the hypothesis and
  refined arguments from a traced state (`Func.traceRunsFrom_isRefinedBy_of_args`,
  divergence included). The old callee's own entry guard justifies that step
  in the old module. Q3 then compares both bodies on the identical second
  input. The two comparisons compose when refinement of values and events is
  transitive (`Module.replaceBody_traceCallsRefined`). Rejected: ask the
  black box of the generic theorem directly, which leaves every caller to
  prove refined arguments from a traced state.
- **Tail calls of a replaced callee.** A proper tail call (#54) of the
  replaced callee is a black box too: the callee runs in its caller's place,
  so its traced behaviour is its caller's from there on. Each black box asks
  that the new callee have the old one's result types (`results` of
  `BlackBox`, `MemBlackBox` and `TraceBlackBox`), so that a tail call of
  either is stuck on the same callers. A call chain may end with a tail call
  (`Module.callHead?`), and divergence follows it as a move of its own
  (`TCfg.Move.tail`). Rejected: compare a tail call as a call and a return,
  which leaves the caller's frame one step late and breaks the space
  promise.
- **Allowed at some budget, acts compared.** The old callee and the new one
  may take different numbers of steps, so a caller's two runs do not go in
  step. A path of the new module's run is allowed by one of the old module's
  at some budget, comparing acts, not steps (`TAllowed`), as the theorems
  with memory allow a black box's path at some budget
  (`Koan.Execution.MemoryBlackBox`). More fuel keeps a return, with as many
  more steps left, and UB (`Func.traceOps_up`), so a callee's return at one
  budget and the rest's at another give the whole's at their sum plus one.
  Rejected: allow in step, as refined arguments do, which a replaced body
  with a different number of steps breaks.
- **Divergence across the callee, move by move.** In-step divergence
  (`TRun.ExhaustedAllowed`) compares the two runs tick for tick at each
  budget, and a black box speaks only of behaviours, never of one path out
  of fuel. So the target is followed move by move: an op with one of its
  outcomes, entering a callee, or a callee's whole return (`TCfg.Move`).
  Under the ruled hypothesis that each op has finitely many outcomes given
  the world's answers, a pigeonhole step finds a move that infinitely many
  of the target's paths take (`TGood.move`). The target's branch of such
  moves shows its whole stream (`TBranchT.exhaustive`), and the source
  selects each next pair within the same guard, or allows the stream by UB or by the black box
  (`TCfg.Follows.allows`). Rejected: reuse in-step divergence across the
  black box, which a replaced body that takes a different number of steps
  breaks.
- **The target's stream at unboundedly many budgets.** The pigeonhole step
  asks of a run that it show its stream for each number of acts at
  unboundedly many budgets (`TGood`), not at every budget. Rejected: ask it
  at every budget, which cutting a callee down to a smaller budget breaks:
  each cut can cost `W` steps of fuel for each of the callee's steps, so the
  deadlines would grow at every move.
- **The core's hypothesis over traced runs.** Each callee entry can already
  have escaped memory. Compare the new body with the old on the same
  arguments from every traced state, including those escapes. The caller's
  entry guard supplies ordered escape agreement along the chosen paths
  and a guard for the old body at each replaced call. This is the human's
  ruling of 2026-11-21 and 2026-11-22 on #51 (Q3–Q6). Rejected: a
  hypothesis over memory runs alone, which cannot observe the callee's
  interactions with the world.


For ordinary execution with callbacks, `CallbackWorld.observedRuns` marks
the initial external call once. A callback return continues that call and
records the next world response at the current position. Erasing marks
gives the same ordered phases. At each budget the core and combined GPU
rules have finitely many exhausted traces for a fixed answer stream.
Every finite prefix of a return, UB, silent divergence or reactive
divergence has a nested public projection that expands to exactly those
phases (`CallbackWorld.observed_projects`).

For a completed caller run, `CallbackWorld.replaceBody_completed` allows
the source to return refining values and reachable memory at its own fuel
budget, or to reach UB on an earlier refining prefix. Its entry guard
follows one source continuation through ordinary instructions and calls.
At an external declaration it guards the first request and each callback
return before the world acts again. Only callbacks that the world can
actually enter need the changed function’s local contract.
A tail call's guard gives the entry condition of the function it
selects, at the states with the caller's frame left
(`CallbackWorld.Conditions.tailSelect`), and its callee runs in the
caller's place (ADR-2026-11-09-1553).

The hypotheses of `completed_refines` can hold together in the
degenerate case: with one module on both sides and no function renamed,
equality guards every configuration, entry and phase
(`CallbackWorld.completed_refines_self`). That instance still assumes
reflexive refinement of values and acts, a monotone surface and
`Ordinary` blocks, and its black boxes hold vacuously. It does not
instantiate `replaceBody_completed`. A replaced body leaves the run items
unchanged (`CallbackWorld.runItems_replaceBody`), so
`replaceBody_completed` can take `items := M.runItems` for both modules.
Export is kept only by hypothesis, because the permissions see the whole
function.

Divergence through callbacks (#51) follows a callback run move by move. A
configuration is a frame that runs its ops, or a declaration that waits for
the world's response with its caller's frame and call
(`CallInteraction.CCfg`). A response is a move of its own and takes no fuel.
A callback that returns at the budget `U` is one move of `U + 1` steps
(`CCfg.Move`). Rejected: one move from the caller for the whole exchange, as
`TCfg.Move.ext` is for an atomic external call, which leaves no move into a
callback that never returns.

The following proof carries a guard: a set of pairs of configurations, the
source's first (`CallInteraction.CCfg.Guard`). A pair of frames is guarded
when they run the same ops of the same function from an environment and a
traced state that the target's refines, and the frame guard that
`CallbackWorld.Conditions` carries pairs them. A pair of waiting
declarations is guarded when it is the same suspended call of the same
declaration, with refining environments, at phases that the per-phase
`gate` relates. The guard takes its parts from `Conditions`: the frame
pairs are `G`'s, a request's and a return's pairs are the gate's, and an
entry that `select`, `tailSelect` or `invites` selects starts a guarded
pair through `Entry` (`CCfg.Guard.entry`, `Conditions.guard_wait`).
Rejected: one guard for both kinds of configuration, which cannot say that
a frame is matched with a waiting declaration. The guard's closure under
the moves of `CCfg.Move`, which re-picks the source's step inside it, is
the next stage of #51.

Following a frame's moves through callbacks uses two new objects
(`CallInteraction.CCfg.Allows`, `CCfg.Follows`). A configuration _allows_ a
stream when it hits UB after acts that the stream first shows, refined, or
shows at every budget a stream that the stream refines. A _followed_ pair is
a guarded pair whose frame runs ops with monotone rules where they have no
callee. At a followed pair, a nonterminator's own rule and a terminator's
exit are each followed by the source's rule, whose acts the target's refine
and whose successor pair the guard holds; a source that hits UB first allows
the target's stream (`CCfg.Guard.stepDenote`, `CCfg.Guard.stepGoto`).
Rejected: one lemma for every move, which ties the frame cases to the calls
engine.

The moves that enter a callee, request a declaration, bind a call's results
or answer the world are the next stage's. They need the calls and the
exchange engines: a call's callee must be followed as a black box, and a
declaration's exchange as the world's answers at the gate. Which waiting
declaration a guarded pair is at is not enough to follow its `finish`: the
resumed frame pair is in the guard only through the call that was requested,
and a waiting configuration does not keep the state before its arguments.
The resolution (recorded on #51) is that the whole-branch relation
accumulates the call origin: the pre-argument state and both `TCallsAt`
derivations travel with the pair (`CCfg.Origin`), and `finish` reads them
there (`CCfg.Branch`, `CCfg.Branch.back`, `CCfg.Origin.returned`). Rejected:
carrying the origin in the configuration, which changes stage 1a, and adding
it to `CCfg.Guard`, which widens the guard beyond the conditions.

The branch requests a declaration by `CCfg.Branch.stepRequest` and answers
with an unchanged function's callback by `stepCallback`/`stepCallbackFor`:
a waiting pair with the call's origin, and the callback's body. The origin
also carries the exchange path from the request to the current phase:
`Completed` ends only at a response's `ret`, so the partial path is its own
inductive `PathToPhase`, whose `resume` is a callback's response, body and
resume, and `PathToPhase.completed` replays it with the finish response as
the target's whole dispatch (`finish` at `.returned`). Storing that path in
the configuration or the guard was rejected for the same reasons as the
origin. The remaining moves and the assembly are not yet written.
