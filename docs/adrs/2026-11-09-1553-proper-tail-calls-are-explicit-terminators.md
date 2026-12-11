# A proper tail call is an explicit terminator that validation checks, and a chain of them runs in bounded space

Status: accepted
Tier: direction; area: semantics

## Decision

- **An explicit terminator.** `tail_call @f args`, and its indirect form
  (ADR-2026-11-09-1548), ends a block, calls the callee and returns the
  callee's results as the caller's own. Only marked calls are proper; a
  `call` followed by `ret` is promised nothing.
- **Validation.** The verifier rejects a tail call unless the callee's result
  types equal the caller's, no stack allocation of the caller is passed to the
  callee or reachable from its arguments, and the target's calling convention
  lets the callee reuse the caller's frame. Under System V on x86-64, the
  callee's stack arguments must fit in the caller's incoming stack-argument
  area. Each condition has a decidable rule (the human's rulings of
  2026-12-05 on #54, options A):
  - **Q1 A.** A function that has a tail call is rejected when a pointer
    derived from one of its own `alloca`s escapes. It is derived through
    `ptradd`, `fieldAddr` and block arguments, and it escapes as an operand of
    a call or a tail call, as the value a pointer store writes, as the operand
    of `ptr_expose`, as an operand of `asm`, and as an operand of another
    dialect's op.
  - **Q2 A.** Every module is classified under System V x86-64, whatever its
    target header, and the spec states the classification. The hidden
    result-area pointer counts first when the results go in memory; the
    callee's stack bytes, padded to 16, are at most the caller's. A direct
    callee must mark each result that the caller marks with the same `sext` or
    `zext`.
  - **Q3 A.** A direct tail call names a function of the module, never an
    external declaration; an indirect pick of a declaration is UB.

  An indirect tail call states no result markers, so its pick compares them:
  it admits only a function that marks each result the caller marks, with
  the same `sext` or `zext`, and a pick of any other function is UB. The
  human ruled so on 2026-12-09 (#248, option C).
- **The space promise.** The spec gives each run a frame depth, the number of
  calls that have not returned. A tail call replaces the caller's frame
  instead of adding one, so a chain of tail calls keeps the depth of its first
  caller. `koan-ref` and every backend keep this promise, and a native run
  checks it with deep tail recursion in the corpus.
- **Effects** are those of a call, plus control (ADR-2026-11-09-1541).

If the conditions or the promise meet a blocker in implementation, this ADR
and its page are edited in place.
[semantics-m1-tail-calls.md](../decisions/semantics-m1-tail-calls.md) states each
rule. The human placed proper tail calls (#42) in M1 as an explicit marker on
2026-11-09, on pmatos/funk#204, accepted this design the same day, and confirmed on
2026-11-11, on #42, that it stands.

## Why

A frontend that guarantees tail calls, such as Vow, needs a call in tail
position to reuse the caller's frame, so tail recursion runs in constant
stack. koan already has loops, so only such frontends need it. The spec had no
measure of space: fuel counts steps, and koan has no depth limit.

## Rejected alternatives

- **Every call in tail position is proper,** as in Scheme. Some such calls
  cannot reuse the frame under System V, so the promise would sometimes fail
  silently, or force an expensive convention on every call.
- **Q1 B:** check only the tail call's direct arguments and leave reachability
  to the run-time rule. It does not check the ADR's second half.
- **Q2 B:** apply the calling convention only to modules whose target header
  names x86-64, so a module without one would get no check.
- **Q3 B:** let a tail call name the same callees as `call`, declarations
  included, which puts the external-call protocol on the tail path.
- **#248 A:** reject an indirect tail call in a function whose results are
  marked, which refuses every such pick, even of a function that marks them.
- **#248 B:** leave the pick's markers unchecked, which breaks the promise
  that the caller's caller reads an extended result.
