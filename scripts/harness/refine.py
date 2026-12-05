"""How the harness judges a test (ADR-2026-10-30-2135, ADR-2026-10-29-2008).

A differential test passes when the native result refines koan-ref's: the
same number of values, each equal to koan-ref's, or anything of its type
where koan-ref returns poison. A test whose koan-ref result is UB or fuel
exhausted proves nothing, so it is invalid, never a pass. A stuck run of a
valid module is a failure (NeverStuck). An interpreter-only test passes
when koan-ref gives the result it expects; an expected UB matches any reason.
`sets.py` judges a run that makes choices by its set of outcomes. A native
run that outgrows its stack proves nothing either, so it makes its test
invalid, as a run out of fuel does on the other side
(docs/decisions/testing-and-harness.md#a-run-that-outgrows-its-stack).
"""

from dataclasses import dataclass

import ends
import native_ends
import trace_events
import value_text
from world_final import FinalRegions

DECIMAL = value_text.DECIMAL
FLOAT_ALIASES = value_text.FLOAT_ALIASES
INT_TYPE = value_text.INT_TYPE
bits_of = value_text.bits_of
float_format = value_text.float_format
is_value = value_text.is_value

POISON = ends.POISON
UB = "ub"
FUEL_EXHAUSTED = "fuel-exhausted"
STUCK = "stuck"
RETURN = "return"

PASSED = "passed"
FAILED = "failed"
INVALID = "invalid"
# How a failure of the end of a return, not of its values, begins.
END = "the end of the return: "


@dataclass(frozen=True)
class Outcome:
    """What `koan-ref run` reports for one run: with `--world`, a return also
    gives its end (`ends.End`), which the harness reads from every run."""

    kind: str
    values: tuple[str, ...] = ()
    reason: str = ""
    end: ends.End = ends.NOTHING

    def show(self) -> str:
        if self.kind == RETURN:
            return "returns " + show_values(self.values)
        if self.kind == FUEL_EXHAUSTED:
            return "runs out of fuel"
        what = "is stuck" if self.kind == STUCK else "hits UB"
        return f"{what} ({self.reason})" if self.reason else what


@dataclass(frozen=True)
class Judgement:
    status: str
    why: str = ""


@dataclass(frozen=True)
class OutOfStack:
    """A native run that reported that it outgrew the bytes of stack it
    reserved. That is a limit of the run, not a wrong result."""

    size: int

    def show(self) -> str:
        return f"runs out of its {self.size} bytes of stack"

    def judgement(self) -> Judgement:
        return Judgement(
            INVALID,
            f"native code outgrew its {self.size} bytes of stack, so the test"
            " proves nothing: recurse less deep, or raise ulimit -s",
        )


class Returned(tuple):
    """A native return with its global bytes and optional scripted-world report.
    The report lists acts in execution order and regions in handle order.
    Float decoding and poison rechecks preserve both."""

    memory: tuple = ()
    trace: tuple | None = None
    escaped: tuple = ()

    def __new__(cls, values=(), memory=(), executable=None, *, trace=None, escaped=()):
        r = super().__new__(cls, values)
        r.memory = tuple(memory)
        r.executable = executable
        r.trace = None if trace is None else tuple(trace)
        r.escaped = escaped if isinstance(escaped, tuple) else tuple(escaped)
        return r

    def with_values(self, values) -> "Returned":
        return Returned(
            values, self.memory, self.executable, trace=self.trace, escaped=self.escaped
        )


def show_values(values) -> str:
    return "[" + ", ".join(f'"{v}"' for v in values) + "]"


def native_allocations(native, outcomes) -> tuple | str:
    """The native allocations needed by these returns, or a tool failure."""
    globals_ = native.memory if isinstance(native, Returned) else ()
    if isinstance(native, Returned) and native.executable is not None:
        globals_ = native.executable.globals(globals_)
        if isinstance(globals_, str):
            return globals_
    if (
        isinstance(native, Returned) and isinstance(native.escaped, FinalRegions)
    ) or any(
        a.kind == "function" and a.live for o in outcomes for a in o.end.memory or ()
    ):
        if not isinstance(native, Returned) or native.executable is None:
            return "no executable supplies native function bases"
        functions = native.executable.functions
        return functions if isinstance(functions, str) else globals_ + functions
    return globals_


def refines(ref: Outcome, native, types, *, allocations=None) -> Judgement:
    """Judges a differential test.

    `native` is the list of values that native code returns, or a string
    saying how it failed. `types` are the function's result types.

    A native address is related to an observed allocation through the
    reference pointer's offset. A scripted build also reports ordered acts
    and the final state of each allocation granted a world handle.
    """
    observed = getattr(native, "trace", None)
    if ref.kind == UB:
        if observed is not None:
            why = trace_events.difference(ref.end.trace, observed, prefix=True)
            if why:
                return Judgement(FAILED, END + why)
        return Judgement(INVALID, "UB allows any result, so the test proves nothing")
    if ref.kind == FUEL_EXHAUSTED:
        return Judgement(
            INVALID,
            "the result depends on the fuel budget: raise the test's budget, or"
            " make it an interpreter-only test that expects fuel-exhausted",
        )
    if ref.kind == STUCK:
        return Judgement(FAILED, "no run of a valid module is stuck")
    why = ends.unjudged(ref.end, ends.NOTHING)
    if why is not None:
        return Judgement(INVALID, f"{why}, so the test proves nothing")
    if isinstance(native, OutOfStack):
        return native.judgement()
    if isinstance(native, str):
        return Judgement(FAILED, "native code fails where koan-ref returns")
    if observed is None and ref.end.trace:
        return Judgement(
            INVALID, "native code did not report a trace for the observed events"
        )
    why = trace_events.difference(ref.end.trace, observed or ())
    if why:
        return Judgement(FAILED, END + why)
    if len(native) != len(ref.values):
        return Judgement(
            FAILED,
            f"koan-ref returns {len(ref.values)} values and native code {len(native)}",
        )
    if len(types) != len(ref.values):
        return Judgement(
            FAILED, f"the function returns {len(types)} values, not {len(ref.values)}"
        )
    seen = []
    for i, (want, got, ty) in enumerate(zip(ref.values, native, types), 1):
        if ends.pointer_memory(ty) is not None:
            if not is_value(got, "i64"):
                return Judgement(FAILED, f"value {i}, {got}, is not an address")
        elif want == POISON:
            if not is_value(got, ty):
                return Judgement(FAILED, f"value {i}, {got}, is not a value of {ty}")
        elif got != want:
            return Judgement(FAILED, f"value {i} is {got}, not {want}")
        seen.append(got)
    if allocations is None:
        allocations = native_allocations(native, (ref,))
    if isinstance(allocations, str):
        return Judgement(FAILED, allocations)
    found = native_ends.refined(
        ref.end,
        ref.values,
        allocations,
        seen,
        types,
        escaped=getattr(native, "escaped", ()),
    )
    if found is None:
        return Judgement(PASSED)
    why, invalid = found
    return Judgement(INVALID, why) if invalid else Judgement(FAILED, END + why)


def expected(ref: Outcome, expect) -> Judgement:
    """Judges an interpreter-only test that expects `expect`: a tuple of
    values, each a value or poison, or UB or fuel exhausted."""
    if ref.kind == STUCK:
        return Judgement(FAILED, "no run of a valid module is stuck")
    if isinstance(expect, tuple):
        if ref.kind == RETURN and ref.values == expect:
            return Judgement(PASSED)
        return Judgement(FAILED, "the test expects " + show_values(expect))
    if ref.kind == expect:
        return Judgement(PASSED)
    return Judgement(FAILED, f"the test expects {expect}")
