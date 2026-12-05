"""Planted errors that the native world judgement must catch end to end.

Each mutation builds a scripted corpus fixture natively with one planted
error, either in the module that native code runs or in the world that its
stubs replay, and judges it against koan-ref's run of the unmutated
fixture. The unmutated build must pass in the same run, so a mutation that
is caught only because nothing passes proves nothing. A mutant must fail
by judgement: a build failure or an invalid test does not count. The human
approved this check on 2026-12-04 (#46).
"""

from dataclasses import dataclass
from pathlib import Path

import corpus
import differential
import world_native
from execution import ProcessRuns
from refine import FAILED, PASSED
from report import Report


@dataclass(frozen=True)
class Mutation:
    name: str
    fixture: str
    func: str
    # A text replacement in the module that native code runs.
    old: str = ""
    new: str = ""
    # The world that the native stubs replay in place of the test's.
    world: str | None = None


MUTATIONS = (
    Mutation(
        "a wrong store",
        "canonical/native-world.koan",
        "@write",
        "%x: i8 = const 7",
        "%x: i8 = const 8",
    ),
    Mutation(
        "a wrong external call",
        "canonical/native-world.koan",
        "@write",
        "call @close %p",
        "call @other %p",
    ),
    Mutation(
        "a skipped callback",
        "canonical/native-callback.koan",
        "@main",
        world="callback @cmp 4\nanswer\nanswer\n",
    ),
    Mutation(
        "a wrong callback result",
        "canonical/native-callback.koan",
        "@main",
        "ret %x @0",
        "ret %one @0",
    ),
    Mutation(
        "a wrong nested call",
        "canonical/native-callback.koan",
        "@main",
        "call @audit @0",
        "call @visit @0",
    ),
)


class Observed:
    """The runs of one test, keeping each native result, so that a failure
    counts as a catch only when the native run itself was judged."""

    def __init__(self, runs: ProcessRuns):
        self.runs = runs
        self.unavailable = runs.unavailable
        self.natives = []

    def __getattr__(self, name):
        return getattr(self.runs, name)

    def native(self, args):
        result = self.runs.native(args)
        self.natives.append(result)
        return result

    def judged(self) -> bool:
        return bool(self.natives) and not any(isinstance(r, str) for r in self.natives)


def mutate(text: str, m: Mutation) -> str:
    if not m.old:
        return text
    if text.count(m.old) != 1:
        raise ValueError(f"{m.fixture} does not contain {m.old!r} exactly once")
    return text.replace(m.old, m.new)


def check(
    koan_ref: str,
    builder: str | None,
    modules: list[corpus.Module],
    work: Path,
    report: Report,
    mutations=MUTATIONS,
):
    """Add one report line for each mutation: passed when the control
    passes and the mutant fails by judgement."""
    for i, m in enumerate(mutations):
        title = f"mutation {m.fixture} {m.func}: {m.name}"
        try:
            module = next(x for x in modules if x.name == m.fixture)
            test = next(t for t in module.tests if t.func == m.func and t.world)
            path = module.path
            text = path.read_text(encoding="utf-8")
            mutant_text = mutate(text, m)
        except (OSError, ValueError, StopIteration) as e:
            report.add(FAILED, title, f"the fixture does not fit: {e!r}")
            continue
        types = corpus.result_types(text).get(m.func)
        params = corpus.param_types(text).get(m.func)
        out = work / f"mutation-{i}"
        out.mkdir()
        mutant = out / path.name
        mutant.write_text(mutant_text, encoding="utf-8")
        statuses = []
        for name, source, world in (
            ("control", path, test.world),
            ("mutant", mutant, test.world if m.world is None else m.world),
        ):
            exe = world_native.build(builder, source, world, out / name)
            if isinstance(exe, str):
                statuses.append((None, f"{name} {exe}"))
                continue
            runs = Observed(ProcessRuns(koan_ref, path, test, exe))
            result = differential.evaluate(test, types, params, runs)
            status = result.judgement.status
            if result.reference_failure is not None or not runs.judged():
                status = None
            statuses.append((status, f"{name}: {result.detail}"))
        (control, control_detail), (got, detail) = statuses
        if control != PASSED:
            report.add(
                FAILED, title, f"the unmutated build must pass; {control_detail}"
            )
        elif got is None:
            report.add(FAILED, title, f"the mutant is not judged; {detail}")
        elif got != FAILED:
            report.add(FAILED, title, f"the harness does not catch it; {detail}")
        else:
            report.add(PASSED, title, detail)
