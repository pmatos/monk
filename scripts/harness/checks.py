"""The harness's checks: the verdicts of both tools on every text, and the
tests of the corpus's modules."""

from pathlib import Path

import corpus
import differential
import koantext
import tools
import world_native
import world_stubs
from execution import ProcessRuns
from refine import FAILED, PASSED, Judgement, expected
from report import Report
from tools import ACCEPTED, Verdict


def show(result) -> str:
    return result if isinstance(result, str) else result.show()


class Harness:
    def __init__(
        self,
        monk: str,
        koan_ref: str,
        work: Path,
        report: Report,
        world_builder: str | None = None,
    ):
        self.monk = monk
        self.koan_ref = koan_ref
        self.work = work
        self.report = report
        self.builds = 0
        self.world_builder = world_builder

    def verdicts(self, path: Path):
        """What `monk verify --json` and `koan-ref validate` say of `path`."""
        a = tools.verdict(tools.run([self.monk, "verify", "--json", str(path)]))
        b = tools.verdict(tools.run([self.koan_ref, "validate", str(path)]))
        return a, b

    def accepted(self, name: str, path: Path, quiet: bool = False) -> bool:
        """Checks that both tools accept a module of the corpus or of the
        generator."""
        a, b = self.verdicts(path)
        ok = all(isinstance(v, Verdict) and v.verdict == ACCEPTED for v in (a, b))
        detail = f"monk verify: {show(a)}; koan-ref validate: {show(b)}"
        if not ok:
            detail += messages(a, b)
        self.report.add(PASSED if ok else FAILED, name, detail, quiet)
        return ok

    def rejected(self, reject: corpus.Reject, index: int):
        """Checks that both tools reject a must-reject text at the stage it
        names, and a parse error at the same position."""
        path = self.work / f"reject-{index}.koan"
        path.write_bytes(reject.text)
        a, b = self.verdicts(path)
        ok = (
            isinstance(a, Verdict)
            and isinstance(b, Verdict)
            and a.agrees(b)
            and a.verdict == reject.verdict
        )
        detail = f"monk verify: {show(a)}; koan-ref validate: {show(b)}"
        if ok:
            detail += f" ({reject.rule})"
        else:
            detail += f"; both must give {reject.verdict}, since the text"
            detail += f" breaks a rule: {reject.rule}" + messages(a, b)
        self.report.add(PASSED if ok else FAILED, reject.name, detail)

    def tests(self, module: corpus.Module, accepted: bool):
        """Runs a module's tests."""
        if not module.tests:
            return
        if not accepted:
            for t in module.tests:
                self.report.add(
                    FAILED,
                    t.show(),
                    "not run: monk verify and koan-ref validate must both"
                    " accept the module first",
                )
            return
        text = module.path.read_text(encoding="utf-8")
        types = corpus.result_types(text)
        params = corpus.param_types(text)
        images = self.images(module, text)
        for t in module.tests:
            self.test(
                module.path,
                t,
                types,
                images.get(t.world, "is not built"),
                params.get(t.func),
            )

    def images(self, module: corpus.Module, text: str):
        """One native image per distinct script. An empty script still provides
        the link-time stubs when another function in the module calls out."""
        scripts = dict.fromkeys(t.world for t in module.tests if t.expect is None)
        externs = bool(scripts and "extern" in text and self.stubbed(text))
        images = {}
        for script in scripts:
            self.builds += 1
            out = self.work / f"build-{self.builds}"
            out.mkdir()
            if script or (externs and self.world_builder):
                images[script] = world_native.build(
                    self.world_builder, module.path, script, out
                )
            else:
                images[script] = tools.build(self.monk, module.path, out / "exe")
        return images

    @staticmethod
    def stubbed(text: str) -> bool:
        """Whether a test without a world still builds with the observer's
        stubs: the module calls out or takes a declaration's address (#178),
        and the scripted build can observe it. Otherwise it builds with
        `monk build`, as before the scripted build."""
        try:
            return bool(world_stubs.calls(text)) and not world_stubs.unsupported(text)
        except koantext.TextError:
            return False

    def interpreter_only(self, path: Path, t: corpus.Test) -> str:
        """Runs a test with `expect` on koan-ref alone, adds it to the report
        and returns its status."""
        runs = ProcessRuns(self.koan_ref, path, t, "is not built")
        ref = runs.scripted(t.args, t.choices)
        j = (
            Judgement(FAILED)
            if isinstance(ref, str)
            else expected(ref.outcome, t.expect)
        )
        detail = f"koan-ref {show(ref)}" + (f": {j.why}" if j.why else "")
        self.report.add(j.status, t.show(), detail)
        return j.status

    def test(
        self,
        path: Path,
        t: corpus.Test,
        types: dict,
        exe: tools.Executable | str,
        params=None,
    ):
        """Run one test and emit its report; differential judgement owns its runs."""
        if t.expect is not None:
            self.interpreter_only(path, t)
            return
        runs = ProcessRuns(self.koan_ref, path, t, exe)
        result = differential.evaluate(t, types.get(t.func), params, runs)
        self.report.add(result.judgement.status, t.show(), result.detail)


def messages(a, b) -> str:
    """The first message of each tool, for a failed check."""
    out = ""
    for tool, v in (("monk", a), ("koan-ref", b)):
        if isinstance(v, Verdict) and v.message:
            out += f"\n{'':<10}{tool}: {v.message}"
    return out
