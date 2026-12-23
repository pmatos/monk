"""What the explorer asks of `monk` and `koan-ref`, as JSON-ready values."""

import tempfile
from contextlib import contextmanager
from pathlib import Path

import corpus
import differential
import sets
import tools
from execution import ProcessRuns

MODULE = "module.koan"
ACCEPTED = tools.ACCEPTED
SKIPPED = "skipped"


class Runs(ProcessRuns):
    """The harness's process adapter, which also records every native run."""

    def __init__(self, *args):
        super().__init__(*args)
        self.native_runs = []

    def native(self, args: tuple[str, ...]):
        result = super().native(args)
        self.native_runs.append({"args": list(args), "result": _values(result)})
        return result


def _values(result):
    if isinstance(result, str):
        return {"error": result}
    return {"values": list(result)}


def outcome(o) -> dict:
    return {
        "kind": o.kind,
        "values": list(o.values),
        "shown": o.show(),
    }


def encode_run(result) -> dict:
    """A decoded `koan-ref run` result."""
    if isinstance(result, str):
        return {"kind": "error", "message": result}
    if isinstance(result, sets.BudgetExceeded):
        return {"kind": "budget", "budget": result.budget}
    if isinstance(result, sets.Outcomes):
        found = [outcome(o) for o in result.outcomes]
        return {
            "kind": "outcomes",
            "choices": result.choices,
            "outcomes": found,
            "complete": result.complete,
        }
    drawn = None if result.sequence is None else list(result.sequence)
    return {
        "kind": "path",
        "outcome": outcome(result.outcome),
        "choices": result.choices,
        "sequence": drawn,
    }


@contextmanager
def workspace(text: str):
    """A private directory that holds `text` as the module to work on."""
    with tempfile.TemporaryDirectory(prefix="koan-explorer-") as d:
        root = Path(d)
        with open(root / MODULE, "wb") as module:
            module.write(text.encode("utf-8"))
        yield root


def report(cmd: list[str]) -> tuple[tools.Ran, dict]:
    """What a tool's one JSON line says, or a report of why there is none."""
    ran = tools.run(cmd)
    obj = tools.one_json_line(ran.stdout)
    if obj is None or "verdict" not in obj:
        why = tools.no_report(ran)
        return ran, {"verdict": "tool-error", "message": why, "diagnostics": []}
    obj.pop("file", None)
    obj.setdefault("diagnostics", [])
    return ran, obj


def agreement(monk_ran: tools.Ran, lean_ran: tools.Ran) -> dict:
    """Whether the two validators give one verdict, and for a parse error one
    position, as the harness requires of a must-reject text."""
    monk, lean = tools.verdict(monk_ran), tools.verdict(lean_ran)
    if isinstance(monk, str) or isinstance(lean, str):
        why = "; ".join(
            f"{tool} {v}"
            for tool, v in (("monk verify", monk), ("koan-ref validate", lean))
            if isinstance(v, str)
        )
        return {"agree": None, "why": why}
    if monk.agrees(lean):
        return {"agree": True, "why": ""}
    why = f"monk verify gives {monk.show()}, and koan-ref validate gives {lean.show()}"
    return {"agree": False, "why": why}


def functions(canonical: str) -> list[dict]:
    return [
        {"name": name, "params": params}
        for name, params in corpus.param_types(canonical).items()
    ]


def _test(req: dict) -> corpus.Test:
    return corpus.Test("editor", req["func"], tuple(req["args"]), req["fuel"])


def _unavailable(detail: str) -> dict:
    return {"status": "unavailable", "detail": detail, "native": []}


class Toolchain:
    def __init__(self, monk: str, koan_ref: str):
        self.monk = monk
        self.koan_ref = koan_ref

    def analyze(self, text: str) -> dict:
        """Everything that needs no choice of function."""
        with workspace(text) as root:
            path = str(root / MODULE)
            _, fmt = report([self.monk, "fmt", "--json", path])
            monk_ran, monk = report([self.monk, "verify", "--json", path])
            lean_ran, lean = report([self.koan_ref, "validate", path])
            canonical = fmt.get("text") if fmt["verdict"] == ACCEPTED else None
            return {
                "format": fmt,
                "monk": monk,
                "lean": lean,
                "agreement": agreement(monk_ran, lean_ran),
                "roundTrip": self._round_trip(root, canonical),
                "assembly": self._assembly(path, monk),
                "functions": [] if canonical is None else functions(canonical),
            }

    def _round_trip(self, root: Path, canonical: str | None) -> dict:
        if canonical is None:
            return {"status": SKIPPED, "why": "the module does not parse"}
        printed = root / "printed.koan"
        printed.write_bytes(canonical.encode("utf-8"))
        ran = tools.run([self.koan_ref, "fmt", str(printed)])
        if ran.status != 0:
            return {"status": "rejected", "why": tools.failure(ran)}
        if ran.stdout != canonical:
            return {
                "status": "differs",
                "why": "koan-ref does not reprint monk's text byte for byte",
                "monk": canonical,
                "lean": ran.stdout,
            }
        return {"status": "same", "why": ""}

    def _assembly(self, path: str, monk: dict) -> dict:
        if monk["verdict"] != ACCEPTED:
            return {"verdict": SKIPPED}
        return report([self.monk, "asm", "--json", path])[1]

    def _rejection(self, path: str) -> str | None:
        got = tools.verdict(tools.run([self.koan_ref, "validate", path]))
        if isinstance(got, str):
            return f"koan-ref validate {got}"
        if got.verdict != ACCEPTED:
            return f"koan-ref runs only valid modules, and this one gives {got.show()}"
        return None

    def run(self, text: str, req: dict) -> dict:
        """One `koan-ref run`, in the mode that `req` names."""
        with workspace(text) as root:
            path = root / MODULE
            why = self._rejection(str(path))
            if why is not None:
                return {"kind": "error", "message": why}
            test = _test(req)
            runs = Runs(self.koan_ref, path, test, "not built", req.get("bits"))
            mode = req["mode"]
            if mode == "exhaustive":
                # As the harness runs it first (`differential.evaluate`):
                # with `--nans` and no NaNs given, so that each NaN choice
                # tries the positive quiet NaN alone and the list may be a
                # part of the set (ADR-2026-11-16-1630).
                return encode_run(runs.exhaustive(test.args, ()))
            if mode == "seed":
                return encode_run(runs.sampled(test.args, req["seed"]))
            return encode_run(runs.scripted(test.args, tuple(req["choices"])))

    def compare(self, text: str, req: dict) -> dict:
        """Builds the module, runs the function as native code, and has the
        harness judge whether the result refines `koan-ref`'s."""
        with workspace(text) as root:
            path = root / MODULE
            why = self._rejection(str(path))
            if why is not None:
                return _unavailable(why)
            _, fmt = report([self.monk, "fmt", "--json", str(path)])
            canonical = fmt.get("text", "")
            exe = tools.build(self.monk, path, root / "exe")
            if isinstance(exe, str):
                return _unavailable(exe)
            test = _test(req)
            runs = Runs(self.koan_ref, path, test, exe, req.get("bits"))
            found = differential.evaluate(
                test,
                corpus.result_types(canonical).get(test.func),
                corpus.param_types(canonical).get(test.func),
                runs,
            )
            if found.reference_failure is not None:
                return _unavailable(f"koan-ref {found.reference_failure}")
            return {
                "status": found.judgement.status,
                "detail": found.detail,
                "native": runs.native_runs,
            }
