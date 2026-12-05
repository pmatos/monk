"""Run a scripted executable that has volatile sites under volatile_tracer.

The tracer is the parent of the native run, which therefore needs no ptrace
permission beyond Yama's default. It keeps the run's exit status, standard
streams, data limit and timeout. The observer's requests and the tracer's
evidence go to two files beside the build.
"""

import os
from dataclasses import dataclass
from pathlib import Path

import tools
from volatile_witness import requests, sites, visits, witnessed

HERE = Path(__file__).resolve().parent


@dataclass
class Watch:
    tracer: Path
    sites: Path
    evidence: Path
    requests: Path

    @classmethod
    def prepare(cls, executable: Path, out: Path):
        """None when the executable has no volatile site, else its watch.
        Raises ValueError when the sites or the tracer cannot be prepared."""
        listed = tools.run(["nm", "-n", "--", str(executable)])
        if listed.status != 0:
            raise ValueError(f"cannot read volatile sites: {tools.failure(listed)}")
        found = sites(listed.stdout.splitlines())
        if not found:
            return None
        watch = cls(
            out / "volatile_tracer",
            out / "volatile.sites",
            out / "volatile.evidence",
            out / "volatile.requests",
        )
        watch.sites.write_text("".join(s.line() for s in found), encoding="ascii")
        built = tools.run(
            [
                "gcc",
                "-std=gnu17",
                "-O2",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-o",
                str(watch.tracer),
                str(HERE / "volatile_tracer.c"),
            ]
        )
        if built.status != 0:
            raise ValueError(
                f"cannot build the volatile tracer: {tools.failure(built)}"
            )
        return watch

    def run(self, command):
        """Run `command` under the tracer, from fresh evidence files."""
        self.evidence.unlink(missing_ok=True)
        self.requests.unlink(missing_ok=True)
        path = str(self.requests)

        def child():
            # Only the forked child's environment names the requests file.
            tools.limit_data()
            os.putenv("MONK_VOLATILE_REQUESTS", path)

        return tools.run(
            [str(self.tracer), str(self.evidence), str(self.sites), "--", *command],
            child,
        )

    def apply(self, trace):
        """The trace with each volatile act as often as its moves ran."""
        moves = visits(self.evidence.read_text(encoding="ascii").splitlines())
        observed = (
            requests(self.requests.read_text(encoding="ascii").splitlines())
            if self.requests.exists()
            else []
        )
        return witnessed(trace, moves, observed)
