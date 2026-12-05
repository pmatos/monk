"""Process adapter for the judgement module's decoded tool runs.

Timeouts, native-only resource limits and JSON checks remain in `tools`.
This adapter owns command spelling, file/function selection and fuel.
Every run of koan-ref uses the case's scripted world, empty by default,
so that it reports the end of each return (docs/decisions/koan-ref-run-end.md), and every
native run is given `--memory`, so that it reports the module's globals
(docs/decisions/x86-64-backend-executable.md#reporting-memory).
"""

import os
from collections.abc import Iterator
from contextlib import contextmanager
from pathlib import Path
from tempfile import NamedTemporaryFile

import tools
from corpus import Test
from differential import Runs
from world_native import WorldExecutable


@contextmanager
def world_file(script: str) -> Iterator[str]:
    """The CLI reads a UTF-8 script from a path on every invocation."""
    if not script:
        yield os.devnull
        return
    with NamedTemporaryFile(mode="w", encoding="utf-8") as file:
        file.write(script)
        file.flush()
        yield file.name


class ProcessRuns(Runs):
    def __init__(
        self,
        koan_ref: str,
        path: Path,
        test: Test,
        exe: tools.Executable | WorldExecutable | str,
        bits: int | None = None,
    ):
        self.koan_ref = koan_ref
        self.path = path
        self.test = test
        self.exe = exe
        self.bits = bits
        self.unavailable = exe if isinstance(exe, str) else None

    def _reference(self, args: tuple[str, ...], *options: str) -> tools.Ran:
        with world_file(self.test.world) as world:
            return tools.run(
                [
                    self.koan_ref,
                    "run",
                    "--fuel",
                    str(self.test.fuel),
                    *self.test.work_item_options(),
                    *options,
                    "--world",
                    world,
                    "--",
                    str(self.path),
                    self.test.func,
                    *args,
                ]
            )

    def exhaustive(self, args: tuple[str, ...], nans: tuple[str, ...] | None = None):
        budget = [] if self.bits is None else ["--choice-bits", str(self.bits)]
        if nans is not None:
            budget += ["--nans", ",".join(nans)]
        ran = self._reference(args, "--exhaustive", *budget)
        return tools.outcomes(ran, world=True)

    def scripted(self, args: tuple[str, ...], choices: tuple[str, ...] | None):
        options = [] if choices is None else ["--choices", ",".join(choices)]
        return tools.path(self._reference(args, *options), world=True)

    def sampled(self, args: tuple[str, ...], seed: int):
        return tools.path(self._reference(args, "--seed", str(seed)), world=True)

    def native(self, args: tuple[str, ...]):
        if isinstance(self.exe, WorldExecutable):
            return self.exe.native(self.test.func, args)
        ran = tools.run_native([str(self.exe.path), "--memory", self.test.func, *args])
        return tools.native_values(ran, memory=True, executable=self.exe)
