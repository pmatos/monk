"""Build and run an external-call test with the normal validated native backend."""

from dataclasses import dataclass
from pathlib import Path

import koantext
import tools
import volatile_native
import world_observations
import world_plan
import world_stubs
import world_symbols
from native_symbols import Executable
from refine import Returned

HERE = Path(__file__).resolve().parent


class Stopped(str):
    """The native run stopped after observing this trace prefix."""

    def __new__(cls, message, trace):
        failure = super().__new__(cls, message)
        failure.trace = trace
        return failure


@dataclass
class WorldExecutable:
    executable: Executable
    report_path: Path
    script: str
    watch: volatile_native.Watch | None = None

    def native(self, func, args):
        # The judgement may re-run a case with different poison stand-ins.
        # Each run must produce its own complete evidence, including zero events.
        self.report_path.unlink(missing_ok=True)
        command = [str(self.executable.path), "--memory", func, *args]
        try:
            # A stopped run keeps its observed trace: its moves are not judged.
            ran = self.watch.run(command) if self.watch else tools.run_native(command)
            value = tools.native_values(ran, memory=True, executable=self.executable)
            stopped = ran.status is not None and ran.status < 0
            if stopped or ran.status == 3:
                report = (
                    self.report_path.read_text(encoding="ascii")
                    if self.report_path.exists()
                    else ""
                )
                trace, _ = world_observations.read(
                    report,
                    self.script,
                    stopped=stopped,
                    nocallback=ran.status == 3,
                    require_provenance=True,
                )
                return Stopped(value, trace)
            if not isinstance(value, Returned):
                return value
            trace, escaped = world_observations.read(
                self.report_path.read_text(encoding="ascii"),
                self.script,
                require_provenance=True,
            )
            if self.watch:
                trace = self.watch.apply(trace)
        except (ValueError, OSError) as exc:
            return f"invalid native world report: {exc}"
        return Returned(
            value, value.memory, self.executable, trace=trace, escaped=escaped
        )


def build(builder: str | None, source: Path, script: str, out: Path):
    """Build once per module/world pair in its own scratch directory."""
    if not builder:
        return "is not built: a scripted case requires the native world builder"
    try:
        why = world_stubs.unsupported(source.read_text(encoding="utf-8"))
    except (OSError, koantext.TextError) as exc:
        return f"is not built: {exc}"
    if why is not None:
        return f"is not built: {why}"
    out.mkdir(parents=True, exist_ok=True)
    stubs, plan, report = out / "stubs.c", out / "plan.c", out / "world.log"
    try:
        stubs.write_text(
            world_stubs.source(source.read_text(encoding="utf-8")), encoding="ascii"
        )
        plan.write_text(
            world_plan.source(script, report, source.read_text(encoding="utf-8")),
            encoding="ascii",
        )
    except (OSError, ValueError, koantext.TextError) as exc:
        return f"is not built: {exc}"
    obj = out / "world.o"
    command = [
        "gcc",
        "-std=gnu17",
        "-fPIC",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-I",
        str(HERE),
        "-r",
        # The observer's static helpers must not shadow module functions.
        "-Wl,--discard-all",
        str(stubs),
        str(plan),
        str(HERE / "world_observer.c"),
        str(HERE / "world_regions.c"),
        str(HERE / "world_provenance.c"),
        str(HERE / "world_provenance_calls.c"),
        str(HERE / "world_provenance_memory.c"),
        str(HERE / "world_shadow.c"),
        str(HERE / "world_offsets.c"),
        str(HERE / "world_volatile.c"),
        "-o",
        str(obj),
    ]
    ran = tools.run(command)
    if ran.status != 0:
        return f"is not built: C observer {tools.failure(ran)}"
    exe = out / "image"
    why = tools.build_failure(
        tools.run([builder, str(source), str(exe), str(obj), "--provenance"])
    )
    if why is not None:
        return f"is not built: native world builder gives {why}"
    image = world_symbols.WorldImage(exe)
    try:
        world_symbols.write(
            out / "world.log.regions", source.read_text(encoding="utf-8"), image
        )
    except (OSError, ValueError, koantext.TextError) as exc:
        return f"is not built: {exc}"
    try:
        watch = volatile_native.Watch.prepare(exe, out)
    except (OSError, ValueError) as exc:
        return f"is not built: {exc}"
    return WorldExecutable(image, report, script, watch)
