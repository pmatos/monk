"""Builds a scripted native test from the normal validated module and entry.

Usage: koan_world_build SOURCE OUTPUT [OBSERVER.o [--provenance]]. The
optional observer links only into OUTPUT. OUTPUT.o contains just the Koan
module. `--provenance` makes the module report each pointer's identity to the
observer. The builder writes the same JSON report and uses the same exit
statuses as monk build.
"""

from std.sys import exit

from monk.build import build_file
from monk.cli import FmtMode
from monk.driver import exit_status
from monk_ir.dialects.in_tree import in_tree

from files import args, fail


def run(argv: List[String]) raises -> Int:
    var provenance = len(argv) == 4 and argv[3] == "--provenance"
    if len(argv) != 2 and len(argv) != 3 and not provenance:
        raise Error(
            "usage: koan_world_build SOURCE OUTPUT [OBSERVER.o [--provenance]]"
        )
    var observer: Optional[String] = None
    if len(argv) >= 3:
        observer = argv[2]
    var report = build_file(
        argv[0], argv[1], in_tree(), True, observer, provenance
    )
    print(report.json())
    return exit_status(report.verdict, FmtMode.plain, False)


def main():
    try:
        exit(run(args()))
    except e:
        fail("koan_world_build", String(e))
