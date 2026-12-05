"""The differential harness of pmatos/funk#13
(docs/decisions/testing-and-harness.md#the-harness-program): it runs the corpus
of `tests/koan/` on `koan-ref` and as native code from `monk build`.

Usage: main.py --monk MONK --koan-ref KOAN_REF --generated DIR CORPUS

It checks that `monk verify` and `koan-ref validate` accept every module of
the corpus and every module in DIR, which holds what monk printed (the
`koan_texts` example): the corpus's texts and the generator's modules. It
checks that they reject every must-reject text with the same verdict. Then
it runs each test of the corpus, and reports each check as passed, failed
or invalid. It exits with 0 when every check passed, 1 when one failed or
was invalid, and 2 on a usage error or a tool it cannot run.
`scripts/check-harness.sh` builds the tools and runs it.
"""

import argparse
import sys
import tempfile
from pathlib import Path

import corpus
import world_mutations
from checks import Harness
from refine import FAILED
from report import Report


def arguments(argv: list[str]) -> argparse.Namespace:
    p = argparse.ArgumentParser(prog="harness", description=__doc__.split("\n")[0])
    p.add_argument("--monk", required=True, help="the monk executable")
    p.add_argument(
        "--world-builder",
        help="the test build of the native backend for scripted worlds",
    )
    p.add_argument(
        "--world-mutations",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="with --world-builder, also build the planted world errors",
    )
    p.add_argument("--koan-ref", required=True, help="the koan-ref executable")
    p.add_argument(
        "--generated",
        required=True,
        type=Path,
        help="a directory of .koan modules that monk printed",
    )
    p.add_argument("corpus", type=Path, help="the corpus, tests/koan")
    return p.parse_args(argv)


def check(args: argparse.Namespace, work: Path, report: Report):
    c = corpus.load(args.corpus)
    for e in c.errors:
        report.add(FAILED, "corpus format", e)
    h = Harness(args.monk, args.koan_ref, work, report, args.world_builder)
    accepted = {m.name: h.accepted(m.name, m.path) for m in c.modules}
    for name, path in c.inputs:
        h.accepted(name, path)
    generated = sorted(args.generated.glob("*.koan"))
    if not generated:
        report.add(FAILED, "generated modules", f"{args.generated} holds none")
    passed = sum(h.accepted(f"generated/{p.name}", p, quiet=True) for p in generated)
    made = sum(p.name.startswith("generated-") for p in generated)
    report.note(
        f"monk verify and koan-ref validate accept {passed} of the"
        f" {len(generated)} modules that monk printed: {made} from its"
        f" generator and {len(generated) - made} from the corpus"
    )
    for i, r in enumerate(c.rejects):
        h.rejected(r, i)
    for m in c.modules:
        h.tests(m, accepted[m.name])
    if args.world_builder and args.world_mutations:
        world_mutations.check(
            args.koan_ref, args.world_builder, c.modules, work, report
        )


def main(argv: list[str]) -> int:
    args = arguments(argv)
    # Values of wide types have many digits.
    sys.set_int_max_str_digits(0)
    report = Report(sys.stdout)
    with tempfile.TemporaryDirectory(prefix="koan-harness.") as work:
        try:
            check(args, Path(work), report)
        except OSError as e:
            print(f"harness: {e}", file=sys.stderr)
            return 2
    print(report.summary())
    return 0 if report.ok() else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
