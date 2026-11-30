"""Assertions on lists of diagnostics, which funk's tests make with
`assert_eq!` on a `Vec<Diagnostic>`."""

from std.testing import assert_true

from monk_ir.verify.diagnostic import Diagnostic


def shown(ds: List[Diagnostic]) -> String:
    """Each diagnostic of `ds` on a line of its own."""
    var out = String()
    for d in ds:
        out += String(d, "\n")
    return out^


def assert_no_diagnostics(ds: List[Diagnostic], context: String) raises:
    """Asserts that `ds` is empty."""
    assert_true(len(ds) == 0, String(context, ":\n", shown(ds)))


def assert_diagnostics(
    ds: List[Diagnostic], want: List[Diagnostic], context: String
) raises:
    """Asserts that `ds` is `want`, field by field and in order."""
    var same = len(ds) == len(want)
    if same:
        for i in range(len(ds)):
            if ds[i] != want[i]:
                same = False
    assert_true(
        same, String(context, "\ngot:\n", shown(ds), "want:\n", shown(want))
    )
