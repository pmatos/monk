"""`monk fmt --write` replaces a file all at once, keeps its permissions,
and touches nothing else (`docs/decisions/rust-ir-and-tools-monk.md#monk-fmt`).
The port of funk's `crates/funk/tests/fmt_write.rs`.
"""

from std.os import listdir
from std.testing import TestSuite, assert_equal, assert_true

from monk_run import (
    SEVEN,
    dir,
    monk,
    monk_bin,
    quote,
    read_text,
    shell,
    write_file,
)
from monk_sys.libc import run_shell


def messy() -> String:
    """SEVEN with a tab before `ret`, so it is not canonical."""
    return String(SEVEN).replace("  ret", "\tret")


def mode(path: String) raises -> String:
    """The permissions of `path`, itself and not what a link points to, in
    octal."""
    var out = String(path, ".mode")
    shell(String("stat -c %a ", quote(path), " > ", quote(out)))
    var m = String(read_text(out).rstrip())
    shell(String("rm -f ", quote(out)))
    return m^


def chmod(path: String, m: String) raises:
    """Gives `path` the permissions `m`, in octal."""
    shell(String("chmod ", m, " ", quote(path)))


def names(d: String) raises -> List[String]:
    """The names in a directory, sorted."""
    var out = listdir(d)
    sort(out)
    return out^


def writes_anyway(path: String) -> Bool:
    """Whether this process may write `path` despite its permissions, as
    root may."""
    return run_shell(String("test -w ", quote(path))) == 0


def test_fmt_write_keeps_the_file_permissions() raises:
    var d = dir("write-perms")
    var path = String(d, "/perms.koan")
    write_file(path, messy())
    chmod(path, "640")
    var out = monk(["fmt", "--write", path])
    assert_equal(out.status, 0, out.stderr)
    assert_equal(read_text(path), SEVEN)
    assert_equal(mode(path), "640")
    assert_equal(names(d), ["perms.koan"])


def test_fmt_write_leaves_files_and_links_at_temporary_names_alone() raises:
    var d = dir("write-temps")
    var path = String(d, "/s.koan")
    write_file(path, messy())
    var victim = String(d, "/victim.txt")
    write_file(victim, "victim\n")
    chmod(victim, "600")
    shell(
        String("ln -s victim.txt ", quote(String(d, "/.s.koan.monk-fmt.0.tmp")))
    )
    shell(String("ln -s victim.txt ", quote(String(d, "/s.koan.monk-fmt.tmp"))))
    var precious = String(d, "/.s.koan.monk-fmt.1.tmp")
    write_file(precious, "precious\n")
    chmod(precious, "444")
    var before = names(d)
    var out = monk(["fmt", "--write", path])
    assert_equal(out.status, 0, out.stderr)
    assert_equal(
        run_shell(
            String("test -f ", quote(path), " && ! test -L ", quote(path))
        ),
        0,
    )
    assert_equal(read_text(path), SEVEN)
    assert_equal(read_text(victim), "victim\n")
    assert_equal(mode(victim), "600")
    assert_equal(read_text(precious), "precious\n")
    assert_equal(names(d), before)


def test_fmt_write_refuses_a_file_it_may_not_write() raises:
    var d = dir("write-readonly")
    var path = String(d, "/ro.koan")
    write_file(path, messy())
    chmod(path, "444")
    if writes_anyway(path):
        return
    var out = monk(["fmt", "--write", "--json", path])
    assert_equal(out.status, 2)
    var json = out.stdout
    assert_true(
        json.startswith(
            String(
                '{"file":"',
                path,
                (
                    '","verdict":"io-error","diagnostics":[{"kind":"io-error","message":"cannot'
                    " write "
                ),
                path,
                ": ",
            )
        ),
        json,
    )
    assert_true(json.endswith('"canonical":false}\n'), json)
    assert_equal(read_text(path), messy())
    assert_equal(names(d), ["ro.koan"])


def test_fmt_write_in_a_read_only_directory_is_an_io_error() raises:
    var d = dir("write-rodir")
    var path = String(d, "/a.koan")
    write_file(path, messy())
    chmod(d, "555")
    if (
        run_shell(String("touch ", quote(String(d, "/probe")), " 2>/dev/null"))
        == 0
    ):
        chmod(d, "755")
        return
    var out = monk(["fmt", "--write", path])
    chmod(d, "755")
    assert_equal(out.status, 2)
    var err = out.stderr
    assert_true(": error: cannot write " in err, err)
    assert_equal(len(err.splitlines()), 1, err)
    assert_equal(read_text(path), messy())


def test_concurrent_fmt_write_runs_all_succeed() raises:
    var d = dir("write-concurrent")
    var path = String(d, "/big.koan")
    var big = String()
    for i in range(3000):
        big += String(
            "func @f",
            i,
            "() -> i32 {\n^e:\n  %c: i32 = const ",
            i,
            " @0\n\tret %c @0\n}\n\n",
        )
    big += "locs {\n  @0 = unknown\n}\n"
    write_file(path, big)
    var runs = String()
    for k in range(6):
        var status = quote(String(d, "/../concurrent-", k, ".status"))
        var err = quote(String(d, "/../concurrent-", k, ".err"))
        runs += String(
            "(",
            quote(monk_bin()),
            " fmt --write ",
            quote(path),
            " 2>",
            err,
            "; echo $? > ",
            status,
            ") & ",
        )
    shell(String(runs, "wait"))
    for k in range(6):
        var status = read_text(String(d, "/../concurrent-", k, ".status"))
        var err = read_text(String(d, "/../concurrent-", k, ".err"))
        assert_equal(status, "0\n", err)
    assert_equal(read_text(path), big.replace("\tret", "  ret"))
    assert_equal(names(d), ["big.koan"])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
