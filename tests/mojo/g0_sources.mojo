"""The sources that G0's source check reads: every module of `src/` but the
dialects, the module generator and the files of the modules that a source
compiles only for its unit tests. The port of funk's
`crates/funk-ir/tests/g0_scan/sources.rs`. funk's crate `funk-ir` is the
package `src/monk_ir` in monk: of the Mojo files under `src/`, only those of
that package are read, and its dialects and generator are left out as funk's
are. The Rust rules stay as funk has them, for a tree of Rust."""

from std.os import listdir
from std.os.path import isdir

from g0_scan import TestMod, test_modules, tokens


def names_ops(rel: String) -> Bool:
    """Whether the module at `rel` defines a dialect's ops or builds core
    modules for the property tests, so it may name the core dialect's
    ops."""
    return (
        rel.startswith("src/dialects/")
        or rel == "src/generate.rs"
        or rel.startswith("src/generate/")
        or rel.startswith("src/monk_ir/dialects/")
        or rel == "src/monk_ir/generate.mojo"
        or rel.startswith("src/monk_ir/generate/")
    )


def outside_the_ir(rel: String) -> Bool:
    """Whether the Mojo file at `rel` belongs to a package other than
    `monk_ir`, such as the driver `monk`, as funk's driver is a crate of
    its own."""
    return rel.endswith(".mojo") and not rel.startswith("src/monk_ir/")


def normal(path: String) -> String:
    """`path`, without its `.` and `..` parts."""
    var parts = List[String]()
    for part in path.split("/"):
        if part == "" or part == ".":
            continue
        if part == "..":
            if len(parts) > 0:
                _ = parts.pop()
            continue
        parts.append(String(part))
    return String("/").join(parts)


def test_module_files(rel: String, m: TestMod) -> List[String]:
    """The files of a test module of the source at `rel`: its file, and the
    directory, ending in `/`, of the modules that it declares in turn."""
    var dir = String()
    var file = rel
    var slash = rel.rfind("/")
    if slash:
        dir = String(rel[byte = : slash.value()])
        file = String(rel[byte = slash.value() + 1 :])
    var path: String
    if m.path:
        # A `#[path]` is relative to the directory of the source.
        path = normal(String(dir, "/", m.path.value()))
    elif file == "lib.rs" or file == "main.rs" or file == "mod.rs":
        path = String(dir, "/", m.name, ".rs")
    else:
        path = String(dir, "/", file.removesuffix(".rs"), "/", m.name, ".rs")
    var below: String
    if path.endswith("/mod.rs"):
        below = String(path.removesuffix("/mod.rs"), "/")
    else:
        below = String(path.removesuffix(".rs"), "/")
    return [path, below]


def source_files(
    root: String, dir: String
) raises -> List[Tuple[String, String]]:
    """The Rust and Mojo files under `dir`, a directory relative to `root`,
    with their paths relative to `root` and their text."""
    var out = List[Tuple[String, String]]()
    var dirs: List[String] = [dir]
    while len(dirs) > 0:
        var d = dirs.pop()
        for name in listdir(String(root, "/", d)):
            var rel = String(d, "/", name)
            var full = String(root, "/", rel)
            if isdir(full):
                dirs.append(rel)
            elif rel.endswith(".rs") or rel.endswith(".mojo"):
                with open(full, "r") as f:
                    out.append((rel, f.read()))
    return out^


def is_test(tests: List[String], rel: String) -> Bool:
    """Whether `rel` is one of the files of the test modules `tests`, or
    under one of their directories."""
    for t in tests:
        if t.endswith("/"):
            if rel.startswith(t):
                return True
        elif rel == t:
            return True
    return False


def generic_sources(root: String) raises -> List[Tuple[String, String]]:
    """The modules of the tree at `root` whose code sees every op alike,
    with their text: all of `src/` but the dialects, which define ops, the
    module generator, which builds core modules for the property tests, and
    the files of each `#[cfg(test)]` module. A new module is checked unless
    it goes in one of those places."""
    var all = source_files(root, "src")
    var tests = List[String]()
    for f in all:
        if not f[0].endswith(".rs"):
            continue
        for m in test_modules(tokens(f[1])):
            tests.extend(test_module_files(f[0], m))
    var names = List[String]()
    for f in all:
        if (
            not names_ops(f[0])
            and not outside_the_ir(f[0])
            and not is_test(tests, f[0])
        ):
            names.append(f[0])
    sort(names)
    var out = List[Tuple[String, String]]()
    for n in names:
        for f in all:
            if f[0] == n:
                out.append((f[0], f[1]))
                break
    return out^
