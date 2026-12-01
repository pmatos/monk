"""The two operations on paths that a build needs, as Rust's `Path` does
them on Unix for funk: the directory of a path, and a path joined to a
name. Paths are strings; monk reads its command line as UTF-8.
"""

comptime SLASH: Byte = 47
"""The byte `/`."""

comptime DOT: Byte = 46
"""The byte `.`."""


def parent_or_dot(path: String) -> String:
    """The directory of `path`, as Rust's `Path::parent` gives it, or `.`
    when it has none or an empty one: `out/add` gives `out`, `/add` gives
    `/`, and `add`, `..` and `/` give `.`. As in Rust, a `.` after the
    start and repeated or trailing slashes are no components, so `a/./b`
    and `a//b/` give `a`."""
    var b = path.as_bytes()
    var n = len(b)
    var ends = List[Int]()
    var i = 0
    if n > 0 and b[0] == SLASH:
        ends.append(1)
        i = 1
    elif n > 0 and b[0] == DOT and (n == 1 or b[1] == SLASH):
        ends.append(1)
        i = 1
    while i < n:
        if b[i] == SLASH:
            i += 1
            continue
        var start = i
        while i < n and b[i] != SLASH:
            i += 1
        if i - start == 1 and b[start] == DOT:
            continue
        ends.append(i)
    if len(ends) < 2:
        return "."
    return String(path[byte = 0 : ends[len(ends) - 2]])


def join(base: String, name: String) -> String:
    """`name` in the directory `base`, as Rust's `Path::join` gives it: an
    absolute `name` stands alone, and a slash goes between the two unless
    `base` is empty or ends with one."""
    if name.startswith("/") or base == "":
        return name
    if base.endswith("/"):
        return String(base, name)
    return String(base, "/", name)
