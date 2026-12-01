"""What the example programs share: their arguments, the files they write,
and their messages, as funk's examples have them with Rust's standard
library: `str::parse` of a `u64`, `fs::create_dir_all`, `fs::write`,
`fs::read_to_string`, `fs::read_dir` and `Path::join`.
"""

from std.os import listdir
from std.sys import exit

from monk_ir.text.parse import utf8_valid_up_to

from monk.args import raw_args
from monk.streams import read_file, stderr
from monk_sys.libc import (
    EEXIST,
    O_CLOEXEC,
    O_CREAT,
    O_RDONLY,
    O_TRUNC,
    O_WRONLY,
    close,
    mkdir,
    open_path,
    os_error,
    stat_mode,
    write_all,
)

comptime ENOENT = 2
comptime O_DIRECTORY = 0o200000
comptime S_IFMT = 0o170000
comptime S_IFDIR = 0o040000


def args() -> List[String]:
    """The program's arguments after its name."""
    var out = List[String]()
    for a in raw_args():
        out.append(String(from_utf8_lossy=a))
    return out^


def fail(program: String, message: String):
    """Writes `PROGRAM: MESSAGE` to standard error and exits with 1, as
    funk's examples end on an error."""
    say(String(program, ": ", message))
    exit(1)


def say(line: String):
    """Writes `line` and a newline to standard error, as `eprintln!`."""
    var err = stderr()
    _ = err.write(String(line, "\n"))


def parse_u64(s: String) -> Optional[UInt64]:
    """`s` as a `u64`, as Rust's `str::parse` reads one: an optional
    `+` and then decimal digits, at most `u64::MAX`."""
    var bytes = s.as_bytes()
    var start = 0
    if len(bytes) > 0 and bytes[0] == Byte(ord("+")):
        start = 1
    if start == len(bytes):
        return None
    var n: UInt64 = 0
    for i in range(start, len(bytes)):
        var b = bytes[i]
        if b < Byte(ord("0")) or b > Byte(ord("9")):
            return None
        var d = UInt64(b - Byte(ord("0")))
        if n > (UInt64.max - d) // 10:
            return None
        n = n * 10 + d
    return n


def join(dir: String, name: String) -> String:
    """`dir` joined with the relative path `name`, as `Path::join`."""
    if dir.byte_length() == 0 or dir.endswith("/"):
        return dir + name
    return String(dir, "/", name)


def parent(path: String) -> Optional[String]:
    """`path` without its last component, as `Path::parent`: none for
    the root."""
    var s = String(path.rstrip("/"))
    if s.byte_length() == 0:
        return None if path.startswith("/") else Optional(String(""))
    guard case .Some(cut) = s.rfind("/") else:
        return String("")
    var head = String(String(s[byte=0:cut]).rstrip("/"))
    if head.byte_length() == 0:
        return String("/")
    return head^


def is_dir(path: String) -> Bool:
    """Whether `path` is a directory, after symbolic links."""
    var mode = 0
    return stat_mode(path, mode) == 0 and mode & S_IFMT == S_IFDIR


def create_dir_all(path: String) raises:
    """Creates `path` and its missing parents, as `fs::create_dir_all`.
    Raises the text of the error."""
    if path.byte_length() == 0:
        return
    var e = mkdir(path, 0o777)
    if e == 0 or (e != ENOENT and is_dir(path)):
        return
    if e != ENOENT:
        raise Error(os_error(e))
    var up = parent(path)
    if not up:
        raise Error("failed to create whole tree")
    create_dir_all(up.value())
    e = mkdir(path, 0o777)
    if e != 0 and not is_dir(path):
        raise Error(os_error(e))


def make_dir(path: String) raises:
    """`create_dir_all`, with funk's message on an error."""
    try:
        create_dir_all(path)
    except e:
        raise Error(String("cannot create ", path, ": ", e))


def write_file(path: String, data: Span[Byte, _]) raises:
    """Writes `data` to the file `path`, as `fs::write`, with funk's
    message on an error."""
    var fd = open_path(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0o666)
    if fd < 0:
        raise Error(String("cannot write ", path, ": ", os_error(-fd)))
    var e = write_all(fd, data)
    close(fd)
    if e != 0:
        raise Error(String("cannot write ", path, ": ", os_error(e)))


def read_text(path: String) raises -> String:
    """The text of the file `path`, as `fs::read_to_string`, with funk's
    message on an error."""
    var bytes: List[Byte]
    try:
        bytes = read_file(path)
    except e:
        raise Error(String("cannot read ", path, ": ", e))
    if utf8_valid_up_to(bytes) != len(bytes):
        raise Error(
            String("cannot read ", path, ": stream did not contain valid UTF-8")
        )
    return String(from_utf8_lossy=bytes)


def read_dir(dir: String) raises -> List[String]:
    """The paths of the entries of `dir`, as `fs::read_dir` gives them,
    with funk's message on an error."""
    var fd = open_path(dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC)
    if fd < 0:
        raise Error(String("cannot read ", dir, ": ", os_error(-fd)))
    close(fd)
    var out = List[String]()
    for name in listdir(dir):
        out.append(join(dir, name))
    return out^


def file_name(path: String) -> String:
    """The last component of `path`."""
    if case .Some(cut) = path.rfind("/"):
        return String(path[byte = cut + 1 :])
    return path


def has_extension(path: String, ext: String) -> Bool:
    """Whether `path`'s extension is `ext`, as `Path::extension`
    reads it: the text after the last dot of the file name, when the dot
    is not its first character."""
    var name = file_name(path)
    guard case .Some(dot) = name.rfind(".") else:
        return False
    return dot > 0 and String(name[byte = dot + 1 :]) == ext
