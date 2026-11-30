"""The command line of monk: the usage text and how the arguments read.

A port of `parse_args` of funk's driver (#1).
"""

comptime VERSION = "0.1.0"
"""The version of monk, as funk's was 0.1.0 when it froze."""

comptime USAGE = """usage: monk fmt [--check | --write] [--json] FILE...
       monk verify [--json] FILE...
       monk build [--json] -o OUTPUT FILE
       monk asm [--json] FILE

  fmt      Parse each FILE and print it in canonical form. fmt does not
           validate: a module that parses has a canonical form.
             --check  print the name of each FILE that is not canonical
             --write  rewrite each FILE that is not canonical in place
  verify   Parse and validate each FILE. Print nothing when all are valid.
  build    Parse, validate and compile FILE for x86-64 Linux. Write the
           object file OUTPUT.o and the executable OUTPUT, which runs one
           function: OUTPUT @FUNCTION ARG... prints {\"values\":[...]}.
             -o OUTPUT  the executable to write
  asm      Parse, validate and lower FILE for x86-64 Linux, and print the
           assembly of its functions. With --json, the report holds it
           as \"text\".

  --json   Report one JSON object per FILE on stdout, with its verdict
           (accepted, parse-error, validation-error, unsupported,
           tool-error or io-error) and its diagnostics.
  FILE     A path, or - for standard input, at most once.
  -h, --help     Print this help.
  -V, --version  Print monk's version.

Exit status: 0 when every FILE is accepted (and, with --check, canonical,
or with build or asm, lowered), 1 when one is rejected, not canonical or
unsupported, 2 on a usage, I/O, assembler or linker error."""
"""The help that `monk --help` prints, and that follows a usage error."""


__enum FmtMode:
    """What `monk fmt` does with a text that parses."""

    case plain
    case check
    case write


@fieldwise_init
struct Args(Copyable, Movable):
    """A command and its arguments."""

    var command: String
    var mode: FmtMode
    var json: Bool
    var output: Optional[String]
    var files: List[String]


__union Request:
    """What the command line asks for."""

    case help()
    case version()
    case run(Args)
    case usage(String)


def is_fmt_mode(mode: FmtMode, want: FmtMode) -> Bool:
    """Whether `mode` is `want`."""
    match mode:
        case .plain:
            match want:
                case .plain:
                    return True
                case _:
                    return False
        case .check:
            match want:
                case .check:
                    return True
                case _:
                    return False
        case .write:
            match want:
                case .write:
                    return True
                case _:
                    return False


def flags(args: List[String]) -> List[String]:
    """The arguments before `--` that may be flags: every one but the value
    of `build`'s `-o`, which is a path even when it reads as a flag."""
    var build = len(args) > 0 and args[0] == "build"
    var out = List[String]()
    var i = 0
    while i < len(args):
        var a = args[i]
        if a == "--":
            break
        if a == "-o" and build:
            i += 2
            continue
        out.append(a)
        i += 1
    return out^


def parse_args(args: List[String]) -> Request:
    """What `args`, the arguments after the program's name, ask for."""
    var fl = flags(args)
    if (len(args) > 0 and args[0] == "help") or "-h" in fl or "--help" in fl:
        return Request.help()
    if "-V" in fl or "--version" in fl:
        return Request.version()
    if len(args) == 0:
        return Request.usage("missing command")
    var command = args[0]
    if command not in ["fmt", "verify", "build", "asm"]:
        return Request.usage(String("unknown command ", command))
    var a = Args(command, FmtMode.plain, False, None, [])
    var options = True
    var i = 1
    while i < len(args):
        var arg = args[i]
        i += 1
        if options and arg == "--":
            options = False
        elif options and arg == "--json":
            a.json = True
        elif options and arg == "-o" and command == "build":
            if i >= len(args):
                return Request.usage("-o needs the path of the executable")
            if a.output:
                return Request.usage("-o may be given once")
            a.output = args[i]
            i += 1
        elif (
            options
            and command == "fmt"
            and (arg == "--check" or arg == "--write")
        ):
            var check = arg == "--check"
            var other = FmtMode.write if check else FmtMode.check
            if is_fmt_mode(a.mode, other):
                return Request.usage("--check and --write exclude each other")
            a.mode = FmtMode.check if check else FmtMode.write
        elif options and arg.startswith("--"):
            return Request.usage(String("unknown option ", arg))
        else:
            a.files.append(arg)
    if len(a.files) == 0:
        return Request.usage("no FILE given; use - for standard input")
    if (command == "build" or command == "asm") and len(a.files) > 1:
        return Request.usage(String(command, " takes one FILE"))
    if command == "build" and not a.output:
        return Request.usage("build needs -o OUTPUT, the executable to write")
    if is_fmt_mode(a.mode, FmtMode.write) and "-" in a.files:
        return Request.usage("--write cannot rewrite standard input")
    if a.files.count("-") > 1:
        return Request.usage(
            "- may be given once: standard input can be read only once"
        )
    return Request.run(a^)
