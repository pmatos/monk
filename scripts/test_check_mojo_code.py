"""Tests for scripts/check_mojo_code.py."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_mojo_code as c


def lines(problems: list[str]) -> list[int]:
    return [int(p.split(":")[1]) for p in problems]


class Blank(unittest.TestCase):
    def test_keeps_lines_and_columns(self):
        src = 'a = "x # y"  # z\n"""doc\nmore"""\nb\n'
        out = c.blank(src)
        self.assertEqual(len(out), len(src))
        self.assertEqual(out.count("\n"), src.count("\n"))
        self.assertEqual(out.split("\n")[0].strip(), "a =")
        self.assertEqual(out.split("\n")[3], "b")

    def test_escaped_quote_stays_in_the_string(self):
        self.assertEqual(c.blank('"a\\"b" c').strip(), "c")


class Placeholders(unittest.TestCase):
    def check(self, src: str, path: str = "src/monk/x.mojo") -> list[int]:
        return lines(c.placeholders(path, src))

    def test_abort_and_raise_with_todo(self):
        src = 'def f():\n    abort("TODO")\n\n\ndef g() raises:\n    raise Error("Not implemented yet")\n'
        self.assertEqual(self.check(src), [2, 6])

    def test_plain_raise_is_fine(self):
        self.assertEqual(self.check('def f() raises:\n    raise Error("bad")\n'), [])

    def test_todo_comment_outside_a_raise_is_fine(self):
        self.assertEqual(self.check("def f():\n    # TODO: tidy\n    g()\n"), [])

    def test_empty_bodies(self):
        src = (
            "def a():\n    pass\n\n"
            'def b():\n    """Doc."""\n    ...\n\n'
            "def c(x: Int) -> Int: ...\n\n"
            "def d(\n    x: Int,\n) -> Int:\n    pass\n\n"
            "def e():\n    if x:\n        pass\n    g()\n"
        )
        self.assertEqual(self.check(src), [1, 4, 8, 10])

    def test_trait_methods_may_be_bare(self):
        src = (
            "trait T:\n    def f(self):\n        ...\n\n"
            "    def g(self): ...\n\n\n"
            "def h():\n    ...\n"
        )
        self.assertEqual(self.check(src), [8])

    def test_debug_prints_only_in_src(self):
        src = 'def f():\n    print("x")\n    breakpoint()\n    s = "print(1)"\n'
        self.assertEqual(self.check(src), [2, 3])
        self.assertEqual(self.check(src, "tests/mojo/t.mojo"), [])


class Unsafe(unittest.TestCase):
    def test_words(self):
        src = (
            "var p = x.unsafe_ptr()\n"
            "var q: Pointer[Int, MutAnyOrigin]\n"
            "var r = rebind[Int](y)\n"
            "var a = alloc(Layout[Int](length=1))\n"
            "var u: UnsafePointer[Int]\n"
            "__mlir_op.foo()\n"
            "var s = MutUntrackedOrigin\n"
            "var fine = allocate_names()\n"
        )
        self.assertEqual(lines(c.unsafe("src/monk/x.mojo", src)), [1, 2, 3, 4, 5, 6, 7])

    def test_words_in_comments_and_strings_are_fine(self):
        src = '# unsafe_ptr\nvar s = "external_call"\n"""rebind"""\n'
        self.assertEqual(c.unsafe("src/monk/x.mojo", src), [])

    def test_libc_may_call_c_with_a_safe_comment(self):
        src = (
            "from std.ffi import external_call\n"
            "# Safe: plain integers.\n"
            'var n = external_call["dup", Int](x)\n'
            "# Why:\n"
            "# Safe: buf lives until the call returns.\n"
            'var m = external_call["read", Int](x, buf.unsafe_ptr())\n'
            'var k = external_call["close", Int](x)\n'
            "var p = rebind[Int](y)\n"
        )
        self.assertEqual(lines(c.unsafe(c.LIBC, src)), [7, 8])

    def test_libc_exemption_is_one_file(self):
        src = 'var n = external_call["dup", Int](x)\n'
        self.assertEqual(c.LIBC, "src/monk_sys/libc.mojo")
        self.assertEqual(lines(c.unsafe("src/monk/other.mojo", src)), [1])
        self.assertEqual(lines(c.unsafe("src/monk/libc.mojo", src)), [1])


class Repo(unittest.TestCase):
    def test_the_repository_passes(self):
        files = c.tracked()
        for name, check in c.CHECKS.items():
            with self.subTest(name):
                problems = []
                for f in files:
                    problems += check(f, Path(f).read_text(encoding="utf-8"))
                self.assertEqual(problems, [])


if __name__ == "__main__":
    unittest.main()
