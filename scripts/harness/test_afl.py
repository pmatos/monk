"""Tests of the AFL++ build's parts that build nothing (pmatos/monk#16): where
the cache is, what it reports missing, and a cache that already holds the
binaries."""

import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import afl


class AflTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def test_cache_from_the_environment(self):
        with mock.patch.dict(os.environ, {"MONK_AFL_CACHE": str(self.dir)}):
            self.assertEqual(afl.cache_root(), self.dir)

    def test_cache_under_xdg(self):
        env = {"XDG_CACHE_HOME": str(self.dir)}
        with mock.patch.dict(os.environ, env):
            os.environ.pop("MONK_AFL_CACHE", None)
            self.assertEqual(afl.cache_root(), self.dir / "monk" / "afl")

    def test_names_every_missing_tool(self):
        with mock.patch.dict(os.environ, {"PATH": str(self.dir)}):
            self.assertEqual(afl.missing(), afl.TOOLS)

    def test_a_missing_tool_stops_the_build(self):
        env = {"MONK_AFL_CACHE": str(self.dir), "PATH": str(self.dir)}
        with (
            mock.patch.dict(os.environ, env),
            self.assertRaisesRegex(RuntimeError, "needs git, make"),
        ):
            afl.provision()
        self.assertEqual(list(self.dir.iterdir()), [])

    def test_a_full_cache_is_used_as_it_is(self):
        built = self.dir / f"{afl.AFL[:12]}-{afl.BRIDGE[:12]}"
        built.mkdir()
        for b in afl.BINARIES:
            (built / b).touch()
        env = {"MONK_AFL_CACHE": str(self.dir), "PATH": str(self.dir)}
        with mock.patch.dict(os.environ, env):
            self.assertEqual(afl.provision(), built)


if __name__ == "__main__":
    unittest.main()
