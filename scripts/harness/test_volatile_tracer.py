"""The debug register tracer on a hand-written program with labelled sites.

The program needs no monk build: it has the labels and the %rcx convention of
a scripted build's volatile moves. Sites 1 to 3 access the stack, so their
addresses are known only at run time. Site 2 is an unaligned 16-byte load
over three quadwords. Site 3 repeats its store. Site 4 is empty, as a dropped
move leaves it, and shares its address with the end of site 3. A store to the
same bytes between sites is not reported. On x86-64 Linux, the host that the
hooks require, this test fails, never skips, where the host cannot deliver
debug register traps to the harness's own child or lacks gcc or binutils,
which are repository prerequisites.
"""

import platform
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import volatile_native

HERE = Path(__file__).resolve().parent
TRACER = HERE / "volatile_tracer.c"
PROGRAM = """\
\t.text
\t.globl\t_start
_start:
\tsubq\t$64, %rsp
\tmovq\t$0x1122334455667788, %rax
\tleaq\t8(%rsp), %rcx
__monk_volatile_0_1_begin:
\tmovq\t%rax, (%rcx)
__monk_volatile_0_1_end:
\tmovq\t%rax, 8(%rsp)
\tleaq\t11(%rsp), %rcx
__monk_volatile_0_2_begin:
\tmovq\t(%rcx), %rax
probe_2_first:
\tmovq\t8(%rcx), %rdx
__monk_volatile_0_2_end:
\tleaq\t8(%rsp), %rcx
__monk_volatile_0_3_begin:
\tmovq\t%rax, (%rcx)
probe_3_first:
\tmovq\t%rax, (%rcx)
__monk_volatile_0_3_end:
__monk_volatile_0_4_begin:
__monk_volatile_0_4_end:
\tmovl\t$60, %eax
\tmovl\t$3, %edi
\tsyscall
"""
RETRY = r"""
#include <signal.h>
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>
static void writable(int sig, siginfo_t *info, void *context) {
    (void)sig;
    (void)context;
    uintptr_t page = (uintptr_t)info->si_addr & ~(uintptr_t)4095;
    mprotect((void *)page, 4096, PROT_READ | PROT_WRITE);
}
int main(void) {
    char *page = mmap(0, 8192, PROT_READ, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (page == MAP_FAILED) return 1;
    struct sigaction action = {0};
    action.sa_sigaction = writable;
    action.sa_flags = SA_SIGINFO;
    if (sigaction(SIGSEGV, &action, 0)) return 1;
    uint64_t value = 7;
    __asm__ volatile("__monk_volatile_0_2_begin:\n__monk_volatile_0_2_end:\n"
                     "\tmovq %0, (%%rdx)\n"
                     : : "r"(value), "d"(page + 4096) : "memory");
    __asm__ volatile("__monk_volatile_0_1_begin:\n\tmovq %0, (%%rcx)\n"
                     "__monk_volatile_0_1_end:\n"
                     : : "r"(value), "c"(page) : "memory");
    return *(uint64_t *)page == 7 && *(uint64_t *)(page + 4096) == 7 ? 0 : 1;
}
"""
LABEL = re.compile(r"([0-9a-f]+) [tT] (__monk_volatile_\d+_\d+_\w+|probe_\w+)")
ACCESS = {1: 256 + 8, 2: 16, 3: 256 + 8, 4: 256 + 8}


def run(argv):
    return subprocess.run(argv, capture_output=True, text=True, timeout=60, check=False)


@unittest.skipUnless(
    platform.system() == "Linux" and platform.machine() == "x86_64",
    "debug register traps are an x86-64 Linux facility",
)
class Tracer(unittest.TestCase):
    def setUp(self):
        missing = [t for t in ("gcc", "as", "ld", "nm") if not shutil.which(t)]
        self.assertFalse(
            missing,
            f"the tracer test needs {', '.join(missing)}: gcc and binutils are "
            "repository prerequisites (AGENTS.md)",
        )
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        tracer = self.root / "volatile_tracer"
        built = run([*volatile_native.BUILD, "-o", tracer, TRACER])
        self.assertEqual(built.returncode, 0, built.stderr)
        self.tracer = tracer
        source = self.root / "program.s"
        source.write_text(PROGRAM)
        obj, exe = self.root / "program.o", self.root / "program"
        for argv in (["as", "--64", "-o", obj, source], ["ld", "-o", exe, obj]):
            done = run(argv)
            self.assertEqual(done.returncode, 0, done.stderr)
        self.exe = exe
        listed = run(["nm", "-n", exe])
        self.assertEqual(listed.returncode, 0, listed.stderr)
        self.labels = {
            m[2]: int(m[1], 16)
            for m in map(LABEL.fullmatch, listed.stdout.splitlines())
            if m
        }

    def label(self, site, end):
        return self.labels[f"__monk_volatile_0_{site}_{end}"]

    def trace(self):
        sites = self.root / "sites"
        sites.write_text(
            "".join(
                f"0 {s} {self.label(s, 'begin'):x} {self.label(s, 'end'):x} {a}\n"
                for s, a in ACCESS.items()
            )
        )
        evidence = self.root / "evidence"
        ran = run([self.tracer, evidence, sites, "--", self.exe])
        return ran, evidence.read_text().split("\n")

    def test_each_move_traps_once_inside_its_site(self):
        ran, lines = self.trace()
        self.assertEqual(ran.returncode, 3, ran.stderr)
        self.assertEqual(lines.pop(), "")
        address = int(lines[0].split()[3], 16)
        self.assertEqual(
            lines,
            [
                f"site 0 1 {address:x}",
                f"move {self.label(1, 'end'):x}",
                "end 0 1",
                f"site 0 2 {address + 3:x}",
                f"move {self.labels['probe_2_first']:x}",
                f"move {self.label(2, 'end'):x}",
                "end 0 2",
                f"site 0 3 {address:x}",
                f"move {self.labels['probe_3_first']:x}",
                f"move {self.label(3, 'end'):x}",
                "end 0 3",
                f"site 0 4 {address:x}",
                "end 0 4",
            ],
        )

    def test_a_move_that_faults_runs_again_in_the_same_visit(self):
        # The handler makes the page writable, so the faulting store retries.
        # Site 2 is empty, and its labels sit on a store that faults: the
        # retry reaches the labels again, in the same arrival.
        source = self.root / "retry.c"
        source.write_text(RETRY)
        exe = self.root / "retry"
        built = run(["gcc", "-O1", "-no-pie", "-o", exe, source])
        self.assertEqual(built.returncode, 0, built.stderr)
        listed = run(["nm", "-n", exe])
        labels = {
            m[2]: int(m[1], 16)
            for m in map(LABEL.fullmatch, listed.stdout.splitlines())
            if m
        }
        begin = labels["__monk_volatile_0_1_begin"]
        end = labels["__monk_volatile_0_1_end"]
        empty = labels["__monk_volatile_0_2_begin"]
        sites = self.root / "retry.sites"
        sites.write_text(f"0 1 {begin:x} {end:x} 264\n0 2 {empty:x} {empty:x} 264\n")
        evidence = self.root / "retry.evidence"
        ran = run([self.tracer, evidence, sites, "--", exe])
        self.assertEqual(ran.returncode, 0, ran.stderr)
        lines = evidence.read_text().split("\n")
        self.assertTrue(lines[0].startswith("site 0 2 "), lines)
        self.assertTrue(lines[2].startswith("site 0 1 "), lines)
        self.assertEqual(lines[1::2], ["end 0 2", f"move {end:x}", ""], lines)
        self.assertEqual(lines[4], "end 0 1", lines)
        self.assertEqual(len(lines), 6, lines)

    def test_a_malformed_site_stops_the_tracer(self):
        sites = self.root / "sites"
        sites.write_text("0 1 10 8 264\n")
        ran = run([self.tracer, self.root / "evidence", sites, "--", self.exe])
        self.assertEqual(ran.returncode, 125)
        self.assertIn("a site is malformed", ran.stderr)


if __name__ == "__main__":
    unittest.main()
