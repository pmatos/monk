# Monk

Monk is a compiler toolchain in the spirit of LLVM: a library to build
production compilers on. Its intermediate representation (IR) is called koan.
koan's meaning is being defined formally in [Lean](https://lean-lang.org), a
proof assistant.

Two aims shape monk. First, monk's code will be checked against koan's formal
definition. Second, agents build monk, and they are meant to use it.

Monk is at an early stage. Today the repository holds koan's specification,
written in Lean, and the decisions behind it. It also holds monk's Mojo code,
ported from funk's Rust: a library that reads, prints and checks koan, a naive
x86-64 backend, and a driver, `monk`, that compiles koan to an executable for
x86-64 Linux.
See [`docs/status.md`](docs/status.md) for what exists and what does not.
Agents should read [`AGENTS.md`](AGENTS.md) before they start a task.

## Goals and direction

Three documents set monk's direction:

- The [spec](docs/spec/) says what koan is. It is written in Lean, and its
  chapters are in [`lean/Koan/`](lean/Koan/). Read it as a web page at
  <https://p.ocmatos.com/monk/>, or build it as
  [Build the spec](#build-the-spec) shows.
- The [roadmap](docs/roadmap.md) says what we build next, and in what order.
- The [architecture decision records (ADRs)](docs/adrs/) say what we decided,
  and why. The spec's web page holds them too, as an appendix at
  <https://p.ocmatos.com/monk/adrs/>, and every ADR it cites is a link.

The glossary, [`CONTEXT.md`](CONTEXT.md), defines the terms they use.

The roadmap sets these goals:

- **Verification first.** We will test the toolchain against koan's Lean
  semantics and, over time, prove it correct.
- **Agent native.** Agents build monk and are meant to use it. Its core should
  fit in an agent's context, and its tools should report in JSON as well as in
  text.
- **Any hardware.** koan must be able to reach any kind of hardware. CPUs come
  first. Other targets are meant to come in as extension dialects.

The roadmap's ground rules also settle these points:

- The semantics of koan lives in Lean, and only there. A Lean reference
  interpreter will serve as a test oracle. It never ships inside a compiler.
- The toolchain is written in Mojo. Each piece of Mojo will be either
  generated from Lean or checked against it.
- The koan text format is the interface between Lean and Mojo. Both sides must
  print a module as the same bytes.
- A compiled program is correct when it refines its source: each of its
  observable behaviours is one the source allows.

Some decisions are still open, such as the memory model, floating point,
concurrency, and how dialects and extensions are defined. The roadmap lists
them under [decisions deferred past M0](docs/roadmap-deferred.md).
M0 is monk's first milestone. No work should assume an answer to any of these
decisions.

## What koan looks like

This function comes from the spec's example,
[`lean/Koan/Text/Example.lean`](lean/Koan/Text/Example.lean). It adds the
integers from 0 up to, but not including, `%n`. Each op ends with a location
reference such as `@1`. The full module ends with a `locs` table, not shown
here. That table gives the source location that each reference stands for.

```
func @sum(%n: i32) -> i32 {
^entry:
  %zero: i32 = const 0 @1
  br ^loop(%zero, %zero) @1
^loop(%i: i32, %acc: i32):
  %done: i1 = icmp sge %i, %n @2
  cond_br %done, ^exit(%acc), ^body @2
^body:
  %acc1: i32 = add nsw %acc, %i @3
  %one: i32 = const 1 @3
  %i1: i32 = add nsw %i, %one @3
  br ^loop(%i1, %acc1) @3
^exit(%r: i32):
  ret %r @4
}
```

## Status

The roadmap plans ten milestones, and each one is a
[GitHub milestone](https://github.com/pmatos/monk/milestones). M0 is done.
M1 has started, and M2 to M9 have not.

| Milestone | Goal |
| --- | --- |
| M0 | koan compiler with a basic x86-64 backend |
| M1 | Complete the koan IR |
| M2 | Full x86-64 backend |
| M3 | [Vow](https://github.com/vow-lang/vow) frontend |
| M4 | C and C++ frontend |
| M5 | Compile the Linux kernel |
| M6 | JIT compilation |
| M7 | x86 to arm64 binary translation |
| M8 | WebAssembly backend |
| M9 | Per-compile refinement checks (S8) |

Issue [#44](https://github.com/pmatos/monk/issues/44) is the M1 epic. Its
sub-issues track the work of M1, one issue for each piece. Issue
[pmatos/funk#5](https://github.com/pmatos/funk/issues/5) was the M0 epic.
[`docs/status.md`](docs/status.md) lists what is on `main` today.

## The port to Mojo

Monk is the port to Mojo of funk, whose toolchain was Rust:
[#1](https://github.com/pmatos/monk/issues/1) tracks it. funk is frozen at the
tag [`funk-frozen`](https://github.com/pmatos/funk/tree/funk-frozen). The
Lean and the spec came across verbatim, and the Rust code is rewritten in
Mojo. The hooks that run monk beside `koan-ref` came back with
[#15](https://github.com/pmatos/monk/issues/15), and fuzzing came back with
[#16](https://github.com/pmatos/monk/issues/16).

## Issue numbers

monk writes an issue of [funk](https://github.com/pmatos/funk) as
`pmatos/funk#N`, or by its monk number when it moved to monk, and `#N` is
monk's issue. Two places keep funk's bare `#N`, which there names funk's issue.
`lean/Koan/Core/Ops.lean` keeps it because the long form would put the file
over the size budget. The runtime helpers in `src/monk_x86_64/lower/*_s.mojo`
keep it because monk prints their comments in its assembly, as funk does.

## Repository layout

| Path | Contents |
| --- | --- |
| `lean/` | The Lean package `koan`: the spec's chapters as Lean modules with prose, `koan-ref` and the Lean tests |
| `docs/spec/` | The Lean package `koanspec`: the Verso document that renders the spec |
| `docs/roadmap.md` | The roadmap: milestones M0 to M9 |
| `docs/status.md` | What exists on `main` today, and what does not |
| `docs/adrs/` | The ADRs, one decision per file, and how to write one |
| `docs/spikes/` | Spike reports |
| `docs/agents/` | How agents use the issue tracker, the triage labels and the domain docs |
| `src/` | The Mojo packages: `monk_ir`, the IR library, `monk_x86_64`, the x86-64 backend, `monk_sys`, the libc wrappers and the panic, and `monk`, the driver, with its entry point `src/main.mojo` |
| `tests/mojo/` | monk's Mojo tests |
| `tests/koan/` | The test corpus that the Mojo and Lean sides share: canonical texts and their tests, inputs that format to them, must-reject texts, and cases ported from LLVM |
| `tests/dialects/` | Cases that the Lean and Mojo tests both read |
| `pyproject.toml`, `uv.lock` | The pinned Mojo nightly and its locked wheels |
| `probes/` | The programs that checked, in stage 0 of the port, what the pinned Mojo can do |
| `scripts/` | Scripts for the spec build, the Mojo checks, the differential harness and the koan explorer (`scripts/harness/`), the hooks and agent sessions |
| `.github/` | The CI and Pages workflows, the ruleset for `main` and the Dependabot settings |
| `.pre-commit-config.yaml` | Every check, for the local hooks and for CI |
| `.claude/settings.json` | Claude Code settings, which install the git hooks when a session starts |
| `CONTEXT.md` | The glossary |
| `AGENTS.md` | How the project is built, and the rules for every change |
| `LICENSE` | The MIT License |

## Build the spec

You need `elan`, the Lean toolchain manager, to build the spec. Install it as
the [elan README](https://github.com/leanprover/elan#installation) says. Then
run:

```sh
git clone https://github.com/pmatos/monk.git
cd monk
./scripts/build-spec.sh   # build the Lean code and render the spec
```

Open `docs/spec/_out/html-multi/index.html` in a browser to read the spec.
The build also makes `lean/.lake/build/bin/koan-ref` and runs the Lean tests;
`./scripts/build-spec.sh --lean` does only that.
elan uses the Lean version that `lean/lean-toolchain` pins. The first build in
a clone also builds Verso, so it takes longer. The rendered spec is a build
output, and git ignores it. [`docs/spec/README.md`](docs/spec/README.md) has
more detail.

The rendered spec is also published at <https://p.ocmatos.com/monk/>. It is
rebuilt and deployed from every push to `main`
([how the site is published](docs/decisions/spec-site.md#publishing-the-site)),
and each page names the commit it was built from.

## Build monk

You need [uv](https://docs.astral.sh/uv/) to build monk. `monk build` and the
tests also need GNU binutils (`as` and `ld`) on an x86-64 Linux machine.
Then run, in a clone:

```sh
mkdir -p target
./scripts/build-monk.sh target/monk            # build monk
./scripts/check-mojo.sh test                   # run the tests
./target/monk verify tests/koan/canonical/add.koan
./target/monk build -o target/add tests/koan/canonical/add.koan
./target/add @add3 1 2 3                       # prints {"values":["6"]}
```

uv installs the Mojo nightly that `pyproject.toml` and `uv.lock` pin the
first time it runs. A built `monk` loads Mojo's runtime libraries from that
install, so it runs only where Mojo is installed
([#5](https://github.com/pmatos/monk/issues/5)). `monk fmt FILE` prints a file in its canonical form;
`--check` lists the files that are not canonical, and `--write` rewrites
them. `monk verify FILE` checks a file, and prints nothing when it is valid.
`monk build -o OUTPUT FILE` compiles a file into the object file `OUTPUT.o`
and the executable `OUTPUT`, which runs one function: `OUTPUT @FUNCTION ARG...`.
`monk asm FILE` prints the assembly of its functions.
`--json` reports one JSON line per file. `monk --help` lists the options.
[docs/decisions/rust-ir-and-tools-monk.md](docs/decisions/rust-ir-and-tools-monk.md)
gives the reports and exit codes, and
[docs/decisions/x86-64-backend-executable.md](docs/decisions/x86-64-backend-executable.md)
how the executable is run.

## Explore koan in a browser

The koan explorer is a local web app, in the manner of Compiler Explorer. Write
koan and see whether monk and Lean accept it, its round trip, its x86-64
assembly, the outcomes of a run on `koan-ref`, and whether native code refines
them. It needs what the spec and monk need, and Python 3.11 or later. To start
it:

```sh
./scripts/explorer.sh                # build the tools and start the explorer
./scripts/explorer.sh --no-build     # start it with the tools already built
```

Then open <http://127.0.0.1:8017/>. It compiles and runs what you type, so it
listens only on this machine. `--port` and `--timeout` change its port and the
seconds that a tool or a native program may run.

## How to contribute

A human sets the direction: the spec, the roadmap, and the calls only they can
make. Agents do the rest: design, code, tests, docs, ADRs, reviews and pull
requests. [`AGENTS.md`](AGENTS.md) gives the full rules.

Before you work in a clone, install `pre-commit` 4.4.0 or later, `elan`, uv,
GNU binutils on an x86-64 Linux host, valgrind, and Python 3.11 or later. Two
checks need elan: `koan-spec` builds the spec, and `koan-ref-test` runs the
Lean tests. The `mojo-*` checks need uv, which installs the pinned Mojo:
`mojo-format`, `mojo-build` and `mojo-test` format, build and test the Mojo
code, `mojo-placeholders` and `mojo-unsafe` check its words, and `mojo-probes`
checks the pinned compiler. `mojo-test` builds native code, so it needs
binutils, and `mojo-speed` needs valgrind to count monk's instructions. Then install the git hooks:

```sh
./scripts/ensure-hooks.sh   # install the pre-commit and commit-msg hooks
```

The rules, in short:

- Every change reaches `main` as a squash-merged pull request. A ruleset
  blocks direct pushes to `main`, for everyone.
- A pull request merges through the Mergify queue, once its `pre-commit` and
  `PR title` checks pass. The queue tests it with the latest `main` first.
- Never bypass the hooks.
- Write commit messages and pull request titles as Conventional Commits, such
  as `docs: add a readme`. The title becomes the commit message on `main`.
- Keep every text file at most 20,000 bytes, so that an agent can read any
  file whole. Split a file that grows past that by responsibility.

To report a bug or propose work, open a
[GitHub issue](https://github.com/pmatos/monk/issues). Only issues are
triaged: a pull request is not treated as a request for work.

## Licence

Monk is licensed under the MIT License. See [`LICENSE`](LICENSE). The cases in
`tests/koan/llvm/` are under [LLVM's licence](tests/koan/llvm/README.md).
