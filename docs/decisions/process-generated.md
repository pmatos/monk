# Process: generated files and merges of main

This page is part of [process.md](process.md). It says which files a tool
writes, so that a conflict in them is resolved by running the tool, and how
an agent resolves the conflicts of a merge of `main`.

## Why

Pull requests to `main` merge through Mergify's queue, and one that conflicts
with `main` merges `main` into its branch
([process.md](process.md#how-a-change-reaches-main)). From 2026-12-04 to
2026-12-09, 64 of 94 such merges conflicted, in 31 pull requests. About 60%
of the conflicting hunks were in lines that a tool writes or a build checks:
spec fingerprints (half of all hunks), the Lean files that only import a
directory, and the coverage matrices. Two pull requests that each add a
module, or each change a declaration of one module, collided there even when
their work did not overlap. The human ruled on 2026-12-09 to generate these
lists and to resolve the mechanical conflicts by command. Rejected: one file
per entry, as pmatos/mojo-grimoire did for its Markdown lists, since monk's
lists are Lean imports, which cannot name a directory.

## Generated files

A generated file is never edited or resolved by hand: its tool writes it, and
its hook fails when the committed file is not what the tool writes.

| File | Tool | Hook |
| --- | --- | --- |
| `lean/Koan.lean` | `scripts/lean_imports.py --write` | `lean-imports` |
| `lean/KoanTest.lean` | `scripts/lean_imports.py --write` | `lean-imports` |
| `docs/spec/KoanSpec/ReadableDocs.lean` | `scripts/lean_imports.py --write` | `lean-imports` |
| `docs/coverage/*.md` | `scripts/harness/coverage.py --write` | `coverage-matrix` |
| `docs/adrs/INDEX.md` | `scripts/adr_index.py --write` | `adr-index` |

`lean_imports.py` writes the three Lean files from the modules that git
tracks, sorted by name. `lean/Koan.lean` imports every module under
`lean/Koan/`; `lean/KoanTest.lean` imports `Koan`, `KoanRef`, `KoanRef.Main`,
`KoanRef.ScriptSpace`, `KoanRef.CallbackSpace` and every module under
`lean/KoanTest/`; `ReadableDocs.lean` imports every module under
`docs/spec/KoanSpec/` but the chapters. So a new module needs no line in
them: stage it and run the tool. Each file says at its top that it is
generated. The three are generated, so the file-size budget leaves them out
(ADR-2026-10-28-0724). The hook runs on every commit, because pre-commit
passes no deleted module. Rejected: a Lake `globs` setting in place of
`lean/Koan.lean`, since `KoanTest` and the spec import these roots by name,
and a Lean `import` cannot name a directory.

## Resolving a merge of main

After `git merge origin/main` stops on conflicts, run
`python3 scripts/merge_main.py resolve`. It:

1. resolves each conflict whose two sides differ only in
   `(fingerprint := "...")` values to `main`'s side. Both values are stale
   once both sides changed the Lean under the pin, and the build names the
   right one;
2. writes the generated files above again;
3. writes `docs/adrs/INDEX.md` last, once nothing else conflicts, since
   `adr_index.py` run earlier writes duplicate rows for an unmerged ADR;
4. stages each file it resolved and lists the conflicts left. Those are real
   overlap, and the agent resolves them by hand.

Then the agent builds the spec (`pre-commit run koan-spec --all-files --hook-stage manual`, or
`scripts/build-spec.sh`). When it reports stale fingerprints, it runs
`python3 scripts/merge_main.py fingerprints LOG` on the build's output, or
pipes the output in. That sets each stale pin the build names, in its
readable block or `moduleDocs` directive, to the new value, and lists them.
It changes a pin only where the file still holds the value that the build
names as old.

A new pin still says that its block was read against the Lean
([spec-site.md](spec-site.md#checks-that-keep-the-prose-true-to-the-lean)).
So the agent reads again each block that the command lists, as the pull
request template asks, and a merge that changed the prose of a block goes
back to draft for review like any other resolution that writes code. The
command saves the editing, not the reading. Rejected: narrower pins, one per
declaration in a file of its own, which would change the module-docs ruling
of 2026-11-09 (pmatos/funk#195) and ADR-2026-11-05-2012; it waits until this
is not enough.
