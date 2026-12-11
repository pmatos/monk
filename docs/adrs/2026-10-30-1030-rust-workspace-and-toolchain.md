# monk's code is Mojo packages under src/ on one pinned Mojo nightly, checked by pre-commit hooks

Status: accepted
Tier: direction; area: rust-ir-and-tools

## Decision

- **Packages under `src/`.** `monk_ir` holds the IR, the text format, the
  registry, the dialects, the verifier and the generators; `monk_x86_64`
  the x86-64 backend; `monk_sys` the libc wrappers and the panic; `monk`
  the driver. The entry point is `src/main.mojo`, outside the packages,
  since a package may not hold `main()`. The tests are `tests/mojo/`.
- **Shared koan texts live outside the packages**, in `tests/koan/`, so that
  the Lean side and the harness read the same files.
- **No third-party packages.** monk imports Mojo's standard library and its
  own packages only. JSON output, argument parsing, big integers and the
  generator's random numbers are small modules of monk's own.
- **One pin.** `pyproject.toml` pins one nightly build of Mojo 1.3.0 in its
  `mojo` dependency group, from Modular's nightly index, and `uv.lock`
  holds every wheel with its hash. Every check runs the compiler as
  `uv run --locked --group mojo mojo`, which installs the pin on first use.
  No floating version. A bump is one PR that edits the pin and `uv.lock`
  together, fixes what the new compiler finds, and passes every check.
- **Hooks run the checks**, in `.pre-commit-config.yaml`: `mojo-format`,
  `mojo-build`, which precompiles each package and builds `src/main.mojo`
  with `--Werror`, and `mojo-test`, which runs every
  `tests/mojo/test_*.mojo` with `--Werror`. Each calls
  `scripts/check-mojo.sh`. Fast hooks run at commit time. The build and test
  suites use the `manual` stage, which CI selects (ADR-2026-11-05-1408).
  `mojo-placeholders` and
  `mojo-unsafe` check the code's words, as the human ruled on 2026-11-30
  (#1; ADR-2026-11-03-0808 for the second), and `mojo-speed` its
  instruction counts (ADR-2026-11-09-1645).
- **CI runs them** in the `mojo` job, one of the suite jobs behind the
  `pre-commit` gate (ADR-2026-11-05-1408). It installs uv, GNU binutils and
  valgrind; uv installs the pinned Mojo.

[rust-ir-and-tools.md](../decisions/rust-ir-and-tools.md#packages-and-toolchain)
gives the hooks' commands and files.

## Why

The human ruled on 2026-11-30, in [#1](https://github.com/pmatos/monk/issues/1),
that funk is frozen and its Rust code is ported to Mojo, as monk. The human
then asked for a nightly
([#3](https://github.com/pmatos/monk/pull/3)), so that CI meets Mojo's bugs
and fixes as they land. One file pins the compiler and the lockfile pins
every wheel, so builds are reproducible. AGENTS.md puts every check in
`.pre-commit-config.yaml`, so the Mojo checks are hooks like any other.

## Rejected alternatives

- **Mojo 1.2.0, the latest stable release**, which stage 0 of #1 tested:
  the human asked for the nightly (#3).
- **A floating version.** A new build could turn CI red with no change in
  the repository.
- **Third-party packages.** monk needs little of each, and every dependency
  brings supply-chain risk and lockfile churn.
