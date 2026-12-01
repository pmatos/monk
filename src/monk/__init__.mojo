"""The monk driver: monk fmt, verify, build and asm (#14).

The port of funk's crate `funk` (#1): the command line (`cli`), the
standard streams (`streams`), the reports (`report`, `json`), the
canonical text streamed out or compared with a file (`canonical`), the
commands (`load`, `fmt`, `build`) and `driver`, which runs them. The
calls into libc are the package `monk_sys`'s, which the backend shares.
The executable's entry point is `src/main.mojo`, outside the package,
since `mojo precompile` rejects a `main()` within a package.
"""
