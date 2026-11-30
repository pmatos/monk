import KoanRef.PrintInt
import KoanRef.PrintAttr
import KoanRef.PrintModule
import KoanRef.Parse
import KoanRef.Dominance
import KoanRef.LocTable
import KoanRef.Tables
import KoanRef.AttrWalk
import KoanRef.Validate
import KoanRef.Lex.Arg

/-!
The implementations that `koan-ref` runs in place of the spec's functions
(ADR-2026-10-30-1450). Each module below proves its implementation equal to a
spec function and registers that equation with `@[csimp]`; `KoanRef.Lex.Arg`
proves its own equal to `koan-ref run`'s reading of an argument by the spec's
lexer. Lean applies such a lemma only to code compiled after it, so every
module of `KoanRef` that calls the spec's parser, printer or validation check,
or reads an argument, imports this one first, through `KoanRef.Utf8`. The run
modes' implementations name the core dialect, so `KoanRef.Run` registers their
theorems instead, before `runBytes`
(`docs/decisions/koan-ref-fast-paths.md#running`).
-/
