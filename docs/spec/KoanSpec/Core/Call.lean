import VersoManual
import Koan.Core.Call
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on call rules, which renders
`Koan.Core.Call` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Call rules: readable blocks" =>

:::moduleDocs (fingerprint := "10289389998777665918")
:::

:::readable Koan.Core.Op.callTarget? (fingerprint := "10289389998777665918")
*Definition of a named call target.* A direct call supplies its callee symbol.
An indirect call supplies an operand and declares a signature, so this
static name lookup yields no symbol. The interpreter resolves the operand
before it passes the remaining arguments to the selected function. Both forms pass any number of arguments and return any number of results, including poison. A function may call itself.

A tail call, `tail_call` or `tail_call_indirect`, is a terminator. It runs
its callee in its caller's place, and the callee's results are the caller's,
so a chain of tail calls keeps the depth of its first caller
(ADR-2026-11-09-1553). `tail_call @g` names a function of the module whose
parameter types are its operand types and whose result types are its
caller's; validation rejects a declaration. `tail_call_indirect` picks its
callee as `call_indirect` does. Picking a declaration, a function of other
types, or a function that does not mark each result its caller marks
`sext` or `zext` the same way is UB (the human's rulings of 2026-12-05 on
#54, Q3, and of 2026-12-09 on #248).
:::
