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

:::moduleDocs (fingerprint := "16280261233614213336")
:::

:::readable Koan.Core.Op.callTarget? (fingerprint := "16280261233614213336")
*Definition of a named call target.* A direct call supplies its callee symbol.
An indirect call supplies an operand and declares a signature, so this
static name lookup yields no symbol. The interpreter resolves the operand
before it passes the remaining arguments to the selected function. Both forms pass any number of arguments and return any number of results, including poison. A function may call itself.
:::
