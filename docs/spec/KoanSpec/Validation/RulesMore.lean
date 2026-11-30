import VersoManual
import Koan.Validation.Rules
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The rest of the readable blocks of the section on the general rules, which
renders `Koan.Validation.Rules`: `KoanSpec.Validation.Rules` would
outgrow the file-size budget with them, so the section takes them with
`(more := KoanSpec.Validation.RulesMore)`.
-/

#doc (Manual) "The general rules, continued: readable blocks" =>

:::readable Koan.Module.dialectItems_of_flat Koan.Module.valid_of_flat (fingerprint := "10170628085287164537")
*Theorem: a module with no nested module.* A module $`M` whose items are
all functions has one table, its own. So $`M` is valid when the symbols of
its items are distinct, its location table is valid, each of its functions
is valid in $`\mathrm{ctx}(M)`, the names of $`\mathrm{dialects}(M)`
are distinct words, its layout is valid, and the layout declares the
memory of each type that its functions state and that their ops carry in
their attributes, gives units as wide as the values that their ops write
into them ($`\mathrm{opunits}`), and integral memories pointers as wide
as their ops' integers ($`\mathrm{opaddrs}`).
Such a module has no item of a dialect's kind, no aggregate's layout, no
global and no external declaration. The last five conditions are checked
by computation when they are not given, so
the tests prove their modules valid this way with the first five.
:::

:::readable Koan.TypesValid (fingerprint := "8587617288295557711")
*Definition: an op instance with valid types.* The op instance $`p` has
_valid types_ when each of its operand types $`\mathrm{sig}(p)` and each of
its result types $`\mathrm{ret}(p)` is valid for its dialect:

$$`\dfrac{\begin{array}{c} \vdash_d t~\text{valid for each } t \in \mathrm{sig}(p) \\ \vdash_d t~\text{valid for each } t \in \mathrm{ret}(p) \end{array}}{\mathrm{typesvalid}(p)}`

It reads no context: it is a property of the op instance alone, where the
dialect's op rule also reads the symbol table and the function's result
types. Every op of a valid function has an op instance with valid types,
since the rules check its operand and result types against the types of
the values it uses and defines. The
{ref "The-koan-specification--Execution--What-the-lawful-class-gives"}[poison obligations]
speak only of such op instances (ADR-2026-10-29-2006).
:::
