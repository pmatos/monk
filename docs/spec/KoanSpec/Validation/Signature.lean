import VersoManual
import Koan.Validation.Signature
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a function's signature, which
renders `Koan.Validation.Signature` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "A function's signature: readable blocks" =>

:::moduleDocs (fingerprint := "9472470654973411712")
:::

:::readable Koan.Func.SigValid (pin := Koan.AttrsTrimmed) (pin := Koan.Func.paramAttrsAll) (pin := Koan.Func.resultAttrsAll) (fingerprint := "8377301345185359092")
*Definition: a valid signature.* For every dialect with
{ref "The-koan-specification--Validation--Scope-and-symbols"}[validation rules],
the signature of a function $`f` is valid, given the layouts $`L` of its
table, when:

* its parameters do not end in `...`: defining a variadic function stays out
  of M1, and only an external declaration may be variadic;
* $`f` holds the attributes of its parameters, and of its results, as at
  most one list per place, with no empty list at the end, the form that
  decoding the text gives;
* for each parameter $`x : t` with attributes $`A`, the dialect allows $`A`
  after $`t` in a parameter's place, $`\mathrm{validSigAttrs}(L, \mathsf{param}, t, A)`,
  and for each result $`t` with attributes $`A`, among $`n` results, in a
  result's place, $`\mathrm{validSigAttrs}(L, \mathsf{result}~n, t, A)`.

A dialect allows no attribute by default. The core allows one word, `sext`
or `zext`, after an integer type narrower than 32 bits.
:::

:::readable Koan.Extern.Valid (pin := Koan.Extern.func) (pin := Koan.Extern.types) (fingerprint := "9298259676541758252")
*Definition: a valid external declaration.* For every dialect with
validation rules, an external declaration $`e` is valid, given the layouts
$`L` of its table, when:

* the name of each of its parameters is a name, and no two are the same;
* each type that $`e` states, its parameters' and its results', is valid;
* $`e` holds the attributes of its parameters, and of its results, in the
  short form that decoding the text gives;
* for each parameter $`x : t` with attributes $`A`, and each result $`t`
  with attributes $`A`, the dialect allows $`A` after $`t` at its place, as
  for a function's signature.

Its parameters may end in `...` (ADR-2026-11-09-1547): code that monk did
not compile may be variadic. That its symbol names no other item of its
table is the rule of a symbol table.
:::
