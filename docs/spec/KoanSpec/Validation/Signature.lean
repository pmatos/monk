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

:::moduleDocs (fingerprint := "1889901907692124936")
:::

:::readable Koan.Func.SigValid (pin := Koan.AttrsTrimmed) (pin := Koan.Func.paramAttrsAll) (pin := Koan.Func.resultAttrsAll) (fingerprint := "2902624735448473367")
*Definition: a valid signature.* For every dialect with
{ref "The-koan-specification--Validation--Scope-and-symbols"}[validation rules],
the signature of a function $`f` is valid when:

* its parameters do not end in `...`: defining a variadic function stays out
  of M1, and only an external declaration may be variadic;
* $`f` holds the attributes of its parameters, and of its results, as at
  most one list per place, with no empty list at the end, the form that
  decoding the text gives;
* for each parameter $`x : t` with attributes $`A`, and each result $`t`
  with attributes $`A`, the dialect allows $`A` after $`t`:
  $`\mathrm{validSigAttrs}(t, A)`.

A dialect allows no attribute by default. The core allows one word, `sext`
or `zext`, after an integer type narrower than 32 bits.
:::

:::readable Koan.Extern.Valid (pin := Koan.Extern.func) (pin := Koan.Extern.types) (fingerprint := "11423498940599562407")
*Definition: a valid external declaration.* For every dialect with
validation rules, an external declaration $`e` is valid when:

* the name of each of its parameters is a name, and no two are the same;
* each type that $`e` states, its parameters' and its results', is valid;
* $`e` holds the attributes of its parameters, and of its results, in the
  short form that decoding the text gives;
* for each parameter $`x : t` with attributes $`A`, and each result $`t`
  with attributes $`A`, the dialect allows $`A` after $`t`:
  $`\mathrm{validSigAttrs}(t, A)`.

Its parameters may end in `...` (ADR-2026-11-09-1547): code that monk did
not compile may be variadic. That its symbol names no other item of its
table is the rule of a symbol table.
:::
