import VersoManual
import Koan.Text.LexFunc
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a function's signature lexed, which renders
`Koan.Text.LexFunc` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A function's signature lexed: readable blocks" =>

:::moduleDocs (fingerprint := "1859135829005318162")
:::

:::readable Koan.Lexes.funcLinkage Koan.Lexes.externNocallback (fingerprint := "3933369962542352549")
Lexing the prefix `export ` consumes its word and the following space.
Lexing the external declaration prefix `nocallback ` does the same.
An absent prefix consumes no token.
:::

:::readable Koan.spells_withAttrs Koan.spells_ellipsis Koan.spellsTarget (pin := Koan.printAttrs) (fingerprint := "10012365777014291778")
*Lemmas: a definition or a type with its attributes, and `...`, lex
back.* For every text $`s` that lexes to tokens $`t` and every list of
attributes whose tokens can be written, $`s` followed by each attribute
after a space lexes to $`t` followed by the attributes' tokens: an
attribute starts after a space, so $`s` ends where it would end alone. And
the text `...` lexes to the one token $`\texttt{...}`.
The target keyword and the quoted target string lex into two tokens at any
indentation. The final blank line separates them from subsequent text.
:::

:::readable Koan.Func.spellsParams Koan.Func.spellsResults (pin := Koan.Func.printParams) (pin := Koan.Func.printResults) (pin := Koan.Func.paramsTokens) (pin := Koan.Func.resultsTokens) (pin := Koan.Func.paramAttrsAll) (pin := Koan.Func.resultAttrsAll) (fingerprint := "17795840152278145432")
*Theorems: a function's parameters and results lex back.* For every
dialect with a {ref "The-koan-specification--Text-format--Grammar"}[text format]
and every function $`f` whose parameters' tokens can be written, the
printed parameters of $`f` lex to their tokens: each definition followed by
its attributes, separated by commas, then `...` when $`f` is variadic,
after `, ` when a parameter comes before. In the same way, when the tokens
of the results of $`f` can be written, its printed results lex to their
tokens: nothing when $`f` returns nothing, and otherwise ` -> ` and each
result type followed by its attributes, separated by commas.
:::
