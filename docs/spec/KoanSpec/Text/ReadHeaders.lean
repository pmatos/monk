import VersoManual
import Koan.Text.ReadHeaders
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Reading the module headers" =>

:::moduleDocs (fingerprint := "4579297172693918720")
:::

:::readable Koan.readDialectName_reads Koan.readDialects_reads (pin := Koan.Text.readDialectName) (pin := Koan.Text.readDialects) (pin := Koan.dialectsTokens) (fingerprint := "15377837692738789044")
*Theorems: a dialect set reads back.* The reader of a dialect's name reads
the token $`\mathsf{word}~x` as $`x`, before any token. The reader of a
dialect set reads the tokens of a set as the set, before any token but a
comma and the word `dialects`: an empty set has no tokens, and the reader
reads none, since what follows is not `dialects`; a set of names is
`dialects`, its first name, and each other name after a comma, which the
reader of a list reads until no comma follows.
:::

:::readable Koan.readLayout_reads Koan.readTarget_reads (pin := Koan.Text.readLayout) (pin := Koan.layoutTokens) (fingerprint := "7992551143572141572")
*Theorem: a data layout reads back.* The reader of a data layout reads the
tokens of a layout as what its entries write, each at a position that
erases to zero, before any token but a comma, `(` and the word `layout`:
an empty layout has no tokens, and the reader reads none, since what
follows is not `layout`; any other is `layout`, its first entry's type, and
each other entry's type after a comma, which the reader of a list reads
until no comma follows. An entry writes a type, so the reader of types
reads it back.
A printed target recovers its string and leaves the remaining module
tokens. Without a declaration the item sequence starts at the same token.
:::
