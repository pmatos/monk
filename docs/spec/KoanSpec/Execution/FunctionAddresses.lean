import VersoManual
import Koan.Execution.FunctionAddresses
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Addresses of callable symbols" =>

:::moduleDocs (fingerprint := "5740257246599186259")
:::

:::readable Koan.SymbolTable.callableNames Koan.callableId? Koan.callableAt? (fingerprint := "3263009927287444315")
A table lists its definitions in order, followed by its external declarations in order. With $`g` globals in memory zero, the callable at position $`i` has allocation id $`g+i`. A symbol selects its first occurrence. Reverse lookup subtracts $`g` and indexes this same list. An id below $`g` or beyond the last callable has no callable target.
:::

:::readable Koan.callableAt_of_id Koan.SymbolTable.callableId_found (fingerprint := "5217018694603247775")
Looking up the id assigned to a symbol gives that symbol back. A symbol has an id exactly when the validation rule for a callable reference finds a definition or declaration in the table.
:::
