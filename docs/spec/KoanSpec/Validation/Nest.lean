import VersoManual
import Koan.Validation.Nest
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the module of a nested symbol table,
which renders `Koan.Validation.Nest` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "The module of a nested table: readable blocks" =>

:::moduleDocs (fingerprint := "8305669356824147393")
:::

:::readable Koan.Module.nest Koan.Module.nest_table Koan.Module.nest_target Koan.Module.nest_funcs Koan.Module.nest_layout (fingerprint := "8161174647873373632")
*Definition: the module of a table.* For a module $`M` and one of its
symbol tables $`t`, $`M.\mathrm{nest}(t)` is the module whose dialect set
and items are $`t`'s, and whose data layout and location table are $`M`'s.
A function of $`t` runs in it: a call names a function of $`t`, and a
pointer type names a memory of $`M`'s layout. A module's own table gives
the module back, and the functions and the layout of $`M.\mathrm{nest}(t)`
are $`t`'s functions and $`M`'s layout.
Each table supplies its own optional target to the nested module and its
validation context.
:::

:::readable Koan.Item.tables_closed Koan.Item.tablesIn_closed Koan.Module.tables_nest (fingerprint := "9528888210687267870")
*Theorems: the tables of a table are tables of the module.* A table nested
in an item, or in a list of items, holds the tables nested in it among that
item's, or that list's, at any depth. So every table of
$`M.\mathrm{nest}(t)`, for a table $`t` of $`M`, is a table of $`M`.
:::

:::readable Koan.Module.Valid.nest (fingerprint := "7024945154796215147")
*Theorem: the module of each table of a valid module is valid.* If $`M` is
valid and $`t` is one of its tables, its own or that of a module nested in
it at any depth, then $`M.\mathrm{nest}(t)` is valid: its tables are tables
of $`M`, each valid, and it has $`M`'s location table and layout, which
declares every memory that its types name. So every theorem about the
functions of a valid module holds of the functions of each of its tables, a
device module's kernels included.
:::
