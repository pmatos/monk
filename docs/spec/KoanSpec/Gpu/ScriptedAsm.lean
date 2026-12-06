import VersoManual
import Koan.Gpu.ScriptedAsm
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Resuming mixed-dialect assembly" =>

:::moduleDocs (fingerprint := "1278494876023913011")
:::

:::readable Koan.Gpu.consumeAssembly Koan.Gpu.consumeAssembly_cursor (fingerprint := "16515474968473244655")
The selected operation provides its actual operands to the core responder. Its result vector is returned in the mixed dialect, and the same consumed-row and observed-prefix invariant holds at this machine frame.
:::

:::readable Koan.Gpu.tracedAssembly Koan.Gpu.mapResponse_sound Koan.Gpu.consumeAssembly_sound (fingerprint := "7229390817385729315")
A successful return has the same typed result, actions and final memory in the script and in the mixed-dialect relational semantics. An assembly fault has the same reason and observed prefix. A script that cannot answer the instruction remains a script diagnostic.
:::
