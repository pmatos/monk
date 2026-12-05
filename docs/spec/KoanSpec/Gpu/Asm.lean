import VersoManual
import Koan.Gpu.Asm
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly sites in a mixed module" =>

:::moduleDocs (fingerprint := "13922136163044937439")
:::

:::readable Koan.Gpu.Assembly Koan.Gpu.assembly? Koan.Gpu.opAssembly (fingerprint := "13922136163044937439")
The mixed core and GPU operation is an assembly site precisely for the core assembly constructor. Its witness recovers the block, parameter types and result types at the instruction from which the machine suspended.
:::
