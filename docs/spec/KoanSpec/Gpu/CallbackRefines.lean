import VersoManual
import Koan.Gpu.CallbackRefines
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Replacing a core and GPU body refines every outcome through callbacks" =>

:::moduleDocs (fingerprint := "5219571586792658625")
:::

:::readable Koan.Gpu.Callback.replaceBody_refines (fingerprint := "5219571586792658625")
For combined core and GPU modules, the recorded answer determines the world's choice and the instruction rules have finitely many outcomes, and the hooks lift their rules with memory, the core's $`\mathsf{byval}` and $`\mathsf{sret}` copies included, so replacing a body refines every observed outcome of its callers, divergence included, under the guards and, until a black box can speak of a tail call (#293), with no such marker at the function that runs or the module's functions (`Core.copyFree`).
:::
