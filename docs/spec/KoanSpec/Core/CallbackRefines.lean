import VersoManual
import Koan.Core.CallbackRefines
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Replacing a core body refines every outcome through callbacks" =>

:::moduleDocs (fingerprint := "10519146292428535065")
:::

:::readable Koan.Core.Callback.replaceBody_refines (fingerprint := "10519146292428535065")
For the core dialect, the recorded answer determines the world's choice and the instruction rules have finitely many outcomes, and the core's $`\mathsf{byval}` and $`\mathsf{sret}` copies lift their rules with memory, so replacing a body refines every observed outcome of its callers, divergence included, under the guards and, until a black box can speak of a tail call (#293), with no such marker at the function that runs or the module's functions (`Core.copyFree`).
:::
