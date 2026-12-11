import VersoManual
import Koan.Execution.CallbackControl
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Matching one continuation" =>

:::moduleDocs (fingerprint := "6837503571677085801")
:::

:::readable Koan.CallInteraction.Next Koan.CallInteraction.Next.allowed Koan.CallInteraction.Following Koan.CallInteraction.following_iff (fingerprint := "16395241515063426711")
A completed jump, ordinary operation or returned call produces the next caller configuration. Installing a following path at that point prepends exactly the acts of the completed edge. A selected call can also finish the execution early by faulting.
:::

:::readable Koan.CallInteraction.Guarded Koan.CallInteraction.Keeps Koan.CallInteraction.Keeps.advance Koan.CallInteraction.Keeps.eq (fingerprint := "13422384356443869149")
A guard follows one matching source continuation whenever such a continuation exists. Other choices of a nondeterministic operation may disagree. Comparing identical states in one module satisfies this obligation by selecting the target transition itself.
:::
