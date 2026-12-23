import VersoManual
import Koan.Execution.CallbackFollowCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The source follows a whole call that returns" =>

:::moduleDocs (fingerprint := "10900340723214118263")
:::

:::readable Koan.CallInteraction.CCfg.Guard.stepReturned (fingerprint := "10900340723214118263")
At a guarded pair of frames, a target's call that returns to its frame, the call of a function of the module or an exchange with the world, is followed by the source as a whole. The call's site selects the source's callee and compares the two dispatches. Either the source allows the target's acts followed by any stream, because its dispatch hits UB first, or `Keeps` selects a source step to the next program point whose successor the guard pairs with the target's frame after the call, with acts that the target's call refines.
:::
