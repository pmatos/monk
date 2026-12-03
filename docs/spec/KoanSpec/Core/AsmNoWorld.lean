import VersoManual
import Koan.Core.AsmNoWorld
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Assembly without a supplied world" =>

:::moduleDocs (fingerprint := "7475758142388295166")
:::

:::readable Koan.Core.AsmProgram Koan.Core.asmNoWorld Koan.Core.asmNoWorldValues (fingerprint := "13289660637118264210")
Choose one keyed oracle for the entire computation. Each observable occurrence ranges over its permitted answers. A computation without a world forgets the trace after running, preserving the resulting values, memory effects and undefined behavior. Its value projection also hides the resulting state.
:::

:::readable Koan.Core.AsmOracle.keyed Koan.Core.asmNoWorld_of_path (fingerprint := "655781123582070611")
Equal keys identify the same answer across the run. Every legal path of a particular oracle contributes its return to the outcomes without a world.
:::
