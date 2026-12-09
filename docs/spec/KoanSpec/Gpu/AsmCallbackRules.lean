import VersoManual
import Koan.Gpu.AsmCallbackRules
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Admitting scripted runs with callbacks and assembly" =>

:::moduleDocs (fingerprint := "3588150622774354017")
:::

:::readable Koan.Gpu.AsmCallback.admitted (fingerprint := "3588150622774354017")
Take a path that the scripted world tree with callbacks and assembly reports. Its returned values and memory, its fault, its stuck end or its exhausted prefix occur in the observed callback runs with assembly, at the same budget and the same keyed oracle, with the whole nested trace. The trace consumes the script in order, one fitting word per visible act, assembly inside callbacks included. The module is unmarked: every external declaration it calls is unmarked, so no call runs the marked frame. A script that does not fit the run is reported to the user and gives no program outcome.
:::
