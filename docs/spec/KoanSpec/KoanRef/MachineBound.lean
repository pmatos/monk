import VersoManual
import KoanRef.MachineBound
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A whole run under one call that is not a tail call" =>

:::moduleDocs (fingerprint := "6074575371370077291")
:::

:::readable KoanRef.Machine.Pause.KeepsChain.advance KoanRef.Machine.ChainReaches KoanRef.Machine.chainReaches_stack KoanRef.Machine.chainReaches_chain KoanRef.Machine.chainReaches_reaches (fingerprint := "2026782736486998311")
*Theorem: a whole run under one call that is not a tail call keeps the
callers.* `ChainReaches` follows the machine's actual steps from a chain
state and stops before the first pause that returns (`PopIn`). The stack is
not a premise of a step: `chainReaches_stack` derives that every state the
relation reaches has the stack the run started with, and
`chainReaches_chain` that it runs a chain state.
`chainReaches_reaches` places every such state in the machine's `Reaches`.
:::
