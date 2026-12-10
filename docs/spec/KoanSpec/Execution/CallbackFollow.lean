import VersoManual
import Koan.Execution.CallbackFollow
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Following a frame's moves through callbacks" =>

:::moduleDocs (fingerprint := "16533083407892286114")
:::

:::readable Koan.CallInteraction.CCfg.Allows Koan.CallInteraction.CCfg.Allows.ofUB (fingerprint := "904629374905369500")
A configuration allows a stream when it hits UB after acts that the stream first shows, refined, or when its paths that run out of fuel show, at every budget, a stream that the given one refines. UB after acts that a stream first shows, refined, allows that stream.
:::

:::readable Koan.CallInteraction.CCfg.Follows (fingerprint := "5727841492247009186")
A followed pair is a guarded pair whose frame runs ops that the traced layer's rules can follow: every op with no callee is monotone. A waiting declaration runs no op, so it needs nothing.
:::

:::readable Koan.CallInteraction.CCfg.Guard.stepDenote Koan.CallInteraction.CCfg.Guard.stepGoto (fingerprint := "1920260397386276864")
At a followed pair of frames, a nonterminator that runs its own rule and a terminator that jumps are each followed by the source's own rule: it gives an outcome whose results, acts and traced state the target's refine, or it hits UB after a prefix of the target's acts, in which case the source allows the target's stream. The successor pair is guarded: the frame guard holds there by the chosen continuation of the source.
:::
