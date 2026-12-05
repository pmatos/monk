import VersoManual
import Koan.Execution.CallbackExchanges
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Matching completed declaration exchanges" =>

:::moduleDocs (fingerprint := "14731333822708887484")
:::

:::readable Koan.CallInteraction.CompletedEnd Koan.CallInteraction.AtExchange Koan.CallInteraction.Completed Koan.CallInteraction.completed_iff (fingerprint := "7900504534461142364")
A completed declaration either faults immediately, answers, calls a function that faults, or calls a function that returns and then completes the same declaration. The cases describe actual evaluator paths, with the fuel remaining after each callback.
:::

:::readable Koan.TraceEnd.Done.after Koan.CallInteraction.Response Koan.CallInteraction.Body Koan.CallInteraction.ExchangeRuns Koan.CallInteraction.TAllowed.resume (fingerprint := "2555235571726456530")
The response records what the world sees, while the callback body runs program instructions. Prefixing an observation preserves completion. A resumed exchange can replay its return and then its continuation with independently chosen source budgets.
:::

:::readable Koan.CallInteraction.Gate Koan.CallInteraction.Reach Koan.CallInteraction.Matches (fingerprint := "268941022277995964")
A guard relates phases and their current traced states. For an admitted request the source can select the corresponding function with the same translated arguments. Matching final responses agree on returned values, and matching faults preserve the refined prefix.
:::

:::readable Koan.CallInteraction.ReturnChoice Koan.CallInteraction.ReturnGuard Koan.CallInteraction.someUB_of_body Koan.CallInteraction.exchange_allowed (fingerprint := "14027410359085515065")
When a matching source callback return exists, the guard selects one whose exposed values and state admit the next response. A source fault inside the selected callback can explain the target’s longer prefix. Induction applies the same condition each time the suspended declaration reenters.
:::
