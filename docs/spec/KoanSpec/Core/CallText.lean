import VersoManual
import Koan.Core.CallText
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The syntax of a direct call's markers" =>

:::moduleDocs (fingerprint := "8070839810447783880")
:::

:::readable Koan.Core.byvalSiteAttr Koan.Core.decodeByvalSites Koan.Core.decodeCall (fingerprint := "8070839810447783880")
A direct call spells its callee as its first attribute, a symbol. At a call to a variadic declaration, markers `byval(i, @L)` may follow it, one for each extra operand that passes an aggregate by value: operand `i`, counted from zero, with the layout `@L`. An extra operand has no parameter to carry the marker, so the call carries it. The decoder reads the markers in order and admits nothing else after the callee, and no negative operand. Validation rejects a call that carries a marker until the marker's meaning lands (#53, stage 7b).
:::
