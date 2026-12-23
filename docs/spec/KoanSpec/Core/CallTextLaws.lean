import VersoManual
import Koan.Core.CallTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "A direct call's markers read back" =>

:::moduleDocs (fingerprint := "13402284485006348344")
:::

:::readable Koan.Core.decodeByvalSites_map Koan.Core.decodeByvalSites_eq Koan.Core.decodeCall_attrs Koan.Core.decodeCall_eq Koan.Core.byvalSiteAttrs_writable (fingerprint := "5838363250314998656")
Printing a direct call gives precisely the attributes that its decoder accepts: the callee's symbol, then its markers in order. Successful decoding identifies the callee and the markers, and those attributes can be written as Koan text.
:::
