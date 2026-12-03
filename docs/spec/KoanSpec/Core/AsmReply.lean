import VersoManual
import Koan.Core.AsmReply
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "Pointers in a keyed assembly answer" =>

:::moduleDocs (fingerprint := "16101249833328429027")
:::

:::readable Koan.Core.AsmRef Koan.Core.Ty.asmValue Koan.Core.AsmValue Koan.Core.AsmUnit Koan.Core.AsmAction Koan.Core.AsmAnswer (fingerprint := "18440672519601320646")
A keyed answer gives typed results and an ordered sequence of memory actions. Pointer values and stored fragments identify an existing program allocation or an allocation created earlier by this answer.
:::

:::readable Koan.Core.AsmRef.handle Koan.Core.AsmUnit.resolve Koan.Core.AsmAction.resolve Koan.Core.AsmValue.resolve (fingerprint := "14249345945550352432")
An existing allocation must already be accessible when the response starts. A fresh index counts allocation actions from the beginning of this response. Resolving each action in sequence makes a new allocation available to later stores and returned pointers. The current external handle can change between evaluations of the same key.
:::

:::readable Koan.Core.AsmRef.ptrHandle (fingerprint := "13677690137869037945")
A null provenance stays absent. A non-null reference resolves to the current handle of its allocation.
:::
