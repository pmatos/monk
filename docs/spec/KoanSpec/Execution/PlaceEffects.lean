import VersoManual
import Koan.Execution.PlaceEffects
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the effects at a signature's places,
which renders `Koan.Execution.PlaceEffects` (#53, stage 3d-1). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "The effects at a signature's places: readable blocks" =>

:::moduleDocs (fingerprint := "4493282583426591091")
:::

:::readable Koan.LawfulDialectPlaces Koan.LawfulDialectPlaces.of_hooksDefault (pin := Koan.NoUB) (pin := Koan.DialectEffects.placeEffects) (fingerprint := "8986438030763368482")
*Definition and theorem: the obligations on a signature's places.* In a
dialect lawful at the places of a signature at given memories, a place
that leaves out may-UB has hooks that never end in UB: making its slot,
giving its argument and leaving its result. A place that leaves out may
produce poison gives no poison on operands with none. A dialect whose
hooks do nothing meets both, whatever its places declare.
:::

:::readable Koan.signatureEffectsOf_head_noUB Koan.signatureEffectsOf_head_noPoison Koan.signatureEffectsOf_head_noMemory (pin := Koan.signatureEffectsOf) (pin := Koan.DialectEffects.placeEffects) (fingerprint := "7516828787150784072")
*Theorems: the head of a signature.* The effects of a signature are the
effects of each of its places, joined; and a joined set leaves out may-UB,
may produce poison or touches no memory exactly when each of its parts
does. So when the whole signature leaves one out, the first place does.
:::

:::readable Koan.SlotsClean Koan.SlotsClean.tail Koan.SlotsClean.headD (pin := Koan.DVals.Clean) (fingerprint := "5949165054648743868")
*Definition and theorems: clean result slots.* A list of result slots is
clean when each slot that is made holds a clean value. The tail of a clean
list is clean, and a clean value at the head leaves the tail clean.
:::

:::readable Koan.Effects.TouchesNoMemory_empty Koan.signatureEffectsOf_of_empty Koan.Func.signatureEffects_of_empty (pin := Koan.Effects.TouchesNoMemory) (pin := Koan.signatureEffectsOf) (fingerprint := "3448907499210211311")
*Theorems: places that declare nothing.* The empty set of effects touches
no memory. So a signature whose places all declare the empty set has no
signature effects, and neither has a function each of whose places
declares it: a core function with no `byval` or `sret` marker keeps the
summary of its ops alone.
:::

:::readable Koan.LawfulDialectPlaces.of_memHooksDefault (pin := Koan.LawfulDialectPlaces) (pin := Koan.MemHooksDefault) (fingerprint := "11957725155558799294")
*Theorem: the obligations from the default call hooks.* When a dialect's
call hooks do the defaults at every naming of its memories, it is lawful at
the places of every naming, since doing nothing never ends in UB and never
makes poison.
:::
