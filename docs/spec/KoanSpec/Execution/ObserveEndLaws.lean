import VersoManual
import Koan.Execution.ObserveEndLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the laws of the end of a return,
which renders `Koan.Execution.ObserveEndLaws` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "Laws of the end of a return: readable blocks" =>

:::moduleDocs (fingerprint := "15792702733412948124")
:::

:::readable Koan.Renaming.ptr_id Koan.Renaming.id_covers (fingerprint := "7028788498025927560")
*Theorem: the identity renaming.* Under the identity, a pointer is seen as
itself, or as poison when it is dangling, and the identity covers every
pointer.
:::

:::readable Koan.Memory.Block.OptSeenIn.freed_eq Koan.Renaming.ptr_comp Koan.Renaming.Covers.comp Koan.HasPtrs.map_comp_le (fingerprint := "10939008680031015094")
*Theorem: two renamings in turn.* Two allocations seen in each other are
both freed or neither is. So when $`R_1` renames only allocations whose
images in $`M` are freed just when they are in $`S`, and covers $`p`:

$$`(R_1;R_2)^{S}_n(p) = \mathsf{poison} \quad\text{or}\quad (R_1;R_2)^{S}_n(p) = R_2^{M}_n(R_1^{S}_n(p))`

and $`R_1;R_2` covers $`p` when $`R_2` covers its image. Replacing the
pointers of a value that $`R_1` covers by $`(R_1;R_2)^S` refines less than
replacing them by $`R_1^S`, then $`R_2^M`.
:::

:::readable Koan.Memory.Block.OptSeenIn.some_left Koan.Memory.Block.OptSeenIn.trans (fingerprint := "16645390539758106059")
*Theorem: seeing allocations is transitive.* An allocation that is a block
is seen in a block. An allocation seen in a second, which is seen in a
third, is seen in the third, when replacing its units' pointers by $`f_3`
refines less than replacing them by $`f_1`, then $`f_2`.
:::

:::readable Koan.End.isRefinedBy_refl Koan.End.isRefinedBy_trans (fingerprint := "16032868023224029504")
*Theorem: refinement of the ends of returns is a preorder.* The identity
shows an end in itself. When $`R_1` shows $`s` in $`m` and $`R_2` shows
$`m` in $`t`, $`R_1;R_2` shows $`s` in $`t`, when refinement of the
returned values is transitive.
:::

:::readable Koan.End.isRefinedBy_iff_vals (fingerprint := "1049922760866542461")
*Theorem: with no roots, the values decide.* When the
source returns no pointer, exports no global and nothing escaped:

$$`\langle \vec{v}, S, [], []\rangle \sqsubseteq \langle \vec{v}', S', E', G'\rangle \iff \vec{v} \sqsubseteq \vec{v}' \land E' = [] \land G' = []`

So M0's runs, which return no pointer and show no event, keep their
refinement.
:::
