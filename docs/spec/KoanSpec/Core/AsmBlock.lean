import VersoManual
import Koan.Core.AsmBlock
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

#doc (Manual) "The assembly block and its effect declaration" =>

:::moduleDocs (fingerprint := "17109008107514641348")
:::

:::readable Koan.Core.AsmMemory Koan.Core.AsmEffect Koan.Core.AsmEffects Koan.Core.AsmBlock (fingerprint := "7058759328969019376")
A block holds its target, template, constraints, ordered clobbers and effect declaration. Its signature supplies the operand and result types. A numbered memory fits the same bound as the memory of a pointer.
:::

:::readable Koan.Core.AsmEffect.effect Koan.Core.AsmEffects.effects Koan.Core.AsmEffect.memories Koan.Core.AsmEffects.memories (fingerprint := "9385395752166877350")
An explicit declaration joins its individual effects. The empty declaration is pure. The conservative declaration permits every effect except control. Individual memory numbers are available to the layout checker.
:::

:::readable Koan.Core.AsmEffect.memoryArgs Koan.Core.AsmEffect.attr Koan.Core.AsmEffects.attr Koan.Core.AsmBlock.attrs Koan.Core.AsmEffect.read Koan.Core.AsmEffects.read Koan.Core.AsmBlock.read (fingerprint := "3986400628479131166")
Three quoted strings precede the clobber list and effect declaration. A memory effect takes numbered memories or the word for every memory. The reader checks the bounds and the order and types of these attributes.
:::

:::readable Koan.Core.AsmEffect.attr_writable Koan.Core.AsmEffects.attr_writable Koan.Core.AsmBlock.attrs_writable Koan.Core.AsmEffect.read_attr Koan.Core.AsmEffects.read_attr Koan.Core.AsmBlock.read_attrs Koan.Core.AsmBlock.attrs_of_read (fingerprint := "16980685337611016642")
Writing and reading recovers each block exactly. Conversely, writing a block accepted by the reader recovers the original attributes, all of which the text format can represent.
:::

:::readable Koan.Core.AsmCodec.readMemory Koan.Core.AsmCodec.readMemories Koan.Core.AsmCodec.readString (fingerprint := "2381704815866683223")
Attribute decoding checks that each explicit memory is a bounded integer, that a memory set is either numbered or universal, and that each target and clobber is a string.
:::

:::readable Koan.Core.AsmCodec.writableMap Koan.Core.AsmCodec.memoryArgs_writable Koan.Core.AsmCodec.mapM_read_map Koan.Core.AsmCodec.readMemory_int Koan.Core.AsmCodec.readMemories_args (fingerprint := "2183340306870326248")
Mapping the reader over freshly written attributes recovers each memory number and effect, and the mapped attribute lists are writable.
:::

:::readable Koan.Core.AsmCodec.map_of_read Koan.Core.AsmCodec.memory_of_read Koan.Core.AsmCodec.memories_of_read Koan.Core.AsmCodec.effect_of_read Koan.Core.AsmCodec.effects_of_read (fingerprint := "6311148358657864653")
The converse direction recovers the original attributes from each successful decode, first for memory sets, then for each effect and its enclosing list.
:::
