import VersoManual
import Koan.Syntax.Global
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on globals, which renders
`Koan.Syntax.Global` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Globals: readable blocks" =>

:::moduleDocs (fingerprint := "4414664766701574280")
:::

:::readable Koan.Linkage Koan.InitPiece Koan.Global (fingerprint := "7375569617142219624")
*Definition: a global.* A global is an item that names a block of units
of one memory, live for the whole run, with its first contents
(ADR-2026-11-09-1546). It holds no koan value and states no type: its
initializer is units and addresses, as an assembler writes data and
relocations.

```grammar Koan.Linkage
\mathit{linkage}
internal \mathsf{internal}
exported \mathsf{exported}
```

```grammar Koan.InitPiece
\mathit{piece}
units \mathsf{units}~u^*
zeros \mathsf{zeros}~n
addr  \mathsf{addr}~s~k
```

```grammar Koan.Global
\mathit{global}
name,mem,size,align,const,linkage,init \begin{array}{l} \{\mathsf{name}~s,~\mathsf{mem}~n, \\ \enspace \mathsf{size}~z,~\mathsf{align}~a, \\ \enspace \mathsf{const}~b,~\mathsf{linkage}~\mathit{linkage}, \\ \enspace \mathsf{init}~\mathit{piece}^*\,\} \end{array}
```

The global $`s` has $`z` units of the memory $`n`, aligned to $`a` units.
Its initializer fills them in order from the first: $`\mathsf{units}~u^*`
gives units one by one, each the number its bits write;
$`\mathsf{zeros}~n` gives $`n` zero units; and $`\mathsf{addr}~s'~k`
gives the address of the global, defined function or external declaration
$`s'` in the same symbol table, plus $`k` units. It takes the units of one
pointer to the target's memory, which is memory 0 for a function or a
declaration. When $`b` holds, the global
is constant, and writing it is UB. Its linkage is $`\mathsf{internal}`,
seen by the module alone, or $`\mathsf{exported}`, seen by code that monk
did not compile too.
:::
