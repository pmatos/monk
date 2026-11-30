import VersoManual
import Koan.Sum.Names
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on words and dialect sets, which renders
`Koan.Sum.Names` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Words and dialect sets: readable blocks" =>

:::moduleDocs (fingerprint := "13956767441212897851")
:::

:::readable Koan.wordDialect Koan.wordDialect_dot (fingerprint := "11586033300489568849")
*Definition: the dialect that a word names.* $`\mathrm{dialect}(w)` is the
part of the word $`w` before its first $`.`, and is undefined, written
$`\bot`, when $`w` holds no $`.`: a bare word, which is the core's.

$$`\mathrm{dialect}(n.w) = n \quad\text{when } n \text{ holds no } .`

So $`\mathrm{dialect}(\texttt{gpu.launch}) = \texttt{gpu}`,
$`\mathrm{dialect}(\texttt{toy.a.b}) = \texttt{toy}`, and a bare word names
no dialect. The theorem states the equation: a dialect's name, a $`.` and
any word make a word of that dialect.
:::

:::readable Koan.Attr.head? Koan.Attr.dialect? Koan.Attr.dialects Koan.Attr.dialectsAll Koan.Attr.dialect?_mem Koan.Attr.mem_dialectsAll (pin := Koan.Attr) (fingerprint := "7762525510387696586")
*Definition: the dialects of a type or an attribute.* The head of an
attribute is its word, or the word that an applied attribute applies; a
number, a float literal, a string and a symbol have none. A type belongs to the dialect of
its head, $`\mathrm{dialect}(\mathrm{head}(a))`, so $`\texttt{toy.vec(4, i32)}`
is a type of $`\texttt{toy}`.

$`\mathrm{dialects}(a)` lists the dialect of every word of $`a`, at any
depth: of a word, its dialect if it has one; of an applied attribute, the
dialect of its head and then those of its arguments, in order; of a number,
a float literal, a string or a symbol, none. The two theorems say that the dialect of a type
is among the dialects of its words, and that the dialects of a list of
attributes are those of its members.
:::

:::readable Koan.DialectName Koan.DialectSet (fingerprint := "9617102869407108905")
*Definition: a dialect's name and its dialect set.* A dialect other than
the core has a _name_, the word before the $`.` of each of its own words.
Every dialect has a _dialect set_ $`\mathrm{names}(d)`: the names of the
dialects that its words may name. A bare word is the core's, and every
dialect may write one, so the core's name is in no set.
:::

:::readable Koan.LawfulDialectSet (fingerprint := "3899383107816198392")
*Definition: a dialect whose words stay in its set.* The words of the
dialect $`d` name only dialects of its set when, for every op instance $`p`
and every valid type $`t`:

* $`\mathrm{dialect}(\mathrm{opname}(p))`, if defined, is in $`\mathrm{names}(d)`;
* every dialect of $`\mathrm{dialects}(a)`, for each attribute $`a` of
  $`\mathrm{opattrs}(p)`, is in $`\mathrm{names}(d)`;
* every dialect of $`\mathrm{dialects}(\mathrm{tyattr}(t))` is in
  $`\mathrm{names}(d)`;
* $`\mathrm{dialect}(k)`, if defined, is in $`\mathrm{names}(d)`, for
  every region kind $`k` that $`d` registers;
* $`\mathrm{dialect}(k)`, if defined, is in $`\mathrm{names}(d)`, for
  every kind of item $`k` that $`d` registers.

A sum reads each word with the dialect that the word names, so a word of
another dialect could not be read back. The core's set is empty, and the
section on the core's words shows that its words are bare. A dialect that
registers no region kind, or no kind of item, meets the last two laws by
default.
:::
