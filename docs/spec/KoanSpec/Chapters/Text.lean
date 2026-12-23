import VersoManual
import Koan
import KoanSpecSite.ReadableElab
import KoanSpec.ReadableDocs

open Verso.Genre Manual
open KoanSpecSite

set_option pp.rawOnError true

/-!
The chapter on the text format of the koan specification, which
`KoanSpec.lean` includes after the chapter on callbacks. It is a document of
its own so that `KoanSpec.lean` keeps within the file-size budget
(ADR-2026-10-28-0724). Each section renders one module of `lean/Koan`.
-/

#doc (Manual) "Text format" =>

{includeReadable "." Koan.Text.Lexical "Tokens" KoanSpec.Text.Lexical (level := 1)}

{includeReadable "." Koan.Text.Grammar "Grammar" KoanSpec.Text.Grammar (level := 1)}

{includeReadable "." Koan.Text.LayoutLaws "The data layout's text, proved" KoanSpec.Text.LayoutLaws (level := 1)}

{includeReadable "." Koan.Text.GlobalText "Globals in text" KoanSpec.Text.GlobalText (level := 1)}

{includeReadable "." Koan.Text.GlobalLaws "Globals in text, proved" KoanSpec.Text.GlobalLaws (level := 1)}

{includeReadable "." Koan.Core.TypeText "The core types in text" KoanSpec.Core.TypeText (level := 1)}

{includeReadable "." Koan.Core.Text "The core dialect in text" KoanSpec.Core.Text (level := 1)}

{includeReadable "." Koan.Core.AllocaText "Stack allocation in text" KoanSpec.Core.AllocaText (level := 1)}

{includeReadable "." Koan.Core.LoadText "Loads in text" KoanSpec.Core.LoadText (level := 1)}

{includeReadable "." Koan.Core.StoreText "Stores in text" KoanSpec.Core.StoreText (level := 1)}

{includeReadable "." Koan.Core.MemCopyText "Copies and moves in text" KoanSpec.Core.MemCopyText (level := 1)}

{includeReadable "." Koan.Core.MemSetText "Fills in text" KoanSpec.Core.MemSetText (level := 1)}

{includeReadable "." Koan.Core.PtrIntText "Pointers as integers in text" KoanSpec.Core.PtrIntText (level := 1)}

{includeReadable "." Koan.Core.FieldAddrText "Field addresses in text" KoanSpec.Core.FieldAddrText (level := 1)}

{includeReadable "." Koan.Core.GlobalAddrText "Addresses of globals in text" KoanSpec.Core.GlobalAddrText (level := 1)}

{includeReadable "." Koan.Core.FuncAddrText "Addresses of functions in text" KoanSpec.Core.FuncAddrText (level := 1)}

{includeReadable "." Koan.Core.TextSamples "The core dialect's text, checked" KoanSpec.Core.TextSamples (level := 1)}

{includeReadable "." Koan.Core.FloatText "Float constants in text" KoanSpec.Core.FloatText (level := 1)}

{includeReadable "." Koan.Core.RoundingText "The rounding mode in text" KoanSpec.Core.RoundingText (level := 1)}

{includeReadable "." Koan.Core.FloatOpText "Float arithmetic in text" KoanSpec.Core.FloatOpText (level := 1)}

{includeReadable "." Koan.Text.Print "The canonical printer" KoanSpec.Text.Print (level := 1)}

{includeReadable "." Koan.Text.SigAttrs "The attributes of a signature" KoanSpec.Text.SigAttrs (level := 1)}

{includeReadable "." Koan.Text.RoundTrip "Round trips" KoanSpec.Text.RoundTrip (level := 1)}

{includeReadable "." Koan.Core.TypeTextLaws "The core types in text are lawful" KoanSpec.Core.TypeTextLaws (level := 1)}

{includeReadable "." Koan.Core.AllocaTextLaws "Stack allocation reads back" KoanSpec.Core.AllocaTextLaws (level := 1)}

{includeReadable "." Koan.Core.LoadTextLaws "Loads read back" KoanSpec.Core.LoadTextLaws (level := 1)}

{includeReadable "." Koan.Core.StoreTextLaws "Stores read back" KoanSpec.Core.StoreTextLaws (level := 1)}

{includeReadable "." Koan.Core.MemCopyTextLaws "Copies and moves read back" KoanSpec.Core.MemCopyTextLaws (level := 1)}

{includeReadable "." Koan.Core.MemSetTextLaws "Fills read back" KoanSpec.Core.MemSetTextLaws (level := 1)}

{includeReadable "." Koan.Core.FloatOpTextLaws "The float ops read back" KoanSpec.Core.FloatOpTextLaws (level := 1)}

{includeReadable "." Koan.Core.TextLaws "The core dialect's text is lawful" KoanSpec.Core.TextLaws (level := 1)}

{includeReadable "." Koan.Core.TextAttrLaws "Core attribute decoding laws" KoanSpec.Core.TextAttrLaws (level := 1)}

{includeReadable "." Koan.Core.IndirectCallTextLaws "Indirect call signatures read back" KoanSpec.Core.IndirectCallTextLaws (level := 1)}

{includeReadable "." Koan.Core.IndirectCallText "The syntax of indirect calls" KoanSpec.Core.IndirectCallText (level := 1)}

{includeReadable "." Koan.Core.CallTextLaws "A direct call's markers read back" KoanSpec.Core.CallTextLaws (level := 1)}

{includeReadable "." Koan.Core.CallText "The syntax of a direct call's markers" KoanSpec.Core.CallText (level := 1)}

{includeReadable "." Koan.Core.FloatTextLaws "Float constants read back" KoanSpec.Core.FloatTextLaws (level := 1)}

{includeReadable "." Koan.Text.Lex "The parser" KoanSpec.Text.Lex (level := 1)}

{includeReadable "." Koan.Text.ReadTree "The grammar’s syntax tree" KoanSpec.Text.ReadTree (level := 1)}

{includeReadable "." Koan.Text.Read "Reading the grammar" KoanSpec.Text.Read (level := 1)}

{includeReadable "." Koan.Text.ReadLocs "Reading the location table and the module" KoanSpec.Text.ReadLocs (level := 1)}

{includeReadable "." Koan.Text.Decode "Decoding" KoanSpec.Text.Decode (level := 1)}

{includeReadable "." Koan.Text.Example "Example" KoanSpec.Text.Example (level := 1)}

{includeReadable "." Koan.Text.Tokens "Lexing printed text" KoanSpec.Text.Tokens (level := 1)}

{includeReadable "." Koan.Text.LexNumbers "Digits and their values" KoanSpec.Text.LexNumbers (level := 1)}

{includeReadable "." Koan.Text.LexTokens "Maximal munch" KoanSpec.Text.LexTokens (level := 1)}

{includeReadable "." Koan.Text.LexStrings "Escapes and quoted symbols" KoanSpec.Text.LexStrings (level := 1)}

{includeReadable "." Koan.Text.LexFloats "Reading printed float literals" KoanSpec.Text.LexFloats (level := 1)}

{includeReadable "." Koan.Text.LexLayout "Spaces, line feeds and lists" KoanSpec.Text.LexLayout (level := 1)}

{includeReadable "." Koan.Text.LexPrint "Attributes, locations and names" KoanSpec.Text.LexPrint (level := 1)}

{includeReadable "." Koan.Text.LexWritable "Tokens that can be written" KoanSpec.Text.LexWritable (level := 1)}

{includeReadable "." Koan.Text.LexFunc "A function's signature lexed" KoanSpec.Text.LexFunc (level := 1)}

{includeReadable "." Koan.Text.LexModule "Ops, functions and the module" KoanSpec.Text.LexModule (level := 1)}

{includeReadable "." Koan.Text.LexWellFormed "Writable tokens" KoanSpec.Text.LexWellFormed (level := 1)}

{includeReadable "." Koan.Text.Tree "The tree that the grammar reads" KoanSpec.Text.Tree (level := 1)}

{includeReadable "." Koan.Text.ReadAttrs "The grammar step" KoanSpec.Text.ReadAttrs (level := 1)}

{includeReadable "." Koan.Text.ReadDefs "Definitions and successors read back" KoanSpec.Text.ReadDefs (level := 1)}

{includeReadable "." Koan.Text.ReadParams "Parameters and results read back" KoanSpec.Text.ReadParams (level := 1)}

{includeReadable "." Koan.Text.ReadOps "Ops read back" KoanSpec.Text.ReadOps (level := 1)}

{includeReadable "." Koan.Text.ReadBlocks "Blocks and regions read back" KoanSpec.Text.ReadBlocks (level := 1)}

{includeReadable "." Koan.Text.ReadFunc "A function read back" KoanSpec.Text.ReadFunc (level := 1)}

{includeReadable "." Koan.Text.ReadTable "The location table read back" KoanSpec.Text.ReadTable (level := 1)}

{includeReadable "." Koan.Text.ReadHeaders "Reading the module headers" KoanSpec.Text.ReadHeaders (level := 1)}

{includeReadable "." Koan.Text.ReadModule "The module read back" KoanSpec.Text.ReadModule (level := 1)}

{includeReadable "." Koan.Text.DecodeScope "The decoding step" KoanSpec.Text.DecodeScope (level := 1)}

{includeReadable "." Koan.Text.DecodeBlocks "Blocks and ops decoded back" KoanSpec.Text.DecodeBlocks (level := 1)}

{includeReadable "." Koan.Text.DecodeFuncItem "A function's item and an external declaration decoded back" KoanSpec.Text.DecodeFuncItem (level := 1)}

{includeReadable "." Koan.Text.DecodeModule "The module decoded back" KoanSpec.Text.DecodeModule (level := 1)}

{includeReadable "." Koan.Text.PrintParse "The round trip, proved" KoanSpec.Text.PrintParse (level := 1)}

{includeReadable "." Koan.Text.LexAccepted "What the lexer accepts" KoanSpec.Text.LexAccepted (level := 1)}

{includeReadable "." Koan.Text.ReadAccepted "What the grammar accepts" KoanSpec.Text.ReadAccepted (level := 1)}

{includeReadable "." Koan.Text.ReadAcceptedBlocks "Accepted ops, blocks and regions" KoanSpec.Text.ReadAcceptedBlocks (level := 1)}

{includeReadable "." Koan.Text.ReadAcceptedItems "Accepted items" KoanSpec.Text.ReadAcceptedItems (level := 1)}

{includeReadable "." Koan.Text.ReadAcceptedModule "An accepted location table" KoanSpec.Text.ReadAcceptedModule (level := 1)}

{includeReadable "." Koan.Text.DecodeAcceptedScope "What the first pass accepts" KoanSpec.Text.DecodeAcceptedScope (level := 1)}

{includeReadable "." Koan.Text.DecodeAccepted "What the second pass accepts" KoanSpec.Text.DecodeAccepted (level := 1)}

{includeReadable "." Koan.Text.DecodeAcceptedFunc "A function and an external declaration as decoded" KoanSpec.Text.DecodeAcceptedFunc (level := 1)}

{includeReadable "." Koan.Text.DecodeAcceptedModule "What decoding accepts" KoanSpec.Text.DecodeAcceptedModule (level := 1)}

{includeReadable "." Koan.Text.ParseWellFormed "Parsed modules are well formed" KoanSpec.Text.ParseWellFormed (level := 1)}
