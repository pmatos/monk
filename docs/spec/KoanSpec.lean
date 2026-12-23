import VersoManual
import Koan
import KoanSpecSite.ReadableElab
import KoanSpec.ReadableDocs
import KoanSpec.Chapters.Execution
import KoanSpec.Chapters.Memory
import KoanSpec.Chapters.Traces
import KoanSpec.Chapters.Callbacks
import KoanSpec.Chapters.AsmCallbacks
import KoanSpec.Chapters.Text
import KoanSpec.Chapters.Gpu

open Verso.Genre Manual
open KoanSpecSite

set_option pp.rawOnError true

#doc (Manual) "The koan specification" =>

koan is the intermediate representation of monk, a compiler toolchain in the
spirit of LLVM. This document is koan's specification, version 0. It covers
the M0 core: integers of any width from 1 to 16,777,215, arithmetic,
bitwise ops and shifts, comparison and selection, width changes, `freeze`
and the constant `poison`, branches with block arguments, calls and
return.

The specification is literate Lean (ADR-2026-11-05-2012). Its formal content
is the Lean definitions of the package `koan` in the repository's `lean/`
directory, and the prose beside them explains them. This document renders
both from the same source on every change, so the readable specification
cannot drift from the formal one. Where the two seem to disagree, the Lean
definitions are normative.

Some sections show each Lean declaration as a readable block: what it says,
in words and in mathematical notation, in the style of the WebAssembly
specification. The Lean, with its statements and proofs, is hidden under
each block and opens with a click. The build checks every block against the
Lean it explains, and fails when the Lean changes under it
(ADR-2026-11-05-2012).

Readable blocks use the notation of the WebAssembly specification.
$`A ::= B \mid C` gives the alternatives of $`A`, one per row of a grammar
box, and a box whose first alternative is $`\dots` continues the
alternatives of the boxes above it. $`A^?` is an optional $`A`, and $`A^*`
a possibly empty sequence of $`A`. A subscript, as in $`\mathsf{add}_N`,
gives the width in bits of the integers that an op works on, and
$`\mathsf{i}N` is the type of $`N`-bit integers. $`\epsilon` is the empty
sequence, and $`|s|` the length of the sequence $`s`.

Validation, as in the WebAssembly specification, is written with inference
rules. A rule $`\frac{P_1 \quad \dots \quad P_n}{J}` says that when its
premises $`P_1, \dots, P_n`, above the line, hold, its conclusion $`J`,
below the line, holds; a rule with no premise holds outright. A relation
given by rules is the least one that they close. A judgement such as
$`C \vdash f~\text{valid}` says that $`f` is valid in the context $`C`.

The chapters follow the WebAssembly specification:

* _Abstract syntax_ gives the terms of koan: dialects, types, ops, blocks,
  functions, modules and locations, and the ops of the core dialect.
* _Validation_ gives the rules that decide which terms are koan programs,
  and the check that decides them, which `koan-ref validate` runs.
* _Execution_ explains poison and immediate UB in plain words, then gives
  what a run can end with, what a function shows to an observer, the
  refinement relation that defines correctness, and how each op treats
  poison. It then gives the interpreter, the execution rules of every
  core op with the proofs that they meet the poison obligations, the
  exhaustive, scripted and sampled modes that `koan-ref run` walks, and
  the proofs about runs: fuel monotonicity, progress, no stuck path, the
  space promise of proper tail calls on `koan-ref`'s machine, and
  refinement through calls.
* _Memory_ gives koan's model of memory: allocations as logical blocks of
  abstract units, pointers with provenance, and the accesses that load,
  store, allocate and free, with the laws they obey. It then gives the
  memories of a run, with a frame for each call, the memory effect, the
  state layer that adds memory to a way of computing, the runs with
  memory of a function, and what an op that declares no effect on a memory
  must leave of it.
* _Text format_ gives koan's one canonical text: its tokens, its grammar,
  the printer that fixes its layout, the round-trip properties, and the
  parser, with the proofs that parsing a printed well-formed module gives
  it back and that every module the parser gives is well formed.
* _Sums of dialects_ gives how the ops and types of several dialects
  combine in one module, routed by the prefix of each word, how an
  extension joins a sum that holds what it depends on, and proves that the
  round trip and the poison obligations hold for the sum.
* _The GPU dialect_ gives `gpu`, the second dialect in tree, shaped like a
  GPU kernel language: its ops, which ask the work-item that runs a kernel
  for its ids and sizes, their text and rules, and the proof that the round
  trip holds for the sum of the core and `gpu`.

koan is built from dialects, so that it can reach any kind of hardware
(ADR-2026-10-29-2016). Every definition below is written once for every
dialect, and the core dialect of M0 is its first instance. Each op family
of the core dialect has its execution rules, and the proofs of its
obligations, in sections of their own. The decisions behind the
definitions are architecture decision records (ADRs), cited by their ids,
such as ADR-2026-10-29-2014. Each citation links to the ADR in the
appendix, which holds every ADR.

# Abstract syntax

The abstract syntax is parameterized over the dialect. A dialect supplies its
op instances and its types; a module of any dialect is made of the same
functions, blocks and ops.

{includeReadable "." Koan.Prelude "Equality of names and numbers" KoanSpec.Prelude (level := 2)}

{includeReadable "." Koan.Syntax.Dialect "Dialects" KoanSpec.Syntax.Dialect (level := 2)}

{includeReadable "." Koan.Syntax.Location "Locations" KoanSpec.Syntax.Location (level := 2)}

{includeReadable "." Koan.Syntax.Module "Modules, functions, blocks and ops" KoanSpec.Syntax.Module (level := 2) (more := KoanSpec.Syntax.ModuleItems)}

{includeReadable "." Koan.Syntax.FuncAttrs "A signature's attributes" KoanSpec.Syntax.FuncAttrs (level := 2)}

{includeReadable "." Koan.Syntax.Layout "Data layouts" KoanSpec.Syntax.Layout (level := 2)}

{includeReadable "." Koan.Syntax.Global "Globals" KoanSpec.Syntax.Global (level := 2)}

{includeReadable "." Koan.Syntax.Aggregate "Aggregates' layouts" KoanSpec.Syntax.Aggregate (level := 2)}

{includeReadable "." Koan.Core.Types "Core types" KoanSpec.Core.Types (level := 2)}

{includeReadable "." Koan.Core.Rounding "Rounding modes" KoanSpec.Core.Rounding (level := 2)}

{includeReadable "." Koan.Core.OpAttrs "Core op attributes" KoanSpec.Core.OpAttrs (level := 2)}

{includeReadable "." Koan.Core.Ops "Core ops" KoanSpec.Core.Ops (level := 2)}

{includeReadable "." Koan.Core.Signature "Core signatures" KoanSpec.Core.Signature (level := 2)}

# Validation

{includeReadable "." Koan.Validation.Scope "Scope and symbols" KoanSpec.Validation.Scope (level := 2)}

{includeReadable "." Koan.Validation.Dominance "Dominance" KoanSpec.Validation.Dominance (level := 2)}

{includeReadable "." Koan.Validation.Layout "The data layout's rules" KoanSpec.Validation.Layout (level := 2)}

{includeReadable "." Koan.Validation.Global "A global's rules" KoanSpec.Validation.Global (level := 2)}

{includeReadable "." Koan.Validation.LocTable "The location table's rule" KoanSpec.Validation.LocTable (level := 2)}

{includeReadable "." Koan.Validation.AllBlocks "Where a block sits" KoanSpec.Validation.AllBlocks (level := 2)}

{includeReadable "." Koan.Validation.Signature "A function's signature" KoanSpec.Validation.Signature (level := 2)}

{includeReadable "." Koan.Validation.Rules "The general rules" KoanSpec.Validation.Rules (level := 2) (more := KoanSpec.Validation.RulesMore)}

{includeReadable "." Koan.Core.FieldShape "A field's units and alignment" KoanSpec.Core.FieldShape (level := 2)}

{includeReadable "." Koan.Core.Validation "Core rules" KoanSpec.Core.Validation (level := 2)}

{includeReadable "." Koan.Core.SigAttrs "The core's signature markers" KoanSpec.Core.SigAttrs (level := 2)}

{includeLiterate "." Koan.Core.TailCallAggregates "The classes of an aggregate passed by value" (level := 2)}

{includeLiterate "." Koan.Core.TailCallRule "The rules of a tail call" (level := 2)}

{includeReadable "." Koan.Core.Rejects "A rejected function" KoanSpec.Core.Rejects (level := 2)}

{includeReadable "." Koan.Validation.Check "The validation check" KoanSpec.Validation.Check (level := 2)}

{includeReadable "." Koan.Validation.Tables "Tables" KoanSpec.Validation.Tables (level := 2)}

{includeReadable "." Koan.Validation.Search "Searching a graph" KoanSpec.Validation.Search (level := 2)}

{includeReadable "." Koan.Validation.Graph "Reachability and dominance, decided" KoanSpec.Validation.Graph (level := 2)}

{includeReadable "." Koan.Validation.CheckOps "Checking ops" KoanSpec.Validation.CheckOps (level := 2)}

{includeReadable "." Koan.Validation.CheckFuncs "Checking functions" KoanSpec.Validation.CheckFuncs (level := 2)}

{includeReadable "." Koan.Validation.CheckExtern "Checking external declarations" KoanSpec.Validation.CheckExtern (level := 2)}

{includeReadable "." Koan.Validation.CheckLayout "Checking the data layout" KoanSpec.Validation.CheckLayout (level := 2)}

{includeReadable "." Koan.Validation.CheckGlobal "Checking globals" KoanSpec.Validation.CheckGlobal (level := 2)}

{includeReadable "." Koan.Validation.CheckModule "Checking modules" KoanSpec.Validation.CheckModule (level := 2)}

{includeReadable "." Koan.Core.Check "The core dialect's rules, decided" KoanSpec.Core.Check (level := 2)}

{include 1 KoanSpec.Chapters.Execution}

{include 1 KoanSpec.Chapters.Memory}

{include 1 KoanSpec.Chapters.Traces}

{include 1 KoanSpec.Chapters.Callbacks}

{include 1 KoanSpec.Chapters.AsmCallbacks}

{include 1 KoanSpec.Chapters.Text}

# Sums of dialects

A module that holds the ops of several dialects is a module of their sum,
built one dialect at a time on the core (ADR-2026-11-09-1543,
ADR-2026-11-09-2306). Every word says which dialect it belongs to, by its
prefix, and the sum reads each word with that dialect. An extension is
written over the dialects it depends on, and joins a sum that holds them,
and more, by a lift through an inclusion of types (ADR-2026-11-09-2306), so
extensions written apart combine in one sum.

{includeReadable "." Koan.Sum.Names "Words and dialect sets" KoanSpec.Sum.Names (level := 2)}

{includeReadable "." Koan.Core.Names "The core's words are bare" KoanSpec.Core.Names (level := 2)}

{includeReadable "." Koan.Validation.DialectSet "A module's dialect set" KoanSpec.Validation.DialectSet (level := 2)}

{includeReadable "." Koan.Validation.Nest "The module of a nested table" KoanSpec.Validation.Nest (level := 2)}

{includeReadable "." Koan.Sum.Dialect "The sum of dialects" KoanSpec.Sum.Dialect (level := 2)}

{includeReadable "." Koan.Sum.TextLaws "The text of a sum" KoanSpec.Sum.TextLaws (level := 2)}

{includeReadable "." Koan.Sum.PoisonLaws "A sum's poison obligations" KoanSpec.Sum.PoisonLaws (level := 2)}

{includeReadable "." Koan.Sum.EffectLaws "A sum's effect obligations" KoanSpec.Sum.EffectLaws (level := 2)}

{includeReadable "." Koan.Sum.AddressLaws "A sum's address obligations" KoanSpec.Sum.AddressLaws (level := 2)}

{includeReadable "." Koan.Sum.Inclusion "Inclusions of types" KoanSpec.Sum.Inclusion (level := 2)}

{includeReadable "." Koan.Sum.Lift "Lifting an extension" KoanSpec.Sum.Lift (level := 2)}

{includeReadable "." Koan.Sum.LiftTextLaws "The text of a lift" KoanSpec.Sum.LiftTextLaws (level := 2)}

{includeReadable "." Koan.Sum.LiftPoisonLaws "A lift's poison obligations" KoanSpec.Sum.LiftPoisonLaws (level := 2)}

{includeReadable "." Koan.Sum.LiftEffectLaws "A lift's effect obligations" KoanSpec.Sum.LiftEffectLaws (level := 2)}

{includeReadable "." Koan.Sum.TotalLaws "Totality of a sum and a lift" KoanSpec.Sum.TotalLaws (level := 2)}

{includeReadable "." Koan.Sum.MonotoneLaws "Monotonicity of a sum and a lift" KoanSpec.Sum.MonotoneLaws (level := 2)}

{includeReadable "." Koan.Sum.MemPoisonLaws "Poison of a sum and a lift, with memory" KoanSpec.Sum.MemPoisonLaws (level := 2)}

{includeReadable "." Koan.Sum.RunLaws "Runs of a sum, op by op" KoanSpec.Sum.RunLaws (level := 2)}

{includeReadable "." Koan.Sum.Pointers "The pointers of a sum's values" KoanSpec.Sum.Pointers (level := 2)}

{includeReadable "." Koan.Sum.Trace "The traced semantics of a sum" KoanSpec.Sum.Trace (level := 2)}

{include 1 KoanSpec.Chapters.Gpu}

# Architecture decision records
%%%
tag := "adrs"
file := "adrs"
number := false
htmlToc := false
%%%

An architecture decision record, or ADR, records one decision about koan or
monk: what was decided, why, and what it costs. This appendix holds every
ADR in the repository's `docs/adrs/` directory, one page each, rendered from
its Markdown file when this document is built, so it matches the commit
named at the foot of each page.

An ADR's id is the UTC time it was written, and the spec and the ADRs cite
it as `ADR-` followed by the id, such as ADR-2026-10-30-1329, which also says
how ids stay unique. Every citation links to the ADR's page. An accepted
ADR is edited in place when its decision changes, and git keeps its
history. A deleted ADR's id is never used again.
