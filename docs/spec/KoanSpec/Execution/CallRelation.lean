import VersoManual
import Koan.Execution.CallRelation
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on relating two calls place by place,
which renders `Koan.Execution.CallRelation` (ADR-2026-11-05-2012). Each
block explains declarations of that module and pins their fingerprint; the
build fails when the Lean changes under it.
-/

#doc (Manual) "Relating two calls place by place: readable blocks" =>

:::moduleDocs (fingerprint := "6239010400994321667")
:::

:::readable Koan.BindRelation Koan.HooksRelated Koan.HooksRelated.of_default (fingerprint := "14928698137829466168")
*Definitions: a relation that binds keep, and one that relates the
places.* Let $`R` relate the computations of two monads, each of a value of
the same type. $`R` is _kept by binds_ when it relates $`\mathrm{pure}~a`
to $`\mathrm{pure}~a` for every $`a`, and relates $`x \mathbin{>\!\!>\!\!=} f`
to $`y \mathbin{>\!\!>\!\!=} g` whenever it relates $`x` to $`y` and
$`f\,a` to $`g\,a` for every $`a`.

$`R` _relates a dialect's places_ when, for each place of a signature, it
relates what $`\mathrm{resultSlot}`, $`\mathrm{enterArg}` and
$`\mathrm{leaveResult}` do there in the first monad to what they do in the
second, on the same inputs. A relation kept by binds relates the places
when both monads keep the
{ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[defaults],
since it relates $`\mathrm{pure}~a` to itself.
:::

:::readable Koan.HooksRelated.resultSlots Koan.HooksRelated.enterArgs Koan.HooksRelated.leaveResults (fingerprint := "17564809906415365086")
*Theorem: the places in order.* A relation kept by binds that relates a
dialect's places relates the slots that a call makes, the arguments that
its callee receives and the results that it gives, in the two monads, on
the same attributes, types and values: each is a sequence of the places,
built by binds and a pure list.
:::

:::readable Koan.Func.callWith_related Koan.Func.tailBody_related (fingerprint := "2664974509193367097")
*Theorem: two calls, related.* Let $`R` relate two monads and $`Q` the
two monads of computations that may be stuck over them. Suppose $`R` is
kept by binds and relates the dialect's places; $`Q` is kept by binds,
relates a check to itself, relates the lifts of two computations that
$`R` relates, and relates two computations in a
{ref "The-koan-specification--Execution--The-frame-effect"}[frame] when it
relates them outside it. Then, when $`Q` relates two ways of running ops on
every function, environment and list of ops,
{ref "The-koan-specification--Execution--Where-a-call-starts-its-callee"}[a call]
of a function on given arguments by the first is related by $`Q` to the
same call by the second: the two enter the callee alike, and then make
their slots, enter the frame, give the arguments, run the body and give
the results, each step related.

Several layers prove a property of a call this way: one of a scripted run
and a traced run, one of a run with memory and its traced path, and one of
a single interpreter, where the relation ignores its second side.
A tail call's hop keeps the relation in the same way, when the frame of a
tail call keeps it.
:::
