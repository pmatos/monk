import KoanSpecSite.Sources

/-!
Every module under `lean/Koan` must be a section of the document, so a new
module cannot be left out of the spec
(`docs/decisions/spec-site.md#module-docs-and-every-module`). The check
compares the files under `lean/Koan` with the sections that
`docs/spec/KoanSpec.lean` includes, and those of each chapter that it
includes as a document of its own, such as `KoanSpec.Chapters.Execution`,
and of each document that such a chapter includes in turn, such as
`KoanSpec.Chapters.Traces`.
-/

namespace KoanSpecSite

/-- The module of the file `path`, relative to the repository, such as `lean/Koan/Core/Ops.lean`. -/
def moduleOfPath (path : String) : String :=
  (".".intercalate ((path.splitOn "/").drop 1)).replace ".lean" ""

/-- The modules that the document `text` includes, each named by an include command at the start of a line. -/
def includedModules (text : String) : Array String :=
  (text.splitOn "\n").toArray.filterMap fun line =>
    let tokens := line.splitOn " "
    if tokens.head? == some "{includeReadable" || tokens.head? == some "{includeLiterate" then
      tokens.find? (·.startsWith "Koan.")
    else none

/-- The documents that the document `text` includes as chapters, each by an
`{include N Doc}` command at the start of a line. -/
def includedDocs (text : String) : Array String :=
  (text.splitOn "\n").toArray.filterMap fun line =>
    match line.splitOn " " with
    | ["{include", _, doc] => if doc.endsWith "}" then some (doc.dropEnd 1).toString else none
    | _ => none

/-- The path of the document module `doc`, relative to `docs/spec`. -/
def docPath (doc : String) : System.FilePath :=
  ("/".intercalate (doc.splitOn ".")) ++ ".lean"

/-- The modules of `files`, paths relative to the repository, that the document `text` does not include. -/
def notIncluded (files : Array String) (text : String) : Array String :=
  let included := includedModules text
  (files.map moduleOfPath).filter (!included.contains ·)

/-- One message per module under `lean/Koan` of the repository at `root` that the document does not include. -/
def checkModules (root : System.FilePath) : IO (Array String) := do
  let files ← filesUnder root "lean/Koan" (fun _ => false) (·.endsWith ".lean")
  let main ← IO.FS.readFile (root / "docs/spec/KoanSpec.lean")
  let mut text := main
  let mut todo := (includedDocs main).toList
  let mut seen : List String := []
  repeat
    match todo with
    | [] => break
    | doc :: rest =>
      todo := rest
      unless seen.contains doc do
        seen := doc :: seen
        let body ← IO.FS.readFile (root / "docs/spec" / docPath doc)
        text := text ++ "\n" ++ body
        todo := rest ++ (includedDocs body).toList
  return (notIncluded (files.qsort (· < ·)) text).map fun m =>
    s!"{m} is under lean/Koan, but docs/spec/KoanSpec.lean does not include it: add a section for it, in KoanSpec.lean or a chapter it includes, with includeReadable, or with includeLiterate if it declares nothing"

end KoanSpecSite
