/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import Init.System.IO
public import Std.Data.HashMap

/-! # Source rendering for the Goldbach certificate generator -/

public section

namespace TernaryGoldbach.CertificateGeneration

/-- The upstream commit supplying the original fixed-point sieve records. -/
def upstreamCommit : String := "23b2d68ca344203d4384e0aff7affa4ec034bef9"

/-- Read a source file directly from the pinned Git object. -/
def readUpstream (checkout : System.FilePath) (file : String) : IO String :=
  IO.Process.run {
    cmd := "git", cwd := some checkout, args := #["show", upstreamCommit ++ ":" ++ file]
  }

/-- Add leading zeroes to a checkpoint number used in a module name. -/
def padded (width number : Nat) : String :=
  let digits := toString number
  String.ofList (List.replicate (width - digits.length) '0') ++ digits

/-- Split a source fragment into whitespace-separated words. -/
def words (source : String) : List String :=
  (source.splitToList Char.isWhitespace).filter (!·.isEmpty)

/-- Wrap a single Lean source fragment, with caller-supplied indentation. -/
def wrap (source : String) (first : String := "") (continuation : String := "  ")
    (width : Nat := 100) : String := Id.run do
  let mut lines : Array String := #[]
  let mut line := first
  let mut empty := true
  for word in words source do
    if !empty && line.length + word.length + 1 > width then
      lines := lines.push line
      line := continuation ++ word
    else
      line := line ++ (if empty then "" else " ") ++ word
    empty := false
  return String.intercalate "\n" (lines.push line).toList

/-- Wrap a long source line while preserving its starting indentation. -/
def wrapLine (line : String) : String :=
  if line.length ≤ 100 then line
  else
    let indent := line.toList.takeWhile (· == ' ')
    wrap line (String.ofList indent) (String.ofList (indent ++ [' ', ' ']))

/-- Wrap long lines of a pinned proof without moving the starts of tactics. -/
def wrapSource (source : String) : String :=
  String.intercalate "\n" ((source.splitOn "\n").map wrapLine)

/-- Partition an array at most `width` elements at a time. -/
def blocks (width : Nat) (values : Array α) : Array (Array α) :=
  let width := max 1 width
  (Array.range ((values.size + width - 1) / width)).map fun index =>
    values.extract (index * width) ((index + 1) * width)

/-- Construct the project import line for a source module. -/
def importLine (name : String) : String :=
  "public import LeanPool.TernaryGoldbach." ++ name ++ "\n"

private def sourceHeader : String :=
  "/-\nCopyright (c) 2026 Charlie Reams. All rights reserved.\n" ++
  "Released under Apache 2.0 license as described in the file LICENSE.\n" ++
  "Authors: Charlie Reams\n-/\n-- Modified for the Lean Pool port of calr3/ternary-goldbach.\n"

/-- Render a module header and its imports, retaining the upstream attribution. -/
def renderImports (imports : List String) : String :=
  sourceHeader ++ "module\n\n" ++ String.join (imports.map importLine)

/-- Build a generated module with the upstream attribution and the Lean Pool modification notice. -/
def render (imports : List String) (description scope body : String) : String :=
  renderImports imports ++ "\n" ++ description ++ "\n\n@[expose] public section\n\nnamespace " ++ scope ++
  "\n\n" ++ body ++ "\n\nend " ++ scope ++ "\n"

/-- Write a module below the chosen output directory. -/
def emit (output : System.FilePath) (modulePath contents : String) : IO Unit := do
  let file := output / (modulePath ++ ".lean")
  IO.FS.createDirAll (file.parent.getD output)
  IO.FS.writeFile file contents

/-- Report malformed or incompatible regeneration input. -/
def require (valid : Bool) (reason : String) : IO Unit :=
  unless valid do throw (IO.userError reason)

/-- Look up a required array element without silently replacing an absent checkpoint. -/
def element (values : Array α) (index : Nat) (description : String) : IO α :=
  match values[index]? with
  | some value => pure value
  | none => throw (IO.userError s!"Missing {description} at {index}")

/-- The text blocks beginning with a given declaration keyword and name prefix. -/
def declarations (source keyword : String) : Array (Nat × String) := Id.run do
  let mut declarations := #[]
  for paragraph in source.splitOn "\n\n" do
    let lines := (paragraph.splitOn "\n").dropWhile fun line => !line.startsWith keyword
    if let first :: _ := lines then
      let suffix := (first.drop keyword.length).toString
      let digits := suffix.toList.takeWhile Char.isDigit
      if let some number := (String.ofList digits).toNat? then
        declarations := declarations.push (number, String.intercalate "\n" lines)
  return declarations

/-- Fail if a declaration or a proof delimiter is absent from the pinned source. -/
def before (delimiter source : String) : IO String :=
  match source.splitOn delimiter with
  | part :: _ :: _ => pure part
  | _ => throw (IO.userError s!"Missing delimiter {delimiter}")

end TernaryGoldbach.CertificateGeneration
