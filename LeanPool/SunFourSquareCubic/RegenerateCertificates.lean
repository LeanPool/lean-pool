/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

import Init.System.IO
import Std.Data.HashMap

/-! # Reproducing the four-prime certificates

Use an isolated checkout of [A273568-Lean](https://github.com/RuochengYan20/A273568-Lean) at
`3ae44d695ee00216584bd90606d9c9e5c5cc5c6b`. Generate the raw input in that checkout.

```sh
(cd "$upstream/src" && for family in 1 2 3 5 6 8; do
  node ../scripts/generate-quad-geo.js "$family" &&
  node ../scripts/generate-quad-prune-lite.js "$family" || exit 1
done)
work=$(mktemp -d)
cat LeanPool/SunFourSquareCubic/RegenerateCertificates.lean > "$work/Regenerate.lean"
cat >> "$work/Regenerate.lean" <<'RUN'

public def main : List String → IO Unit
  | [upstream, output] => Sun273568.CertificateRegeneration.regenerate ⟨upstream⟩ ⟨output⟩
  | _ => throw (IO.userError "Expected the upstream checkout and a new output directory")
RUN
lake env lean --root="$work" -c "$work/Regenerate.c" "$work/Regenerate.lean"
lake env leanc -O2 -o "$work/regenerate" "$work/Regenerate.c"
"$work/regenerate" "$upstream" "$output"
```

The committed Lean files supply the proof and formatting templates. The converter pairs
data declarations by name, restores the ordered numeric fields from the upstream output,
and builds the balanced cut trees from the original lists. The packing pass encodes runs
of at least ten zeroes or hexadecimal `f` digits. It fills both inline strings and named
masks with the same encoding. Each of the 34 pruning layers is read from its upstream
family declaration and written to its own module. The family import facades are rebuilt
from the layer count. The tool checks the layout and data
coverage, writes the reconstructed modules into a new directory, and fails on any
byte difference from the committed files. To inspect a difference, compare the named
output file with its template. A usual Lean build still checks the emitted proofs.
-/

namespace Sun273568.CertificateRegeneration

private def commit := "3ae44d695ee00216584bd90606d9c9e5c5cc5c6b"

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def wordCharacter (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '-'

private def lexemes (source : String) : Array String := Id.run do
  let mut pieces := #[]
  let mut current := ""
  let mut word := false
  for c in source do
    let nextWord := wordCharacter c
    if nextWord != word && !current.isEmpty then
      pieces := pieces.push current
      current := ""
    current := current.push c
    word := nextWord
  return if current.isEmpty then pieces else pieces.push current

private inductive Fragment where
  | text (value : String)
  | number (value : String)
  | reference (name : String)
  | packed (layout : String)

private def numeric (value : String) : Bool :=
  value.startsWith "0x" || value.toInt?.isSome

private def classify (token : String) : Fragment :=
  if numeric token then .number token
  else if token.startsWith "certificate" then .reference token
  else .text token

private def fragments (source : String) : IO (Array Fragment) := do
  let first :: rest := source.splitOn "sunMask%" | return #[]
  let mut result := (lexemes first).map classify
  for tail in rest do
    let layout :: next :: more := tail.splitOn "]"
      | throw (IO.userError "Unclosed packed mask")
    result := result.push (.packed layout)
    result := result ++ (lexemes (String.intercalate "]" (next :: more))).map classify
  return result

private def words (source : String) : List String :=
  source.splitToList fun c => !wordCharacter c

private def originalNumbers (source : String) : Array String :=
  ((words source).filter numeric).toArray

private def treeShape (source : String) : Array String :=
  ((words source).filter fun token => token == "leaf" || token == "node").toArray

private def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

private def encodeRun (digit : Char) (count : Nat) : String :=
  if count ≥ 10 && (digit == '0' || digit == 'f') then
    (if digit == '0' then "z" else "g") ++ toString count ++ "/"
  else String.ofList (List.replicate count digit)

private def pack (hexadecimal : String) : String := Id.run do
  let mut parts := #[]
  let mut digit := ' '
  let mut count := 0
  for c in hexadecimal do
    let lower := c.toLower
    if lower != digit then
      parts := parts.push (encodeRun digit count)
      digit := lower
      count := 0
    count := count + 1
  return String.join (parts.push (encodeRun digit count)).toList

private def renderMask (layout value : String) : IO String := do
  require (value.startsWith "0x") s!"Packed mask is not hexadecimal: {value.take 24}"
  let mut encoded := pack (value.drop 2).toString
  let pieces := (layout.splitOn "\"").toArray
  require (pieces.size ≥ 3 && pieces.size % 2 == 1) "Invalid packed mask layout"
  let mut result := #[]
  for index in [:pieces.size] do
    let piece := pieces[index]!
    if index % 2 == 0 then
      result := result.push piece
    else
      let width := if index + 2 == pieces.size then encoded.length else piece.length
      result := result.push (encoded.take width).toString
      encoded := (encoded.drop width).toString
  return "sunMask%" ++ String.intercalate "\"" result.toList ++ "]"

private def wrapped (words : Array String) (indentation width : Nat) : String := Id.run do
  let mut lines := #[]
  let mut line := ""
  for word in words do
    if !line.isEmpty && line.length + word.length + 1 > width then
      lines := lines.push (spaces indentation ++ line)
      line := ""
    line := if line.isEmpty then word else line ++ " " ++ word
  return String.intercalate "\n" (lines.push (spaces indentation ++ line)).toList

private def cutTree (fuel indentation : Nat) (cuts : Array String) : String :=
  match fuel with
  | 0 => ""
  | remaining + 1 =>
    let startText := spaces indentation
    if cuts.size ≤ 28 then
      let fields := cuts.mapIdx fun index cut => if index + 1 < cuts.size then cut ++ "," else cut
      startText ++ "(.leaf [\n" ++ wrapped fields (indentation + 2) (92 - indentation) ++ "])"
    else
      let middle := cuts.size / 2
      startText ++ "(.branch\n" ++ cutTree remaining (indentation + 2) (cuts.extract 0 middle) ++
        "\n" ++ cutTree remaining (indentation + 2) (cuts.extract middle cuts.size) ++ ")"

private def fitCutLine (line : String) : String :=
  if line.length ≤ 100 then line
  else
    let (padding, contents) := line.toList.span (· == ' ')
    let fields := (String.ofList contents).splitOn " "
    match fields.reverse with
    | last :: previous =>
      String.ofList padding ++ String.intercalate " " previous.reverse ++ "\n" ++
        spaces (padding.length + 2) ++ last
    | [] => line

private def renderCuts (cuts : Array String) : String :=
  String.intercalate "\n" (((cutTree 32 2 cuts).splitOn "\n").map fitCutLine)

private def bindingName (line : String) : Option String :=
  let words := line.splitToList Char.isWhitespace
  match words.dropWhile fun word => word == "private" || word == "noncomputable" ||
      word == "public" with
  | "def" :: name :: _ | "abbrev" :: name :: _ => some name
  | _ => none

private def boundary (line : String) : Bool :=
  (bindingName line).isSome || line.isEmpty ||
    ["theorem ", "private theorem ", "lemma ", "private lemma ", "end ", "/-", "--"].any
      (fun command => line.startsWith command)

private inductive Section where
  | plain (line : String)
  | binding (name contents : String)

private def sections (source : String) : Array Section := Id.run do
  let mut result := #[]
  let mut name := none
  let mut body := #[]
  for line in source.splitOn "\n" do
    if boundary line then
      if let some previous := name then
        result := result.push (.binding previous (String.intercalate "\n" body.toList))
      name := bindingName line
      body := #[]
    if name.isSome then
      body := body.push line
    else
      result := result.push (.plain line)
  if let some previous := name then
    result := result.push (.binding previous (String.intercalate "\n" body.toList))
  return result

private def bindingParts (contents : String) : IO (String × String) :=
  match contents.splitOn ":=" with
  | header :: body :: rest => pure (header ++ ":=", String.intercalate ":=" (body :: rest))
  | _ => throw (IO.userError s!"Missing data body after {contents.take 60}")

private def camel (source : String) : String :=
  match source.splitOn "_" with
  | [] => source
  | first :: rest => first ++ String.join (rest.map fun piece =>
    if (piece.toList.headD ' ').isDigit then "x" ++ piece else piece.capitalize)

private def localName (moduleName name : String) : String :=
  let startText := (moduleName.drop 7).toString.decapitalize
  if name.startsWith startText then
    let remainder := (name.drop startText.length).toString
    if (remainder.toList.headD ' ').isUpper then remainder.decapitalize else name
  else name

private def upstreamBindings (source : String) : IO (Std.HashMap String String) := do
  let mut result := {}
  for block in sections source do
    if let .binding name contents := block then
      let (_, body) ← bindingParts contents
      result := result.insert (camel name) body
  return result

private def takeNumber (numbers : Array String) (index : Nat) (name : String) : IO String :=
  match numbers[index]? with
  | some value => pure value
  | none => throw (IO.userError s!"Extra numeric field at {index} in {name}")

private def numberFor (layout value : String) : IO String := do
  if (layout.startsWith "0x") == (value.startsWith "0x") then return value
  if value == "0x0" then return "0"
  if value == "0" then return "0x0"
  throw (IO.userError s!"Changed number notation from {value.take 25} to {layout.take 25}")

private def renderBody (name source template : String) (initial : Std.HashMap String String) :
    IO (String × Std.HashMap String String) := do
  require (treeShape source == treeShape template) s!"Changed tree shape in {name}"
  let numbers := originalNumbers source
  let mut index := 0
  let mut masks := initial
  let mut output := #[]
  for part in ← fragments template do
    match part with
    | .text value => output := output.push value
    | .number layout =>
      output := output.push (← numberFor layout (← takeNumber numbers index name))
      index := index + 1
    | .packed layout =>
      output := output.push (← renderMask layout (← takeNumber numbers index name))
      index := index + 1
    | .reference key =>
      let value ← takeNumber numbers index name
      if let some earlier := masks[key]? then
        require (value == earlier) s!"Two upstream values assigned to {key}"
      masks := masks.insert key value
      output := output.push key
      index := index + 1
  require (index == numbers.size) s!"Missing numeric fields in {name}: {index}/{numbers.size}"
  return (String.join output.toList, masks)

private structure ConvertedModule where
  file : System.FilePath
  sections : Array Section

private def convert (moduleName : String) (templates : Array System.FilePath)
    (bindings : Std.HashMap String String) :
    IO (Array ConvertedModule × Std.HashMap String String) := do
  let mut converted := #[]
  let mut masks := {}
  let mut seen : Std.HashMap String Unit := {}
  for file in templates do
    let mut updated := #[]
    for block in sections (← IO.FS.readFile file) do
      let .binding portName contents := block | do
        updated := updated.push block
        continue
      if portName.startsWith "certificate" then
        updated := updated.push block
      else
        let name := localName moduleName portName
        let (header, layout) ← bindingParts contents
        if layout.trimAsciiEnd.toString.endsWith ".toList" && bindings.contains name then
          seen := seen.insert name ()
          updated := updated.push block
        else if portName.endsWith "Batch" && (header.splitOn "CutBatch").length == 2 then
          let some source := bindings[(name.dropEnd 5).toString]?
            | throw (IO.userError s!"Missing original cut list for {portName}")
          let data := originalNumbers source
          require (data.size > 100) s!"Unexpected balanced cut list {portName}"
          updated := updated.push (.binding portName (header ++ "\n" ++ renderCuts data))
        else
          let some source := bindings[name]?
            | throw (IO.userError s!"Missing original data declaration {moduleName}.{name}")
          let (body, nextMasks) ← renderBody s!"{moduleName}.{name}" source layout masks
          masks := nextMasks
          seen := seen.insert name ()
          updated := updated.push (.binding portName (header ++ body))
    converted := converted.push ⟨file, updated⟩
  require (seen.size == bindings.size) s!"Missing original definitions in {moduleName}"
  return (converted, masks)

private def render (converted : ConvertedModule) (masks : Std.HashMap String String) :
    IO (String × Nat) := do
  let mut result := #[]
  let mut maskCount := 0
  for block in converted.sections do
    match block with
    | .plain line => result := result.push line
    | .binding name contents =>
      if name.startsWith "certificate" then
        let some value := masks[name]? | throw (IO.userError s!"Unused packed mask {name}")
        let (header, layout) ← bindingParts contents
        let [startText, remainder] := layout.splitOn "sunMask%"
          | throw (IO.userError s!"Missing packing layout for {name}")
        let [quoted, suffix] := remainder.splitOn "]"
          | throw (IO.userError s!"Invalid packing layout for {name}")
        result := result.push (header ++ startText ++ (← renderMask quoted value) ++ suffix)
        maskCount := maskCount + 1
      else
        result := result.push contents
  return (String.intercalate "\n" result.toList, maskCount)

private def familyModules (name : String) : Bool :=
  ["Geo", "Cut", "Moves", "Layers", "Done", "FacesFamily"].any fun startText =>
    name.startsWith ("A273568Quad" ++ startText)

private def layerModules (moduleName : String) (directory : System.FilePath)
    (bindings : Std.HashMap String String) : IO (Array System.FilePath) := do
  let layers := (Array.range bindings.size).map fun index =>
    directory / (moduleName ++ "Layer" ++ toString index ++ ".lean")
  let masks := directory / (moduleName ++ "Masks.lean")
  return if ← masks.pathExists then layers.push masks else layers

private def writeLayerIndex (name : String) (count : Nat)
    (template output : System.FilePath) : IO Unit := do
  let original ← IO.FS.readFile template
  let header :: _ :: _ := original.splitOn "public import "
    | throw (IO.userError s!"Missing imports in {name}")
  let imports := (Array.range count).map fun index =>
    s!"public import LeanPool.SunFourSquareCubic.{name}Layer{index}\n"
  let family := (name.drop "A273568QuadLayers".length).toString
  let contents := header ++ String.join imports.toList ++
    s!"\n/-! # Verified finite mask data for family {family} -/\n"
  IO.FS.writeFile output contents
  require (contents == original) s!"Regenerated layer index differs: {name}"

private def regenerateModule (source : System.FilePath) (templates output : System.FilePath) :
    IO (Nat × Nat) := do
  let some name := source.fileStem | throw (IO.userError "Missing module name")
  let some file := source.fileName | throw (IO.userError "Missing module file name")
  let bindings ← upstreamBindings (← IO.FS.readFile source)
  let parts ← if name.startsWith "A273568QuadLayers" then
      layerModules name templates bindings
    else pure #[templates / file]
  let (converted, masks) ← convert name parts bindings
  let mut count := 0
  let mut drift := #[]
  for item in converted do
    let (contents, renderedMasks) ← render item masks
    let some name := item.file.fileName | throw (IO.userError "Missing output file name")
    IO.FS.writeFile (output / name) contents
    if contents != (← IO.FS.readFile item.file) then
      drift := drift.push name
    count := count + renderedMasks
  require (count == masks.size) s!"Missing mask definitions in {name}"
  require drift.isEmpty s!"Regenerated files differ: {String.intercalate ", " drift.toList}"
  if name.startsWith "A273568QuadLayers" then
    writeLayerIndex name bindings.size (templates / file) (output / file)
  return (converted.size, bindings.size)

/-- Recreate the four-prime data modules and check them against the Lean Pool templates. -/
public def regenerate (upstream output : System.FilePath) : IO Unit := do
  let revision ← IO.Process.run {
    cmd := "git", cwd := some upstream, args := #["rev-parse", "HEAD"]
  }
  require (revision.trimAscii.toString == commit) s!"Use upstream revision {commit}"
  require (!(← output.pathExists)) "Choose a new certificate output directory"
  let templates : System.FilePath := "LeanPool/SunFourSquareCubic"
  let files ← (upstream / "src").readDir
  let modules := files.filter fun entry =>
    entry.path.extension == some "lean" && familyModules entry.fileName
  require (modules.size == 1601) s!"Expected 1601 generated upstream modules, found {modules.size}"
  IO.FS.createDir output
  let mut outputCount := 0
  let mut bindingCount := 0
  for entry in modules do
    let (written, bindings) ← regenerateModule entry.path templates output
    outputCount := outputCount + written
    bindingCount := bindingCount + bindings
  require (outputCount == 1632 && bindingCount == 67354) "Incomplete certificate regeneration"
  IO.println s!"Regenerated {outputCount} data modules and six layer indexes"
  IO.println s!"Replayed {bindingCount} upstream data declarations with no source drift"

end Sun273568.CertificateRegeneration
