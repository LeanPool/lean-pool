/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

import LeanPool.FiniteIntegralRelationAlgebras.Cert.CheckpointSelection
import LeanPool.FiniteIntegralRelationAlgebras.Cert.ProfiledCheckpointSelection
import LeanPool.FiniteIntegralRelationAlgebras.Cert.Elim
import Std.Data.HashMap

/-!
# Regenerating weighted certificate replay checkpoints

Run from the repository root after building the generator's imports:

```
lake build +LeanPool.FiniteIntegralRelationAlgebras.Cert.GenerateCheckpoints
lake env lean --run /dev/stdin <<'LEAN'
import LeanPool.FiniteIntegralRelationAlgebras.Cert.GenerateCheckpoints

def main (arguments : List String) : IO Unit :=
  RACert.CheckpointGeneration.runAll arguments
LEAN
```

By default the generator updates the original checkpoint selection and the
individual weighted and orbit checks in `profiledCertificates`. Pass `--check`
as the first argument to verify both selections. Project-relative certificate
paths restrict either mode to the specified files.
Run it after regenerating the underlying certificates. It reads the literal
orbit representatives, evidence, and elimination trees, and preserves any split
already in the underlying certificate. It splits at the median of the evaluated
leaves when there are at least sixteen, or at the median within each existing
half that has at least eight. Missing evidence means evaluating the leaf. The generated
`Problem.decideSumEvESplit` instances still use kernel proofs for both sums.
Put optional arguments after `/dev/stdin` in the command above.
-/

namespace RACert.CheckpointGeneration

private abbrev Parser := StateT (List String) (Except String)

private def tokens (text : String) : List String :=
  let separated := "(),[]".foldl (fun text mark =>
    text.replace (String.singleton mark) s!" {mark} ") text
  ((separated.replace "\n" " ").replace "\t" " ").splitOn " "
    |>.filter (· != "")

private def next : Parser String := do
  match ← get with
  | [] => throw "Unexpected end of certificate data"
  | first :: rest =>
    set rest
    return first

private def peek : Parser (Option String) :=
  List.head? <$> get

private def expect (token : String) : Parser Unit := do
  let actual ← next
  unless actual == token do
    throw s!"Expected '{token}', found '{actual}'"

private def numeral : Parser Nat := do
  let token ← next
  let some value := token.toNat? | throw s!"Expected a numeral, found '{token}'"
  return value

private def items (element : Parser α) : Nat → Parser (List α)
  | 0 => throw "Unterminated list in certificate data"
  | fuel + 1 => do
    if (← peek) == some "]" then
      expect "]"
      return []
    let first ← element
    if (← peek) == some "]" then
      expect "]"
      return [first]
    expect ","
    return first :: (← items element fuel)

private def list (element : Parser α) : Parser (List α) := do
  expect "["
  items element (← get).length

private def pair : Parser (Nat × Nat) := do
  expect "("
  let first ← numeral
  expect ","
  let second ← numeral
  expect ")"
  return (first, second)

private def side : Parser Side := do
  expect "("
  let mask ← numeral
  expect ","
  let terms ← list pair
  expect ","
  let fixed ← list numeral
  expect ")"
  return (mask, terms, fixed)

private def tree : Nat → Parser QTree
  | 0 => throw "Unterminated elimination tree"
  | fuel + 1 => do
    match ← next with
    | "(" =>
      let result ← tree fuel
      expect ")"
      return result
    | ".leaf" =>
      return .leaf (← numeral) (← side) (← side)
    | ".node" =>
      return .node (← numeral) (← tree fuel) (← numeral) (← tree fuel)
    | token => throw s!"Expected an elimination tree, found '{token}'"

private def literalTree : Parser QTree := do
  tree (← get).length

private def parse (parser : Parser α) (text : String) : Except String α := do
  let (value, rest) ← parser.run (tokens text)
  unless rest.isEmpty do throw s!"Unexpected certificate data after parsing: {rest.head?}"
  return value

private def tail (text delimiter : String) : Except String String :=
  match text.splitOn delimiter with
  | _ :: [result] => .ok result
  | _ => .error s!"Expected one occurrence of '{delimiter}'"

private def literalBody (text delimiter : String) : Except String String := do
  let after ← tail text delimiter
  return (after.splitOn "\n\n").headD ""

/-- Read the elimination tree, putting its separately defined subtree back in place. -/
private def treeBody (source : String) : Except String String := do
  let body ← literalBody source "\ndef qt : QTree :="
  if (tokens body).contains "qtSubtree" then
    let subtree ← literalBody source "\ndef qtSubtree : QTree :="
    return body.replace "qtSubtree" s!"({subtree})"
  return body

/-- Read the orbit representatives of a segment, joining the halves of a separated literal. -/
private def segmentEntries (source segment : String) : Except String (List (Nat × Nat)) := do
  let literal (name : String) : Except String String :=
    literalBody source s!"def {name} : List (ℕ × ℕ) :="
  let body ← literal segment
  let left := s!"{segment}Left"
  let right := s!"{segment}Right"
  if tokens body == [left, "++", right] then
    return (← parse (list pair) (← literal left)) ++ (← parse (list pair) (← literal right))
  parse (list pair) body

private structure Tables where
  width : Nat
  eliminated : Nat
  complete : Nat
  patterns : Array Nat
  base : QTree
  elimination : List QTree

private def readTables (source : String) : Except String Tables := do
  let shape ← literalBody source "P.checkElim "
  let width :: eliminated :: "qt" :: "ow" :: _ := tokens shape
    | throw "Unsupported elimination statement"
  let some b := width.toNat? | throw "Invalid truth-table width"
  let some m := eliminated.toNat? | throw "Invalid eliminated-variable count"
  unless 5 ≤ b && b ≤ 24 do throw "Unsupported truth-table width"
  let base ← parse literalTree (← treeBody source)
  let elimination ← parse (list literalTree) (← literalBody source "\ndef ow : List QTree :=")
  unless elimination.length == m do throw "Elimination tree count does not match the statement"
  return ⟨b, m, ones b, (List.range b |>.map (pat b)).toArray, base, elimination⟩

private def sideTable (tables : Tables) (high : Nat) (data : Side) : Nat := Id.run do
  let active := high &&& data.1
  let mut table := 0
  for (mask, code) in data.2.1 do
    if active &&& mask == mask then
      if code == 0 then return tables.complete
      table := table ||| tables.patterns[code - 1]!
  for code in data.2.2 do
    table := table ||| (tables.patterns[code / 64]! &&& tables.patterns[code % 64]!)
  return table

private abbrev Replay := StateT (Std.HashMap (Nat × Nat) (List (Nat × Nat))) (Except String)

private def remember (node : Nat × Nat) (active : Nat) (calculate : Replay Nat) : Replay Nat := do
  let recent := (← get)[node]?.getD []
  if let some result := recent.lookup active then return result
  let result ← calculate
  -- Each subtree retains a bounded number of its latest large tables.
  modify (·.insert node ((active, result) :: recent.take 3))
  return result

private def violations (tables : Tables) (root node high : Nat) (tree : QTree) : Replay Nat :=
  let active := high &&& tree.mask
  remember (root, node) active do
    match tree with
    | .leaf _ left right =>
      return (sideTable tables active left) ^^^ (sideTable tables active right)
    | .node leftMask left rightMask right =>
      let leftTable ← violations tables root (2 * node) (active &&& leftMask) left
      let rightTable ← violations tables root (2 * node + 1) (active &&& rightMask) right
      return leftTable ||| rightTable

-- Compute the numerical proposal with the same conditional truth tables as `leafE`.
private def leafCount (tables : Tables) (representative : Nat) : Replay Nat := do
  let high := representative <<< tables.eliminated
  let start ← violations tables 0 1 high tables.base
  let mut weights := [tables.complete ^^^ start]
  for (tree, index) in tables.elimination.zipIdx do
    let left ← violations tables (index + 1) 1 high tree
    let right ← violations tables (index + 1) 1 (high + (1 <<< index)) tree
    let forced := left ^^^ right
    let free := tables.complete ^^^ (left ||| right)
    weights := (weights ++ [0]).zipWith
      (fun same previous => (same &&& forced) ||| (previous &&& free)) (0 :: weights)
  return weights.foldr
    (fun table total => if table == 0 then 2 * total else popFast tables.width table + 2 * total) 0

private def generatedMarker : String := "-- Generated by Cert/GenerateCheckpoints.lean."

private def instanceStart : String := "private noncomputable local instance (priority := high) "

private def replayImport : String :=
  "import LeanPool.FiniteIntegralRelationAlgebras.Cert.ChunkReplay"

private def startsDefinition (block name : String) : Bool :=
  (block.splitOn "\n").any (fun line => line.startsWith name)

private def addImport (source importLine : String) : Except String String := do
  if startsDefinition source importLine then return source
  let imports :: body@(_ :: _) := source.splitOn "\n\n/-!"
    | throw "Missing module documentation"
  return imports ++ "\n" ++ importLine ++ "\n\n/-!" ++ String.intercalate "\n\n/-!" body

private structure Segment where
  index : Nat
  expected : Nat
  entries : List (Nat × Nat)
  evidence : List Nat

private def numeralPrefix (text : String) : Except String Nat := do
  let some value := (String.ofList (text.toList.takeWhile Char.isDigit)).toNat?
    | throw "Expected a numbered certificate declaration"
  return value

private def readSegment (tables : Tables) (source block : String) : Except String Segment := do
  let index ← numeralPrefix (← tail block "private def checkedCount")
  let fields := tokens (← tail block "P.sumEvE ")
  let b :: m :: "qt" :: "ow" :: "qmFlat" :: segment :: evidence :: "0" :: "total" :: "=" ::
      "true" :: _ := fields
    | throw s!"Unsupported checkedCount{index} statement"
  unless b == toString tables.width && m == toString tables.eliminated &&
      segment == s!"seg{index}" && evidence == s!"ev{index}" do
    throw s!"Mismatched parameters in checkedCount{index}"
  let expected ← numeralPrefix (← tail block "⟨")
  let entries ← segmentEntries source segment
  let evidence ← parse (list numeral) (← literalBody source s!"def {evidence} : List ℕ :=")
  return ⟨index, expected, entries, evidence⟩

private def accumulators (tables : Tables) (segment : Segment) : Replay (Array Nat) := do
  let mut totals := #[0]
  let mut total := 0
  for ((representative, multiplicity), i) in segment.entries.zipIdx do
    if segment.evidence[i]?.getD 0 == 0 then
      total := total + multiplicity * (← leafCount tables representative)
    totals := totals.push total
  return totals

private def render (tables : Tables) (segment : Segment) (label entries evidence : String)
    (start cut stop : Nat) (totals : Array Nat) : String :=
  s!"{generatedMarker}\n{instanceStart}replayCount{segment.index}{label} :\n" ++
    s!"    Decidable (P.sumEvE {tables.width} {tables.eliminated} qt ow qmFlat " ++
    s!"{entries} {evidence}\n" ++
    s!"      {totals[start]!} {totals[stop]!} = true) :=\n" ++
    s!"  P.decideSumEvESplit (middle := {totals[cut]!}) {cut - start}" ++
    " (by decide +kernel) (by decide +kernel)"

private def existingCut (block : String) : Except String (Nat × Nat) := do
  let middle :: ")" :: cut :: _ := tokens (← tail block "P.decideSumEvESplit (middle := ")
    | throw "Unsupported existing split"
  let some middle := middle.toNat? | throw "Invalid existing subtotal"
  let some cut := cut.toNat? | throw "Invalid existing split position"
  return (cut, middle)

private def renderSegment (tables : Tables) (segment : Segment) (existing : Option String) :
    Replay (List String) := do
  let evaluated := (List.range segment.entries.length).filter
    (fun i => segment.evidence[i]?.getD 0 == 0)
  if evaluated.length < 16 then return []
  let totals ← accumulators tables segment
  let size := segment.entries.length
  unless totals[size]! == segment.expected do
    throw s!"Computed total {totals[size]!} disagrees with checkedCount{segment.index}"
  let entries := s!"seg{segment.index}"
  let evidence := s!"ev{segment.index}"
  match existing with
  | none =>
    let cut := evaluated[evaluated.length / 2]!
    return [render tables segment "" entries evidence 0 cut size totals]
  | some block =>
    let (boundary, middle) ← existingCut block
    unless 0 < boundary && boundary < size && totals[boundary]! == middle do
      throw s!"Existing split for {entries} disagrees with its computed subtotal"
    let ranges := [("Prefix", "take", 0, boundary), ("Suffix", "drop", boundary, size)]
    return ranges.filterMap fun (label, operation, start, stop) =>
      let leaves := evaluated.filter (fun i => start ≤ i && i < stop)
      if leaves.length < 8 then none else
        let cut := leaves[leaves.length / 2]!
        some (render tables segment label s!"({entries}.{operation} {boundary})"
          s!"({evidence}.{operation} {boundary})" start cut stop totals)

private def checkpoints (tables : Tables) (source : String) (blocks : List String) :
    Replay (List (String × List String)) := do
  let mut insertions := []
  for block in blocks do
    if startsDefinition block "private def checkedCount" then
      let segment ← readSegment tables source block
      let header := s!"{instanceStart}replayCount{segment.index} :"
      let existing := blocks.find? (startsDefinition · header)
      let additions ← renderSegment tables segment existing
      insertions := (existing.getD block, additions) :: insertions
  return insertions

private def regenerate (tables : Tables) (source : String) : Except String String := do
  let blocks := (source.splitOn "\n\n").filter (! ·.startsWith generatedMarker)
  let insertions ← (checkpoints tables source blocks).run' {}
  unless insertions.any (! ·.2.isEmpty) do throw "No eligible checkpoint declarations found"
  let rendered := blocks.flatMap fun block =>
    (insertions.lookup block).getD [] ++ [block]
  addImport (String.intercalate "\n\n" rendered) replayImport

private def projectRoot : System.FilePath := "LeanPool/FiniteIntegralRelationAlgebras"

private def sourcePath (entry : String) : Except String System.FilePath := do
  let ["Atoms7", group, configuration, file] := entry.splitOn "/"
    | throw s!"Expected Atoms7/<symmetry>/<configuration>/S<number>.lean, found '{entry}'"
  unless group.startsWith "S" && group.toList.all Char.isAlphanum &&
      configuration.startsWith "C" && (configuration.drop 1).toString.toNat?.isSome &&
      file.startsWith "S" && file.endsWith ".lean" &&
      ((file.drop 1).dropEnd 5).toString.toNat?.isSome do
    throw s!"Invalid certificate path '{entry}'"
  return projectRoot / entry

private def orError (path : String) (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{path}: {error}")

private def profiledMarker : String := "-- Generated from the compiler memory profile."

private def renderProfiled (tables : Tables) (source : String) (blocks : List String)
    (index : Nat) : Replay (String × List String) := do
  let header := s!"private def checkedCount{index} :"
  let some block := blocks.find? (startsDefinition · header)
    | throw s!"Missing weighted check {index}"
  let segment ← readSegment tables source block
  let previous := blocks.find? (startsDefinition · s!"{instanceStart}replayCount{index} :")
  let checks ← renderSegment tables segment previous
  unless !checks.isEmpty do throw s!"Weighted check {index} is too short for a checkpoint"
  return (previous.getD block, checks.map fun check =>
    (check.replace generatedMarker profiledMarker).replace "replayCount" "profiledReplayCount")

private def splitOrbit (parts : List Segment) : List Segment × List Segment := Id.run do
  let total := (parts.map (·.entries.length)).sum
  let mut prefixLength := 0
  let mut smallestPeak := total
  let mut cut := 0
  for (part, index) in parts.dropLast.zipIdx do
    prefixLength := prefixLength + part.entries.length
    let peak := max prefixLength (total - prefixLength)
    if peak ≤ smallestPeak then
      smallestPeak := peak
      cut := index + 1
  return parts.splitAt cut

private def renderOrbitParts (argument : String) (parts : List Segment) : String :=
  let names := parts.zipIdx.map fun (segment, index) =>
    let separator := if index == 0 then "" else if index % 7 == 0 then " ++\n      " else " ++ "
    separator ++ s!"seg{segment.index}"
  s!"    ({argument} := " ++ String.intercalate "" names ++ ")\n"

private def orbitProof (width lo hi : String) (boundary : Nat) (proof : List String)
    (columns : Option String) :
    Except String (String × String) := do
  match proof with
  | ["by", "decide", "+kernel"] =>
    return (s!"checkSeg {width} perms {lo} {hi} seg",
      "  SegmentReplay.decideCheckpoint (size := perms.length) " ++
      s!"(columns := cols {width} perms.length perms)\n    grpOK rfl rfl (mid := {boundary})")
  | ["checkSeg_of_columns", "orbitGroupSize", "orbitColumnsChecked", "(", "by", "decide",
      "+kernel", ")"] =>
    let some columns := columns | throw "Missing orbit columns file"
    let size ← numeralPrefix (← tail columns "theorem orbitGroupSize : perms.length = ")
    return (s!"checkSegUsingColumns {width} {size} {lo} {hi} orbitColumns seg",
      "  SegmentReplay.decideCheckpoint grpOK orbitGroupSize orbitColumnsChecked\n" ++
      s!"    (mid := {boundary})")
  | _ => throw "Expected an unpartitioned direct or column orbit check"

private def orbitCheckpoint (tables : Tables) (source : String) (columns : Option String)
    (blocks : List String) :
    Except String (String × String) := do
  let some segCheck := blocks.find? (startsDefinition · "private theorem segOK :")
    | throw "Missing orbit segment check"
  let width :: "perms" :: lo :: hi :: "seg" :: "=" :: "true" :: ":=" :: proof :=
    tokens (← tail segCheck "segOK : checkSeg ")
    | throw "Unexpected orbit segment statement"
  let weighted := blocks.filter (startsDefinition · "private def checkedCount")
  let segments ← weighted.mapM (readSegment tables source)
  let (left, right) := splitOrbit segments
  let some (boundary, _) := right.head?.bind (·.entries.head?)
    | throw "Expected a second orbit range"
  unless !left.isEmpty do throw "Expected a first orbit range"
  let (goal, decision) ← orbitProof width lo hi boundary proof columns
  let body := s!"{profiledMarker}\n{instanceStart}orbitCheckpoint :\n" ++
    s!"    Decidable ({goal} = true) :=\n{decision}\n" ++
    renderOrbitParts "left" left ++ renderOrbitParts "right" right ++
    "    (by simp only [seg, List.append_assoc]) (by decide +kernel) (by decide +kernel)"
  return (segCheck, body)

private def addOrbitImport (source : String) : Except String String := do
  let orbitImport := "import LeanPool.FiniteIntegralRelationAlgebras.Cert.OrbitCheckpoints"
  let hasCheckpointImport := startsDefinition source orbitImport
  let lines := (source.splitOn "\n").filterMap fun line =>
    if line == "open scoped OrbitReplay" then none
    else if line.startsWith "import " && line.endsWith ".OrbitReplay" then
      if hasCheckpointImport then none else some orbitImport
    else some line
  addImport (String.intercalate "\n" lines) orbitImport

private def regenerateProfiled (tables : Tables) (source : String) (columns : Option String)
    (target : ProfiledCertificate) : Except String String := do
  let blocks := (source.splitOn "\n\n").filter fun block =>
    !block.startsWith profiledMarker && !block.startsWith generatedMarker &&
    !(target.orbitSegment && startsDefinition block s!"{instanceStart}orbitCheckpoint :")
  let weighted ← (target.weightedSegments.mapM (renderProfiled tables source blocks)).run' {}
  let orbit ← if target.orbitSegment then some <$> orbitCheckpoint tables source columns blocks
    else pure none
  let rendered := blocks.flatMap fun block =>
    let orbitChecks := match orbit with
      | some (anchor, checkpoint) => if anchor == block then [checkpoint] else []
      | none => []
    (weighted.lookup block).getD [] ++ orbitChecks ++ [block]
  let source := String.intercalate "\n\n" rendered
  let source ← if target.orbitSegment then addOrbitImport source else pure source
  if target.weightedSegments.isEmpty then pure source else addImport source replayImport

private def runWithDefaults (arguments defaults : List String) : IO Unit := do
  let check := arguments.head? == some "--check"
  let requested := if check then arguments.drop 1 else arguments
  let paths := if requested.isEmpty then defaults else requested
  unless paths.eraseDups == paths do throw (IO.userError "Duplicate certificate path")
  let mut pending := []
  for entry in paths do
    let path ← orError entry (sourcePath entry)
    let source ← IO.FS.readFile path
    let directory := path.parent.getD projectRoot
    let tables ← orError entry (readTables (← IO.FS.readFile (directory / "Defs.lean")))
    let rendered ← match profiledCertificates.find? (·.path == entry) with
      | none => orError entry (regenerate tables source)
      | some target => do
        let columnsPath := directory / "Columns.lean"
        let columns ← if target.orbitSegment && (← columnsPath.pathExists) then
          some <$> IO.FS.readFile columnsPath
        else pure none
        orError entry (regenerateProfiled tables source columns target)
    if source != rendered then
      if check then throw (IO.userError s!"{entry}: regenerate its checkpoints")
      pending := (path, rendered) :: pending
  for (path, rendered) in pending.reverse do
    IO.FS.writeFile path rendered

private def originalSelection : List String :=
  selectedReplayCertificates ++ highMemoryReplayCertificates

/-- Refresh the original checkpoint selection or check for stale blocks.
Explicit paths select their registered replay plan. -/
public def run (arguments : List String) : IO Unit :=
  runWithDefaults arguments originalSelection

/-- Refresh both checkpoint selections. Explicit paths select their registered replay plan. -/
public def runAll (arguments : List String) : IO Unit :=
  runWithDefaults arguments (originalSelection ++ profiledCertificates.map (·.path))

end RACert.CheckpointGeneration
