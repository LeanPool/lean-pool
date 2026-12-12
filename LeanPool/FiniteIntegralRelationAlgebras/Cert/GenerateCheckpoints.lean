/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

import LeanPool.FiniteIntegralRelationAlgebras.Cert.CheckpointSelection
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
  RACert.CheckpointGeneration.run arguments
LEAN
```

By default the generator updates both `selectedReplayCertificates` and
`highMemoryReplayCertificates`. Pass `--check` as the first argument to verify
that their generated blocks are up to date. Project-relative certificate paths
restrict either mode to the specified files.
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
  let base ← parse literalTree (← literalBody source "\ndef qt : QTree :=")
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

private def addImport (source : String) : Except String String := do
  if startsDefinition source replayImport then return source
  let imports :: body@(_ :: _) := source.splitOn "\n\n/-!"
    | throw "Missing module documentation"
  return imports ++ "\n" ++ replayImport ++ "\n\n/-!" ++ String.intercalate "\n\n/-!" body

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
  let entries ← parse (list pair) (← literalBody source s!"def {segment} : List (ℕ × ℕ) :=")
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
  addImport (String.intercalate "\n\n" rendered)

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

/-- Refresh generated certificate replay checkpoints or check for stale blocks. -/
public def run (arguments : List String) : IO Unit := do
  let check := arguments.head? == some "--check"
  let requested := if check then arguments.drop 1 else arguments
  let paths := if requested.isEmpty then
    selectedReplayCertificates ++ highMemoryReplayCertificates
  else requested
  unless paths.eraseDups == paths do throw (IO.userError "Duplicate certificate path")
  let mut pending := []
  for entry in paths do
    let path ← orError entry (sourcePath entry)
    let source ← IO.FS.readFile path
    let tables ← orError entry (readTables (← IO.FS.readFile (path.parent.getD projectRoot /
      "Defs.lean")))
    let rendered ← orError entry (regenerate tables source)
    if rendered != source then
      if check then throw (IO.userError s!"{entry}: regenerate its checkpoints")
      pending := (path, rendered) :: pending
  for (path, rendered) in pending.reverse do
    IO.FS.writeFile path rendered

/-! ## Fine-grained checkpoints for high-memory certificate files -/

private def refinementMarker : String := "-- Further weighted replay checkpoints."

private structure ReplayWindow where
  first : Nat
  stop : Nat
  entries : String
  evidence : String

private def ReplayWindow.split (window : ReplayWindow) (cut : Nat) : ReplayWindow × ReplayWindow :=
  let offset := cut - window.first
  (⟨window.first, cut, s!"({window.entries}.take {offset})", s!"({window.evidence}.take {offset})"⟩,
    ⟨cut, window.stop,
      s!"({window.entries}.drop {offset})", s!"({window.evidence}.drop {offset})"⟩)

private def renderRefinement (tables : Tables) (totals : Array Nat) (name : String)
    (window : ReplayWindow) (cut : Nat) : String :=
  let header := s!"    Decidable (P.sumEvE {tables.width} {tables.eliminated} qt ow qmFlat"
  let lists := s!" {window.entries} {window.evidence}"
  let statement := if header.length + lists.length ≤ 100 then header ++ lists
    else header ++ s!"\n      {window.entries}\n      {window.evidence}"
  s!"{refinementMarker}\n{instanceStart}{name} :\n{statement}\n" ++
    s!"      {totals[window.first]!} {totals[window.stop]!} = true) :=\n" ++
    s!"  P.decideSumEvESplit (middle := {totals[cut]!}) {cut - window.first}" ++
    " (by decide +kernel) (by decide +kernel)"

private def refineWindow (tables : Tables) (totals : Array Nat) (evaluated : List Nat)
    (limit : Nat) :
    Nat → ReplayWindow → String → Except String (List String)
  | 0, _, _ => throw "Checkpoint subdivision ran out of fuel"
  | fuel + 1, window, name => do
    let active := evaluated.filter (fun i => window.first ≤ i && i < window.stop)
    if active.length ≤ limit then return []
    let cut := active[active.length / 2]!
    let (left, right) := window.split cut
    let leftBlocks ← refineWindow tables totals evaluated limit fuel left (name ++ "Left")
    let rightBlocks ← refineWindow tables totals evaluated limit fuel right (name ++ "Right")
    return leftBlocks ++ rightBlocks ++ [renderRefinement tables totals name window cut]

private def refineSegment (tables : Tables) (blocks : List String) (limit : Nat)
    (segment : Segment) (checkedBlock : String) : Replay (List (String × List String)) := do
  let evaluated := (List.range segment.entries.length).filter
    (fun i => segment.evidence[i]?.getD 0 == 0)
  if evaluated.length ≤ limit then return []
  let totals ← accumulators tables segment
  unless totals.back? == some segment.expected do
    throw s!"Computed total disagrees with checkedCount{segment.index}"
  let name := s!"replayCount{segment.index}"
  let fuel := segment.entries.length + 1
  let window : ReplayWindow :=
    ⟨0, segment.entries.length, s!"seg{segment.index}", s!"ev{segment.index}"⟩
  let rec visit (depth : Nat) (window : ReplayWindow) (name owner : String) :
      Except String (List (String × List String)) := do
    let header := s!"{instanceStart}{name} :"
    let some block := blocks.find? (startsDefinition · header) |
      return [(owner, ← refineWindow tables totals evaluated limit fuel window (name ++ "Bounded"))]
    match depth with
    | 0 => throw s!"Unexpected existing split depth at {name}"
    | depth + 1 =>
      let (offset, subtotal) ← existingCut block
      let cut := window.first + offset
      unless window.first < cut && cut < window.stop && totals[cut]! == subtotal do
        throw s!"Existing split for {name} disagrees with its computed subtotal"
      let (left, right) := window.split cut
      let checksLeft ← visit depth left (name ++ "Prefix") block
      let checksRight ← visit depth right (name ++ "Suffix") block
      return checksLeft ++ checksRight
  visit 2 window name checkedBlock

private def regenerateRefinements (tables : Tables) (source : String) (limit : Nat) :
    Except String String := do
  let blocks := (source.splitOn "\n\n").filter (! ·.startsWith refinementMarker)
  let plan : Replay (List (String × List String)) := do
    let mut insertions := []
    for block in blocks do
      if startsDefinition block "private def checkedCount" then
        let segment ← readSegment tables source block
        let more ← refineSegment tables blocks limit segment block
        insertions := insertions ++ more
    pure insertions
  let insertions ← plan.run' {}
  let addedFor (block : String) :=
    insertions.flatMap fun (owner, added) => if owner == block then added else []
  let rendered := String.intercalate "\n\n" (blocks.flatMap fun block => addedFor block ++ [block])
  if insertions.any (fun (_, added) => !added.isEmpty) then addImport rendered else pure rendered

/-- Add or check replay checkpoints that cap the number of evaluated leaves in each reduction. -/
public def runBounded (limit : Nat) (check : Bool) (entries : List String) : IO Unit := do
  unless 0 < limit do throw (IO.userError "The evaluated-leaf limit must be positive")
  unless entries.eraseDups == entries do throw (IO.userError "Duplicate certificate path")
  let mut pending := []
  for entry in entries do
    let path ← orError entry (sourcePath entry)
    let source ← IO.FS.readFile path
    let tables ← orError entry (readTables (← IO.FS.readFile (path.parent.getD projectRoot /
      "Defs.lean")))
    let rendered ← orError entry (regenerateRefinements tables source limit)
    if rendered != source then
      if check then throw (IO.userError s!"{entry}: regenerate its bounded checkpoints")
      pending := (path, rendered) :: pending
  for (path, rendered) in pending.reverse do
    IO.FS.writeFile path rendered

end RACert.CheckpointGeneration
