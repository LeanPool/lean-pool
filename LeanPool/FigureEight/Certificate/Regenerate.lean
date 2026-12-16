/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FigureEight.Curvature
public import LeanPool.FigureEight.DemoChecker

/-!
# Regenerating the split FigureEight certificates

The emitter runs the integer checker from the original initial boxes and cursors. It writes
the 105 split kernel-proof modules and updates the checkpoint literals in copies of the existing
data modules. The curvature and demo runs check that their state boxes agree with the secant run.
An existing proof keeps its layout when its tokens match the emitted source.

From the repository root, build the generator and run it with a separate output directory:

```sh
lake build LeanPool.FigureEight.Certificate.Regenerate
scratch=$(mktemp -d)
printf '%s\n' 'import LeanPool.FigureEight.Certificate.Regenerate' \
  'def main := Fig8C.regenerateCertificateSources' > "$scratch/Emit.lean"
lake env lean --run "$scratch/Emit.lean" LeanPool/FigureEight "$scratch/generated"
```

Copy the generated files back into the project and build `LeanPool.FigureEight.Imports` to verify
each emitted certificate in the kernel with `decide +kernel`.
-/

namespace Fig8C

private structure CheckpointLiteral where
  file : String
  name : String
  typeName : String
  value : String

private structure CertificateSources where
  proofs : Array (String × String) := #[]
  checkpoints : Array CheckpointLiteral := #[]

private abbrev Emitter := StateT CertificateSources IO

private def tupleLiteral (values : List String) : String := "⟨" ++ ", ".intercalate values ++ "⟩"

private def intervalLiteral (value : IV) : String :=
  tupleLiteral [toString value.lo, toString value.hi]

private def pointLiteral (value : P2) : String :=
  tupleLiteral [intervalLiteral value.x, intervalLiteral value.y]

private def stateLiteral (value : St) : String :=
  tupleLiteral ([value.q0, value.q1, value.q2, value.v0, value.v1, value.v2].map pointLiteral)

private def rowLiteral (value : Row) : String :=
  tupleLiteral ([value.c0, value.c1, value.c2, value.c3].map intervalLiteral)

private def rowPairLiteral (value : PR) : String :=
  tupleLiteral [rowLiteral value.x, rowLiteral value.y]

private def matrixLiteral (value : SM) : String :=
  tupleLiteral ([value.q0, value.q1, value.q2, value.v0, value.v1, value.v2].map rowPairLiteral)

private def cursorLiteral (value : CS) : String :=
  tupleLiteral [intervalLiteral value.c, intervalLiteral value.s]

private def addCheckpoint (file name typeName value : String) : Emitter Unit :=
  modify fun sources =>
    { sources with checkpoints := sources.checkpoints.push ⟨file, name, typeName, value⟩ }

private def proofHeader : String :=
  "/-\nCopyright (c) 2026 Xuanji. All rights reserved.\n" ++
  "Released under Apache 2.0 license as described in the file LICENSE.\nAuthors: Xuanji\n-/\nmodule\n\n"

private def addProof (path : String) (imports : List String) (description name left right : String) :
    Emitter Unit := do
  let imports := "".intercalate <| imports.map fun name =>
    s!"public import LeanPool.FigureEight.{name}\n"
  let proof := s!"/-- {description} -/\ntheorem {name} :\n    {left} =\n      {right} := by"
  let source := proofHeader ++ imports ++ s!"\n/-!\n# Kernel certificate: {description}\n-/\n\n" ++
    s!"@[expose] public section\n\nnamespace Fig8C\n\n{proof}\n  decide +kernel\n\nend Fig8C\n"
  modify fun sources => { sources with proofs := sources.proofs.push (path, source) }

private def stepDescription (size piece : Nat) (family : String) (index : Nat) : String :=
  s!"Steps {size * piece}–{size * (piece + 1)} of {family} {index}."

private def emitPointRuns : Emitter Unit := do
  let endpoints := ["Xpt", "Ph1", "Ppt1", "Ph2", "Ppt2"]
  let mut box := Xpt
  for ((start, finish), index) in (endpoints.zip endpoints.tail).zipIdx do
    let mut input := start
    for piece in [:4] do
      let some next := run hd (fun _ => true) 25 box
        | throw (IO.userError s!"Point run {index + 1} failed in piece {piece}.")
      let output := if piece == 3 then finish else s!"pointBox{index + 1}Part{piece + 1}"
      let file := if piece == 3 then "Data.lean" else "Data/Pieces.lean"
      addCheckpoint file output "St" (stateLiteral next)
      addProof s!"Point/Run{index + 1}Piece{piece}.lean" ["Data.Pieces"]
        (stepDescription 25 piece "point run" (index + 1)) s!"point_piece_{index + 1}_{piece}"
        s!"run hd (fun _ => true) 25 {input}" s!"some {output}"
      box := next
      input := output

private def secantNames (chunk step : Nat) : String × String :=
  if step == 0 then (s!"X{chunk}", s!"N{chunk}")
  else if step == 4 then (s!"X{chunk + 1}", s!"N{chunk + 1}")
  else (s!"secantBox{chunk}Part{step}", s!"secantMatrix{chunk}Part{step}")

private def emitSecantRuns : Emitter (Array St) := do
  let mut state := (X0, N0)
  let mut boxes := #[X0]
  for chunk in [:10] do
    let (checkName, check) := if chunk < 2 then ("chkNear", chkNear) else ("chkFar", chkFar)
    let importName := if chunk < 5 then "Data.SecantA" else "Data.SecantB"
    let dataFile := if chunk < 5 then "Data/SecantA.lean" else "Data/SecantB.lean"
    for piece in [:4] do
      let some next := runS hd h2I check 10 state.1 state.2
        | throw (IO.userError s!"Secant run {chunk} failed in piece {piece}.")
      let (inputBox, inputMatrix) := secantNames chunk piece
      let (outputBox, outputMatrix) := secantNames chunk (piece + 1)
      let file := if piece == 3 then "Data.lean" else dataFile
      if piece == 1 then
        addCheckpoint "Data.lean" s!"shootingBoxMid{chunk}" "St" (stateLiteral next.1)
      else
        addCheckpoint file outputBox "St" (stateLiteral next.1)
      addCheckpoint file outputMatrix "SM" (matrixLiteral next.2)
      addProof s!"Secant/Chunk{chunk}Piece{piece}.lean" [importName]
        (stepDescription 10 piece "secant chunk" chunk) s!"secant_piece_{chunk}_{piece}"
        s!"runS hd h2I {checkName} 10 {inputBox} {inputMatrix}" s!"some ({outputBox}, {outputMatrix})"
      boxes := boxes.push next.1
      state := next
  return boxes

private def emitCurvatureRuns (boxes : Array St) : Emitter Unit := do
  let mut box := X0
  for chunk in [:10] do
    let (checkName, check) :=
      if chunk < 2 then ("chkCurvBase", chkCurvBase) else ("chkCurvFar", chkCurvFar)
    for piece in [:2] do
      let some next := run hd check 20 box
        | throw (IO.userError s!"Curvature run {chunk} failed in piece {piece}.")
      unless boxes[4 * chunk + 2 * (piece + 1)]? == some next do
        throw (IO.userError s!"Curvature and secant boxes differ in chunk {chunk}, piece {piece}.")
      let midpoint := s!"curvatureBoxMid{chunk}"
      let (input, output) :=
        if piece == 0 then (s!"X{chunk}", midpoint) else (midpoint, s!"X{chunk + 1}")
      addProof s!"Curvature/Chunk{chunk}Piece{piece}.lean" ["Data.Pieces", "Curvature"]
        (stepDescription 20 piece "curvature chunk" chunk) s!"curvature_piece_{chunk}_{piece}"
        s!"run hd {checkName} 20 {input}" s!"some {output}"
      box := next

private def emitRotation (piece : String) (size : Nat) (angle : CS)
    (input output description : String) : Emitter CS := do
  let next := rotN baseA size angle
  addCheckpoint "Data/DemoPieces.lean" output "CS" (cursorLiteral next)
  addProof s!"Demo/Rotation{piece}.lean" ["Data.DemoPieces"] description s!"rotation_piece_{piece}"
    s!"rotN baseA {size} {input}" output
  return next

private def emitInitialCursors : Emitter (CS × CS) := do
  let mut angle := oneCS
  let mut input := "oneCS"
  for index in [:7] do
    let output := s!"rotationPower{index + 1}"
    angle ← emitRotation (toString index) 200 angle input output
      s!"Rotation by 200 base angles, block {index}."
    input := output
  let cursorB ← emitRotation "B" 199 angle input "initialCursorB"
    "The last 199 rotations of the initial cursor `B0`."
  let cursorC ← emitRotation "C" 201 angle input "initialCursorC"
    "The last 201 rotations of the initial cursor `C0`."
  return (cursorB, cursorC)

private def emitDemoRuns (boxes : Array St) : Emitter Unit := do
  let (cursorB, cursorC) ← emitInitialCursors
  let mut state := (X0, A0, cursorB, cursorC)
  let mut input := ["X0", "A0", "initialCursorB", "initialCursorC"]
  for chunk in [:10] do
    for piece in [:2] do
      let some (box, cursorA, cursorB, cursorC) := runD hd 20 state.1 state.2.1 state.2.2.1 state.2.2.2
        | throw (IO.userError s!"Demo run {chunk} failed in piece {piece}.")
      unless boxes[4 * chunk + 2 * (piece + 1)]? == some box do
        throw (IO.userError s!"Demo and secant boxes differ in chunk {chunk}, piece {piece}.")
      let midpoint := piece == 0
      let cursorNames := ["A", "B", "C"].map fun name =>
        if midpoint then s!"demoCursor{name}Mid{chunk}" else s!"D{name}{chunk + 1}"
      let file := if midpoint then "Data/DemoPieces.lean" else "DemoChecker.lean"
      for (name, cursor) in cursorNames.zip [cursorA, cursorB, cursorC] do
        addCheckpoint file name "CS" (cursorLiteral cursor)
      let outputBox := if midpoint then s!"demoBoxMid{chunk}" else s!"X{chunk + 1}"
      let output := outputBox :: cursorNames
      addProof s!"Demo/Chunk{chunk}Piece{piece}.lean" ["Data.DemoPieces"]
        (stepDescription 20 piece "demo chunk" chunk) s!"demo_piece_{chunk}_{piece}"
        s!"runD hd 20 {" ".intercalate input}" s!"some ({", ".intercalate output})"
      input := output
      state := (box, cursorA, cursorB, cursorC)

private def collectSources : Emitter Unit := do
  emitPointRuns
  let boxes ← emitSecantRuns
  emitCurvatureRuns boxes
  emitDemoRuns boxes

private def stripWhitespace (text : String) : String :=
  String.ofList (text.toList.filter fun character => !character.isWhitespace)

private def wrapLiteral (literal : String) : String := Id.run do
  let mut lines : Array String := #[]
  let mut line := "  "
  for token in literal.splitOn " " do
    if line.length + token.length + 1 > 100 then
      lines := lines.push line
      line := "  " ++ token
    else
      line := line ++ (if line == "  " then token else " " ++ token)
  return "\n".intercalate (lines.push line).toList

private def replaceCheckpoint (source : String) (checkpoint : CheckpointLiteral) : IO String := do
  let declaration := s!"\ndef {checkpoint.name} : {checkpoint.typeName} :=\n"
  let [sourceBefore, sourceAfter] := source.splitOn declaration
    | throw (IO.userError s!"Expected one literal for {checkpoint.name} in {checkpoint.file}.")
  let (oldLines, rest) := (sourceAfter.splitOn "\n").span (·.startsWith "  ")
  let old := "\n".intercalate oldLines
  let literal := stripWhitespace old
  unless literal.startsWith "⟨" && literal.endsWith "⟩" &&
      literal.toList.all (fun character => character.isDigit || "⟨⟩,-".contains character) do
    throw (IO.userError s!"Expected a numeric literal for {checkpoint.name} in {checkpoint.file}.")
  if literal == stripWhitespace checkpoint.value then
    return source
  return sourceBefore ++ declaration ++ wrapLiteral checkpoint.value ++ "\n" ++ "\n".intercalate rest

private def writeSource (file : System.FilePath) (source : String) : IO Unit := do
  if let some parent := file.parent then IO.FS.createDirAll parent
  IO.FS.writeFile file source

private def preserveProofLayout (file : System.FilePath) (source : String) : IO String := do
  if !(← file.pathExists) then return source
  let existing ← IO.FS.readFile file
  let words (text : String) :=
    (text.split Char.isWhitespace).toList.filter (fun word => !word.isEmpty)
  return if words source == words existing then existing else source

/-- Emit FigureEight kernel proofs and checkpoint sources into a separate project directory. -/
public def regenerateCertificateSources (args : List String) : IO Unit := do
  let [sourceRoot, outputRoot] := args
    | throw (IO.userError "Expected the FigureEight source directory and a separate output directory.")
  let sourceRoot ← IO.FS.realPath sourceRoot
  IO.FS.createDirAll outputRoot
  let outputRoot ← IO.FS.realPath outputRoot
  if sourceRoot == outputRoot then
    throw (IO.userError "Choose an output directory separate from the FigureEight source directory.")
  let (_, sources) ← collectSources.run {}
  let files := ["Data.lean", "Data/Pieces.lean", "Data/SecantA.lean", "Data/SecantB.lean",
    "DemoChecker.lean", "Data/DemoPieces.lean"]
  for file in files do
    let mut source ← IO.FS.readFile (sourceRoot / file)
    for checkpoint in sources.checkpoints do
      if checkpoint.file == file then source ← replaceCheckpoint source checkpoint
    writeSource (outputRoot / file) source
  for (path, proof) in sources.proofs do
    let path := System.FilePath.mk "Certificate" / path
    writeSource (outputRoot / path) (← preserveProofLayout (sourceRoot / path) proof)
  IO.println s!"Wrote {sources.proofs.size} proofs and {sources.checkpoints.size} checkpoint values."

end Fig8C
