/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.Collatz.Certificate.ReplayPlan
import Std.Data.HashMap

/-!
# Reproducing the bounded descent certificates

The input is the Collatz step and the checked sieve in `BoundedSieve.lean`. The planner in
`ReplayPlan.lean` computes the partition for all 1,024 starting classes. The emitter groups
at most 32 classes and 24,000 estimated operations into each file. Each assembly joins 16
starting classes. Lean checks all generated declarations during the project build.

From the repository root, build `LeanPool.Collatz.Certificate.ReplayGenerator`. Put the
following driver in a scratch directory on the work disk.

```lean
import LeanPool.Collatz.Certificate.ReplayGenerator

def main (arguments : List String) : IO Unit :=
  match arguments with
  | [output] => Collatz.Certificate.Regenerate.run output
  | _ => throw (IO.userError "Expected one empty output directory.")
```

With `scratch` set to the driver's directory, use the following commands to generate a separate
copy and compare it with the checked-in files.

```sh
lake build +LeanPool.Collatz.Certificate.ReplayGenerator
output=$(mktemp -d "$scratch/replay.XXXXXX")
lake env lean --root="$scratch" --run "$scratch/Generate.lean" "$output"
diff -r LeanPool/Collatz/Certificate/Sieve "$output/Sieve"
cmp LeanPool/Collatz/Certificate/Sieve.lean "$output/Sieve.lean"
```

To repartition after a toolchain change, adjust the planner or grouping budgets, replace the
old replay and assembly files with the freshly generated set, run `lake exe mk_all --module`,
and time and build the project again. The generator only selects the layout.
-/

public section

namespace Collatz.Certificate.Regenerate

private abbrev ReplayModules := Std.HashMap (Nat × Nat) String

private def modulePrefix : String := "LeanPool.Collatz.Certificate."

private def header : String :=
  "/-\nCopyright (c) 2026 Lean Pool contributors. All rights reserved.\n" ++
  "Released under Apache 2.0 license as described in the file LICENSE.\n" ++
  "Authors: Lean Pool contributors\n-/\n\nmodule\n\n"

private def padded (digits number : Nat) : String :=
  let name := toString number
  String.ofList (List.replicate (digits - name.length) '0') ++ name

private def writeModule (output : System.FilePath) (relative : String)
    (imports : Array String) (description : String) (body : Array String) : IO Unit := do
  let target := output / (relative.replace "." "/" ++ ".lean")
  IO.FS.createDirAll (target.parent.getD output)
  let imports := imports.toList.eraseDups.mergeSort (fun a b => a ≤ b)
  let importText := String.join (imports.map fun name => s!"public import {name}\n")
  let content := String.intercalate "\n\n" body.toList
  IO.FS.writeFile target (header ++ importText ++ s!"\n/-! {description} -/\n\n" ++
    s!"public section\n\nnamespace Collatz.Certificate\n\n{content}\n\nend Collatz.Certificate\n")

private def className (level residue : Nat) : String := s!"class_{level}_{residue}"

private def replayStatement (level residue : Nat) : String :=
  s!"boundedSieve 434 1000 {24 - level} {level} {residue} = true"

private def groupFiles (slices : Array Slice) : Array (Array Slice) := Id.run do
  let mut groups := #[]
  let mut current := #[]
  let mut weight := 0
  for slice in slices do
    if !current.isEmpty && (weight + slice.weight > 24000 || current.size ≥ 32) then
      groups := groups.push current
      current := #[]
      weight := 0
    current := current.push slice
    weight := weight + slice.weight
  return if current.isEmpty then groups else groups.push current

private def writeReplays (output : System.FilePath) (groups : Array (Array Slice)) :
    IO ReplayModules := do
  let mut modules := {}
  for index in [:groups.size] do
    let name := "Sieve.Replay" ++ padded 4 (index + 1)
    let group := groups[index]!
    let mut body := #[]
    for slice in group do
      modules := modules.insert (slice.level, slice.residue) (modulePrefix ++ name)
      let lemmaName := className slice.level slice.residue
      let statement := replayStatement slice.level slice.residue
      body := body.push s!"theorem {lemmaName} :\n    {statement} := by decide +kernel"
    writeModule output name #["LeanPool.Collatz.BoundedSieve"]
      "# Bounded descent for selected residue classes" body
  return modules

private def checkedSubtree (modules : ReplayModules) :
    Nat → Nat → Nat → Except String (Array String × Array String)
  | depth, level, residue => do
    if let some file := modules.get? (level, residue) then
      return (#[file], #[])
    match depth with
    | 0 => throw s!"Missing residue {residue} at level {level}."
    | depth + 1 =>
      let rightResidue := residue + 2 ^ level
      let (leftImports, leftProof) ← checkedSubtree modules depth (level + 1) residue
      let (rightImports, rightProof) ← checkedSubtree modules depth (level + 1) rightResidue
      let left := className (level + 1) residue
      let right := className (level + 1) rightResidue
      let name := className level residue
      let statement := replayStatement level residue
      let lemmaText := s!"private theorem {name} :\n    {statement} :=\n" ++
        s!"  boundedSieve_of_children {left} {right}"
      return (leftImports ++ rightImports, (leftProof ++ rightProof).push lemmaText)

private def bounds (lower upper : Nat) : String :=
  s!"kallFrom (boundedSieve 434 1000 14 10) {lower} {upper - lower} = true"

private def joinRanges (single : Nat → String × Array String) (scale : Nat) :
    Nat → Nat → String × Array String
  | 0, lower => single lower
  | depth + 1, lower =>
    let half := 2 ^ depth
    let middle := lower + half
    let upper := middle + half
    let (left, leftProof) := joinRanges single scale depth lower
    let (right, rightProof) := joinRanges single scale depth middle
    let name := s!"range_{lower}_{upper}"
    let statement := bounds (scale * lower) (scale * upper)
    let length := half * scale
    let lemmaText := s!"private theorem {name} : {statement} :=\n" ++
      s!"  kallFrom_append (l1 := {length}) (l2 := {length}) {left} {right}"
    (name, (leftProof ++ rightProof).push lemmaText)

private def singleton (residue : Nat) : String × Array String :=
  let name := s!"singleton_{residue}"
  let statement := bounds residue (residue + 1)
  let proof := className 10 residue
  (name, #[s!"private theorem {name} : {statement} :=\n  kallFrom_single {proof}"])

private def writeAssembly (output : System.FilePath) (modules : ReplayModules)
    (index : Nat) : IO String := do
  let lower := 16 * index
  let upper := lower + 16
  let mut imports := #[modulePrefix ++ "Interval"]
  let mut body := #[]
  for residue in [lower:upper] do
    let (dependencies, proofs) ← IO.ofExcept (checkedSubtree modules 14 10 residue)
    imports := imports ++ dependencies
    body := body ++ proofs
  let (proof, joins) := joinRanges singleton 1 4 lower
  let statement := bounds lower upper
  let name := "Sieve.Assemble" ++ padded 2 index
  let finalProof := s!"theorem block_{lower}_{upper} : {statement} := {proof}"
  writeModule output name imports "# Combine the checked residue classes in a block"
    ((body ++ joins).push finalProof)
  return modulePrefix ++ name

/-- Regenerate all packed descent replays and assemblies in the given output directory. -/
def run (output : System.FilePath) : IO Unit := do
  let groups := groupFiles (← IO.ofExcept partition)
  let modules ← writeReplays output groups
  let imports ← (List.range 64).toArray.mapM (writeAssembly output modules)
  let blockName (block : Nat) := (s!"block_{block * 16}_{(block + 1) * 16}", #[])
  let (proof, joins) := joinRanges blockName 16 6 0
  let statement := bounds 0 1024
  writeModule output "Sieve" imports "# Kernel verification over all initial residues"
    (joins.push s!"theorem boundedDescentReplay : {statement} := {proof}")
  IO.println s!"{groups.size} replay modules"

end Collatz.Certificate.Regenerate
