/-
Copyright (c) 2026 Chris Henson and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson, Lean Pool contributors
-/

module

public import LeanPool.FiniteIntegralRelationAlgebras.Cert.Elim

/-! # Regenerating weighted orbit checkpoints

The replay changes use one budget per certificate module. Identify the original splits
in the module at `d62c08d89733f3928c5665755c6c8d36a87047d3`.

* Use budget 96 for `Atoms7/S2N2/C0/S8`, `Atoms7/S2N2/C0/S25`, and `Atoms7/S2N2/C0/S48`.
* For other modules whose original source has a `replayCount` instance using
  `decideSumEvESplit`, use budget 38.
* For the remaining modules under `S2N2`, use budget 60.
* For all remaining modules, use budget 48.

Keep each original split and run `replayCheckpointCuts` independently on its two slices,
using matching `take` and `drop` operations on the segment and evidence. Run the same
planner on the whole segment for each replay without an original split. The returned
cuts are offsets from the start of the given slice. For the generated proof, use the
difference between successive offsets as the length of the next piece.

Run `replayCheckpointSubtotal` on each piece. Start the segment or the prefix of an
original split at zero. Start the suffix at the original split's subtotal. Pass each
resulting subtotal to the next piece as its starting accumulator. For example,
`S2N2/C0/S25` uses budget 96. The planner returns `[80]` for its originally unsplit
`seg2`, and the first piece leaves subtotal 1,372,064.
-/

public section

namespace RACert

/-- Choose replay cut positions relative to the given slice. Balance evaluated leaves and
prefer changes in the representative's high bits near each cut to retain table sharing.
A zero budget produces no cuts. -/
def replayCheckpointCuts (budget : ℕ) (segment : List (ℕ × ℕ)) (evidence : List ℕ) :
    List ℕ :=
  let active := evaluatedPositions 0 segment evidence
  let pieces := (active.length + budget - 1) / budget
  -- Adjacent centers differ by at least this gap. Keep their search windows disjoint.
  let minimumGap := active.length / pieces
  let radius := min 2 ((minimumGap - 1) / 2)
  (List.range (pieces - 1)).map fun part =>
    let center := active.length * (part + 1) / pieces
    let lower := max 1 (center - radius)
    let upper := min active.length (center + radius + 1)
    let splitRank := fun offset =>
      let cut := active.getD offset 0
      ((segment.getD (cut - 1) (0, 0)).1 ^^^ (segment.getD cut (0, 0)).1).log2
    let distance := fun offset => max (center - offset) (offset - center)
    let best := (List.range' lower (upper - lower)).foldl (fun chosen candidate =>
      let chosenRank := splitRank chosen
      let candidateRank := splitRank candidate
      if chosenRank < candidateRank ||
          (chosenRank == candidateRank && distance candidate < distance chosen) then
        candidate
      else chosen) lower
    active.getD best 0
where
  evaluatedPositions : ℕ → List (ℕ × ℕ) → List ℕ → List ℕ
    | _, [], _ => []
    | index, _ :: segment, [] => index :: evaluatedPositions (index + 1) segment []
    | index, _ :: segment, 0 :: evidence => index :: evaluatedPositions (index + 1) segment evidence
    | index, _ :: segment, (_ + 1) :: evidence => evaluatedPositions (index + 1) segment evidence

/-- Regenerate the cumulative subtotal for one slice of a weighted orbit certificate.
The evidence list advances alongside the representatives. Missing and zero codes require
evaluation. Positive evidence codes contribute zero. The proof replays and checks
each slice with `Problem.sumEvE` in the kernel. -/
noncomputable def replayCheckpointSubtotal (b m : ℕ) (qt : QTree) (owners : List QTree) :
    List (ℕ × ℕ) → List ℕ → ℕ → ℕ
  | [], _, accumulator => accumulator
  | entry :: segment, [], accumulator =>
    forceL (Nat.add accumulator (Nat.mul entry.2 (Problem.leafE b m qt owners entry.1))) fun next =>
      replayCheckpointSubtotal b m qt owners segment [] next
  | entry :: segment, 0 :: evidence, accumulator =>
    forceL (Nat.add accumulator (Nat.mul entry.2 (Problem.leafE b m qt owners entry.1))) fun next =>
      replayCheckpointSubtotal b m qt owners segment evidence next
  | _ :: segment, (_ + 1) :: evidence, accumulator =>
    replayCheckpointSubtotal b m qt owners segment evidence accumulator

end RACert
