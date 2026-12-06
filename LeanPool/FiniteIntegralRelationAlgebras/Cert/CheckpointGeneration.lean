/-
Copyright (c) 2026 Chris Henson and Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson, Lean Pool contributors
-/

module

public import LeanPool.FiniteIntegralRelationAlgebras.Cert.Elim

/-! # Regenerating weighted orbit checkpoints -/

public section

namespace RACert

/-- Choose replay cut positions relative to the given slice. Balance evaluated leaves and
prefer changes in the representative's high bits near each cut to retain table sharing. -/
def replayCheckpointCuts (budget : ℕ) (segment : List (ℕ × ℕ)) (evidence : List ℕ) :
    List ℕ :=
  let active := evaluatedPositions 0 segment evidence
  let pieces := (active.length + budget - 1) / budget
  (List.range (pieces - 1)).map fun part =>
    let center := active.length * (part + 1) / pieces
    let lower := max 1 (center - 2)
    let upper := min active.length (center + 3)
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
