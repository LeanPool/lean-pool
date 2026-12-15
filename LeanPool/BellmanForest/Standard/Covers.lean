/-
Copyright (c) 2026 Jean-Charles Gouleau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.BellmanForest.RotationTree
public import LeanPool.BellmanForest.Standard.Polyline

/-!
# Finite sets of contact points

A plan contacted by every rotation of a tree only matters through its contact
points. Walking the polygon through them in time order keeps every contact and
is no longer, and any polygon through a list covering every rotation is again
a contacted plan.
-/

@[expose] public section


namespace BellmanForest

namespace RotationTree

variable (tree : RotationTree)

/-- Every rotation of the tree has its three contacts among `points`. -/
def Covers (points : List ℂ) : Prop :=
  ∀ rotation < tree.headings.length, ∃ chosen : ℕ → ℂ, (∀ edge < 3, chosen edge ∈ points) ∧
    (tree.offset rotation : ℝ) ≤ ∑ edge ∈ Finset.range 3,
      pairing (tree.contactOf (rotation, edge)) (chosen edge)

variable {tree}

/-- The polygon through a covering list, walked at unit speed, is contacted. -/
theorem contacted_polyline {points : List ℂ} (covers : tree.Covers points) :
    ∃ times, tree.Contacted (polyline points) (chordLength points) times := by
  have each : ∀ rotation, ∃ times : ℕ → ℝ, rotation < tree.headings.length →
      (∀ edge, times edge ∈ Set.Icc 0 (chordLength points)) ∧
        (tree.offset rotation : ℝ) ≤ ∑ edge ∈ Finset.range 3,
          pairing (tree.contactOf (rotation, edge)) (polyline points (times edge)) := by
    intro rotation
    by_cases rotation_valid : rotation < tree.headings.length
    · obtain ⟨chosen, chosen_mem, reached⟩ := covers rotation rotation_valid
      have meets : ∀ edge, ∃ time ∈ Set.Icc 0 (chordLength points),
          edge < 3 → polyline points time = chosen edge := by
        intro edge
        by_cases edge_valid : edge < 3
        · obtain ⟨index, inside, found⟩ := List.mem_iff_getElem.mp (chosen_mem edge edge_valid)
          exact ⟨arrival points index, arrival_mem _ _, fun _ => by
            rw [polyline_arrival points index inside, found]⟩
        · exact ⟨0, ⟨le_rfl, chordLength_nonneg _⟩, fun inside => absurd inside edge_valid⟩
      choose times within hits using meets
      refine ⟨times, fun _ => ⟨within, reached.trans_eq (Finset.sum_congr rfl fun edge member =>
          ?_)⟩⟩
      rw [hits edge (Finset.mem_range.mp member)]
    · exact ⟨fun _ => 0, fun inside => absurd inside rotation_valid⟩
  choose times chosen using each
  exact ⟨times, fun rotation rotation_valid => chosen rotation rotation_valid⟩

/-- A contacted 1-Lipschitz plan from the origin leaves a covering list from
the origin, no longer than the plan: its contact points in time order. -/
theorem covers_of_contacted {γ : ℝ → ℂ} {length : ℝ} {times : ℕ → ℕ → ℝ}
    (lipschitz : LipschitzWith 1 γ) (origin : γ 0 = 0) (contacted : tree.Contacted γ length times)
    (nonneg : 0 ≤ length) :
    ∃ points : List ℂ, points.head? = some 0 ∧ chordLength points ≤ length ∧ tree.Covers points :=
        by
  let contactTimes := (List.range tree.headings.length).flatMap fun rotation =>
    (List.range 3).map (times rotation)
  let sorted := contactTimes.mergeSort fun first second => decide (first ≤ second)
  have sorted_pairwise : sorted.Pairwise fun first second => decide (first ≤ second) :=
    List.pairwise_mergeSort (fun _ _ _ first second => by
      simp only [decide_eq_true_eq] at *; exact first.trans second)
      (fun first second => by simpa using le_total first second) contactTimes
  have member_within : ∀ time ∈ sorted, time ∈ Set.Icc 0 length := by
    intro time member
    simp only [sorted, List.mem_mergeSort, contactTimes, List.mem_flatMap, List.mem_range,
      List.mem_map] at member
    obtain ⟨rotation, rotation_valid, edge, _, rfl⟩ := member
    exact ((contacted rotation rotation_valid).1 edge)
  have chain : (0 :: sorted).IsChain (· ≤ ·) := by
    refine List.Pairwise.isChain (List.pairwise_cons.mpr ⟨fun time member =>
      (member_within time member).1, ?_⟩)
    exact sorted_pairwise.imp fun ordered => by simpa using ordered
  refine ⟨(0 :: sorted).map γ, by simp [origin], ?_, fun rotation rotation_valid => ?_⟩
  · simpa using chordLength_map_le lipschitz chain
      (fun time member => (member_within time member).2) nonneg
  · refine ⟨fun edge => γ (times rotation edge), fun edge edge_valid => ?_,
      (contacted rotation rotation_valid).2⟩
    refine List.mem_map.mpr ⟨times rotation edge, List.mem_cons_of_mem _ ?_, rfl⟩
    simp only [sorted, List.mem_mergeSort, contactTimes, List.mem_flatMap, List.mem_range,
      List.mem_map]
    exact ⟨rotation, rotation_valid, edge, edge_valid, rfl⟩

end RotationTree

end BellmanForest
