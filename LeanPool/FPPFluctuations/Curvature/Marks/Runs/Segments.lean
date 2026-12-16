/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Runs.Fields
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Indexed segments of a layered walk. Indices record occurrences, including repeated sites. -/

@[expose] public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Walks in the square-lattice graph used by the channel estimates. -/
abbrev ChannelWalk := (latticeGraph 1).Walk

namespace ChannelWalk

variable {u v : Vertex 1} (p : ChannelWalk u v)

/-- The subwalk from vertex occurrence `a` to vertex occurrence `b`. -/
def segment (a b : ℕ) (hab : a ≤ b) : ChannelWalk (p.getVert a) (p.getVert b) :=
  ((p.drop a).take (b - a)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le hab])

theorem runs_segment_darts {a b : ℕ} (hab : a ≤ b) :
    (p.segment a b hab).darts = (p.darts.drop a).take (b - a) := by
  rw [segment, Walk.darts_copy, Walk.darts_take, Walk.darts_drop]

theorem runs_segment_support {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) {z : Vertex 1} :
    z ∈ (p.segment a b hab).support ↔ ∃ k, a ≤ k ∧ k ≤ b ∧ p.getVert k = z := by
  rw [Walk.mem_support_iff_exists_getVert]
  have hlen : (p.segment a b hab).length = b - a := by
    rw [segment, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  have hvør (i : ℕ) (hi : i ≤ b - a) :
      (p.segment a b hab).getVert i = p.getVert (a + i) := by
    rw [segment, Walk.getVert_copy, Walk.take_getVert, min_eq_right hi, Walk.drop_getVert]
  constructor
  · rintro ⟨i, rfl, hi⟩
    rw [hlen] at hi
    exact ⟨a + i, by omega, by omega, (hvør i hi).symm⟩
  · rintro ⟨k, hak, hkb, rfl⟩
    have hi : k - a ≤ b - a := by omega
    exact ⟨k - a, by rw [hvør _ hi, Nat.add_sub_of_le hak], hlen ▸ hi⟩

theorem runs_segment_mem_darts {a b : ℕ} (hab : a ≤ b) {d : (latticeGraph 1).Dart} :
    d ∈ (p.segment a b hab).darts ↔
      ∃ (i : ℕ) (hi : i < p.darts.length), a ≤ i ∧ i < b ∧ getElem p.darts i hi = d := by
  rw [runs_segment_darts, List.mem_iff_getElem]
  simp only [List.length_take, List.length_drop]
  constructor
  · rintro ⟨i, hi, hd⟩
    refine ⟨a + i, by omega, by omega, by omega, ?_⟩
    simpa only [List.getElem_take, List.getElem_drop] using hd
  · rintro ⟨i, hi, hia, hib, rfl⟩
    exact ⟨i - a, by omega, by simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le
      hia]⟩

theorem runs_segment_sublist {a b : ℕ} (hab : a ≤ b) :
    (p.segment a b hab).darts.Sublist p.darts := by
  rw [runs_segment_darts]
  exact (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem runs_segment_append {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    (p.segment a b hab).append (p.segment b d hbd) = p.segment a d (hab.trans hbd) := by
  apply Walk.darts_injective
  simp only [Walk.darts_append, runs_segment_darts]
  have hsum : d - a = (b - a) + (d - b) := by omega
  rw [hsum, List.take_add, List.drop_drop, Nat.add_sub_of_le hab]

theorem runs_segment_all :
    p.segment 0 p.length (Nat.zero_le _) = p.copy p.getVert_zero.symm p.getVert_length.symm := by
  apply Walk.darts_injective
  simp only [runs_segment_darts, List.drop_zero, Nat.sub_zero, Walk.darts_copy]
  rw [← Walk.length_darts, List.take_length]

theorem runs_segment_cost (T : TubeSetup) (ω : Config 1)
    {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    T.cost ω (p.segment a d (hab.trans hbd)) =
      T.cost ω (p.segment a b hab) + T.cost ω (p.segment b d hbd) := by
  rw [← p.runs_segment_append hab hbd, TubeSetup.tubes_cost_append]

theorem runs_whole_segment_cost (T : TubeSetup) (ω : Config 1) :
    T.cost ω (p.segment 0 p.length (Nat.zero_le _)) = T.cost ω p := by
  rw [runs_segment_all]
  unfold TubeSetup.cost reducedCost walkCost
  rw [Walk.darts_copy]
  simp only [Walk.getVert_zero, Walk.getVert_length]

theorem runs_dart_layer_mono {L : ℕ} {a b : ℤ} (hp : IsLayeredWalk L a b p)
    {i j : ℕ} (hij : i ≤ j) (hi : i < p.darts.length) (hj : j < p.darts.length) :
    layerOf L (tubesDartEdge (getElem p.darts i hi)) ≤
      layerOf L (tubesDartEdge (getElem p.darts j hj)) := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · have h := List.pairwise_iff_getElem.mp hp.2 (i := i) (j := j)
      (by simpa only [List.length_map] using hi) (by simpa only [List.length_map] using hj) hij
    simpa only [List.getElem_map, tubesDartEdge] using h

end ChannelWalk
end FPPCurvature
