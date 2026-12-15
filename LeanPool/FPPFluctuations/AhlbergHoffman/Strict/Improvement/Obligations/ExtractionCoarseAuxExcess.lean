/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceExcessLowerAux

/-!
# Helpers for `extraction_coarse`: the total excess of the retained pieces

The excess of the whole walk splits additively at the vertex indices; the two end fragments (within
`3K` of an end of
the walk) have excess at least `-C n`; hence the pieces' excesses sum to at most `Q_n(γ) + 2 C n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The `i`-th vertex of the support equals `getVert`. -/
theorem getD_eq_getVert {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) {i : ℕ} (hi : i < γ.support.length) :
    γ.support.getD i s₀ = γ.getVert i := by
  rw [SimpleGraph.Walk.getVert_eq_getD_support, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem getD_support_zero {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) : γ.support.getD 0 s₀ = s₀ := by
  rw [getD_eq_getVert γ (by rw [SimpleGraph.Walk.length_support]; omega)]
  exact γ.getVert_zero

theorem getD_support_length {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) : γ.support.getD γ.length s₀ =
  s₁ := by
  rw [getD_eq_getVert γ (by rw [SimpleGraph.Walk.length_support]; omega)]
  exact γ.getVert_length

theorem segmentCost_add (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) : segmentCost ω γ i k = segmentCost ω γ i j + segmentCost ω γ j k := by
  unfold segmentCost
  have h1 : k - i = (j - i) + (k - j) := by omega
  have hd : (γ.darts.drop i).drop (j - i) = γ.darts.drop j := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [h1, List.take_add, List.map_append, List.sum_append, hd]

theorem walkExcess_eq_segmentExcess (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {u v : ℤ × ℤ}
    (γ : grid.Walk u v) : walkExcess h n ω γ = segmentExcess h n ω γ 0 γ.length := by
  unfold walkExcess segmentExcess segmentCost walkCost
  rw [getD_support_zero, getD_support_length]
  have hlen : (γ.darts.drop 0).take (γ.length - 0) = γ.darts := by
    rw [List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (by simp)
  rw [hlen, NNReal.coe_list_sum, List.map_map]
  rfl

theorem segmentExcess_add (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {u v : ℤ × ℤ} (γ : grid.Walk u
  v)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    segmentExcess h n ω γ i k = segmentExcess h n ω γ i j + segmentExcess h n ω γ j k := by
  unfold segmentExcess
  rw [segmentCost_add ω γ hij hjk]
  have : toPlane (γ.support.getD k u) - toPlane (γ.support.getD i u) =
      (toPlane (γ.support.getD j u) - toPlane (γ.support.getD i u)) +
        (toPlane (γ.support.getD k u) - toPlane (γ.support.getD j u)) := by abel
  rw [this, map_add]
  ring

theorem frag_lower (g : RoadGeometry f) (K : ℕ) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (n : ℕ+) (ω : Config) {s₀ s₁ : ℤ × ℤ} (γ : grid.Walk s₀ s₁) (i j : ℕ), i ≤
      j →
      abDist g n (γ.support.getD i s₀) (γ.support.getD j s₀) ≤ 3 * (K : ℝ) →
        -(Cf * (n : ℝ)) ≤ segmentExcess f.h n ω γ i j := by
  obtain ⟨C, hC, hbound⟩ := PieceExcessLowerAux.displacement_bound g (2 * K)
  refine ⟨C, hC, ?_⟩
  intro n ω s₀ s₁ γ i j _ hd
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hd' : abDist g n (γ.support.getD i s₀) (γ.support.getD j s₀) ≤ 2 * ((2 * K : ℕ) : ℝ) := by
    push_cast
    linarith
  have hb := hbound n _ _ hd'
  have hcost := segmentCost_nonneg ω γ i j
  have htilt := tilt_mul_le f n (toPlane (γ.support.getD j s₀) - toPlane (γ.support.getD i s₀))
  unfold segmentExcess
  linarith

theorem segmentExcess_range_sum (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {u v : ℤ × ℤ} (γ :
  grid.Walk u v)
    (m' : ℕ) (c : ℕ → ℕ) (hc : ∀ i, i < m' → c i ≤ c (i + 1)) :
    ∀ m, m ≤ m' → c 0 ≤ c m ∧
      ∑ i ∈ Finset.range m, segmentExcess h n ω γ (c i) (c (i + 1)) = segmentExcess h n ω γ (c 0)
        (c m) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨le_rfl, ?_⟩
    simp [segmentExcess_self]
  | succ m ih =>
    intro hm
    obtain ⟨h0, hs⟩ := ih (by omega)
    have hcm := hc m (by omega)
    refine ⟨h0.trans hcm, ?_⟩
    rw [Finset.sum_range_succ, hs, segmentExcess_add h n ω γ h0 hcm]

theorem sum_pieces_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) {u v : ℤ × ℤ} (γ : grid.Walk u v)
    (m' : ℕ) (c : ℕ → ℕ) (hc : ∀ i, i < m' → c i ≤ c (i + 1)) (hcm : c m' ≤ γ.length)
    (B : ℝ) (hB0 : -B ≤ segmentExcess h n ω γ 0 (c 0))
    (hB1 : -B ≤ segmentExcess h n ω γ (c m') γ.length) :
    ∑ i ∈ Finset.range m', segmentExcess h n ω γ (c i) (c (i + 1)) ≤ walkExcess h n ω γ + 2 * B :=
      by
  obtain ⟨h0, hs⟩ := segmentExcess_range_sum h n ω γ m' c hc m' le_rfl
  have e1 := segmentExcess_add h n ω γ (Nat.zero_le (c 0)) (h0.trans hcm)
  have e2 := segmentExcess_add h n ω γ h0 hcm
  rw [hs, walkExcess_eq_segmentExcess]
  linarith

end AhlbergHoffman.Strict.Improvement.ExtractionCoarseAux
