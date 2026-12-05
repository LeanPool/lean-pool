/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PartialGreen
public import LeanPool.WeightedClockIdentifiability.PositiveResponse

/-! Actual stationary normalization on a finite network with paths to the
sensor. Direct root access at every hidden vertex is unnecessary. -/

@[expose] public section

namespace CXS61.PartialStationarity
open Matrix PhysicalResponse PhysicalRankOne PositiveResponse PartialGreen
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- The linear solve on the hidden states of the generator. -/
noncomputable def hiddenSolve (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  (killed L)⁻¹ *ᵥ injections L
/-- The total mass of the unnormalized stationary solution. -/
noncomputable def total (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  1 + ∑ i, hiddenSolve L i

lemma total_pos (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0)
    (hn : ∀ i j, 0 ≤ (killed L)⁻¹ i j) : 0 < total L := by
  have ha : ∀ i, 0 ≤ injections L i := by
    intro i
    exact neg_nonneg.mpr (hoff i.succ 0 (Fin.succ_ne_zero i))
  have hx : ∀ i, 0 ≤ hiddenSolve L i := by
    intro i
    change 0 ≤ ∑ j, (killed L)⁻¹ i j * injections L j
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hn i j) (ha j))
  have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hx i)
  dsimp [total]
  linarith

/-- Conservation identifies the actual row-replaced normalization matrix
with the Schur matrix built from the full killed system and root injections. -/
lemma normalization_coordinates (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hc : ∀ j, ∑ i, L i j = 0) :
    (normalized L).submatrix rootEquiv rootEquiv =
      PhysicalRankOne.normalizationMatrix (killed L) (injections L) := by
  rw [PositiveResponse.normalized_coordinates L hc,
    PhysicalStationarity.normalizationMatrix, ← killed_coordinates L hc]
  rfl

/-- All normalization and killed determinants are derived from actual
conservation, signs and sensor-reaching paths. -/
theorem connected_determinants (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hc : ∀ j, ∑ i, L i j = 0)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0)
    (hr : ∀ i : Fin n, Relation.ReflTransGen (fun i j => L j i < 0) i.succ 0) :
    (normalized L).det ≠ 0 ∧ (killed L).det ≠ 0 ∧ 0 < total L := by
  obtain ⟨hu, hn, _⟩ := physical_killed_prerequisites L hc hoff hr
  change IsUnit (killed L) at hu
  have hz := total_pos L hoff hn
  have ht : normalizer (killed L) (injections L) = total L := rfl
  have hM : IsUnit (PhysicalRankOne.normalizationMatrix (killed L) (injections L)) := by
    cases hu.nonempty_invertible
    have hsch : IsUnit ((1 : Matrix Unit Unit ℝ) - (oneRow
      : Matrix Unit (Fin n) ℝ) * (⅟(killed L) : Matrix (Fin n) (Fin n) ℝ) *
        (-column (injections L))) := by
      rw [Matrix.invOf_eq_nonsing_inv, normalization_schur, ht]
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      simpa [Matrix.det_unique] using (isUnit_iff_ne_zero.mpr (ne_of_gt hz))
    cases hsch.nonempty_invertible
    let : Invertible (fromBlocks (1 : Matrix Unit Unit ℝ)
        (oneRow : Matrix Unit (Fin n) ℝ) (-column (injections L)) (killed L)) :=
      Matrix.fromBlocks₂₂Invertible _ _ _ _
    change IsUnit (fromBlocks (1 : Matrix Unit Unit ℝ)
      (oneRow : Matrix Unit (Fin n) ℝ) (-column (injections L)) (killed L))
    exact isUnit_of_invertible _
  refine ⟨?_, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu), hz⟩
  rw [← Matrix.det_submatrix_equiv_self rootEquiv (normalized L),
      normalization_coordinates L hc]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hM)

/-- Any actual normalized stationary law has a strictly positive sensor
occupation and the hidden coordinates supplied by the full killed solve. -/
theorem stationary_coordinates (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hc : ∀ j, ∑ i, L i j = 0)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0)
    (hr : ∀ i : Fin n, Relation.ReflTransGen (fun i j => L j i < 0) i.succ 0)
    (π : Fin (n+1) → ℝ) (hπ : IsNormalizedStationary L π) :
    π 0 = (total L)⁻¹ ∧ (∀ i, π i.succ = π 0 * hiddenSolve L i) ∧ 0 < π 0 := by
  obtain ⟨hu, hn, _⟩ := physical_killed_prerequisites L hc hoff hr
  change IsUnit (killed L) at hu
  have hz := total_pos L hoff hn
  have hh : killed L *ᵥ (fun i => π i.succ) = π 0 • injections L := by
    ext i
    have hs := congrFun hπ.1 i.succ
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply] at hs
    change (∑ j : Fin n, L i.succ j.succ * π j.succ) = π 0 * (-L i.succ 0)
    linarith
  have hx : (fun i => π i.succ) = π 0 • hiddenSolve L := by
    have h := congrArg (fun v => (killed L)⁻¹ *ᵥ v) hh
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec,
      Matrix.mulVec_smul] at h
    exact h
  have h0 : π 0 * total L = 1 := by
    have hs := hπ.2
    rw [Fin.sum_univ_succ] at hs
    simp_rw [show ∀ i, π i.succ = π 0 * hiddenSolve L i from fun i => congrFun hx i] at hs
    rw [← Finset.mul_sum] at hs
    dsimp [total]
    linarith
  have hp : π 0 = (total L)⁻¹ := by
    simpa only [one_div] using (eq_div_iff (ne_of_gt hz)).mpr h0
  exact ⟨hp, fun i => congrFun hx i, by rw [hp]; exact inv_pos.mpr hz⟩

/-- The normalized-system inverse constructs an actual stationary law;
stationarity and normalization are verified independently of response ratios. -/
noncomputable def law (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin (n+1) → ℝ :=
  (normalized L)⁻¹ *ᵥ Pi.single 0 1

theorem law_stationary_unique (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hc : ∀ j, ∑ i, L i j = 0)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0)
    (hr : ∀ i : Fin n, Relation.ReflTransGen (fun i j => L j i < 0) i.succ 0) :
    IsNormalizedStationary L (law L) ∧ 0 < law L 0 ∧
      (∀ π, IsNormalizedStationary L π → π = law L) := by
  obtain ⟨hm, _, _⟩ := connected_determinants L hc hoff hr
  have hs : normalized L *ᵥ law L = Pi.single 0 1 := by
    rw [law, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),
      Matrix.one_mulVec]
  have hsum : ∑ i, law L i = 1 := by
    simpa [normalized, Matrix.mulVec, dotProduct] using congrFun hs 0
  have hhidden : ∀ i : Fin n, (L *ᵥ law L) i.succ = 0 := by
    intro i
    simpa [normalized, Matrix.mulVec, dotProduct, Fin.succ_ne_zero] using congrFun hs i.succ
  have hall : ∑ i, (L *ᵥ law L) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]
  rw [Fin.sum_univ_succ] at hall
  simp only [hhidden, Finset.sum_const_zero, add_zero] at hall
  have hstat : IsNormalizedStationary L (law L) := by
    refine ⟨?_, hsum⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hall
    · exact hhidden j
  refine ⟨hstat, (stationary_coordinates L hc hoff hr _ hstat).2.2, ?_⟩
  intro π hπ
  have hn := normalized_mulVec L π hπ
  have h := congrArg (fun v => (normalized L)⁻¹ *ᵥ v) hn
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),
    Matrix.one_mulVec, law] using h

end
end CXS61.PartialStationarity
