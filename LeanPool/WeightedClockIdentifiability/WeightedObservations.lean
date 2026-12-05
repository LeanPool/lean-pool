/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalResponse
public import LeanPool.WeightedClockIdentifiability.CycleAffinity

/-! Source-row weight reduction at the actual stationary-law level. This is
established reweighting algebra, not a new identifiability theorem. The bridge
from original rooted-tree polynomials to stationary laws remains separate. -/

@[expose] public section

namespace CXS6106n.WeightedObservations
open Matrix
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The total mass used to normalize the weighted observations. -/
def mass (W p : V → ℝ) : ℝ := ∑ i, W i * p i
/-- The law obtained by applying the sensor weights before normalization. -/
def weightedLaw (W p : V → ℝ) : V → ℝ := fun i => W i * p i / mass W p

omit [DecidableEq V] in
theorem mass_pos (W p : V → ℝ) (hW : ∀ i, 0 < W i) (hp : ∀ i, 0 < p i) :
    0 < mass W p := by
  exact Finset.sum_pos (fun i _ => mul_pos (hW i) (hp i)) Finset.univ_nonempty

theorem weighted_stationary_law (L : Matrix V V ℝ) (W p : V → ℝ)
    (hW : ∀ i, 0 < W i) (hp : ∀ i, 0 < p i) (hstat : L *ᵥ p = 0) :
    (L * diagonal (fun i => 1 / W i)) *ᵥ weightedLaw W p = 0 ∧
    (∑ i, weightedLaw W p i) = 1 ∧ (∀ i, 0 < weightedLaw W p i) := by
  have hm := mass_pos W p hW hp
  have hc : diagonal (fun i => 1 / W i) *ᵥ weightedLaw W p = (mass W p)⁻¹ • p := by
    ext i
    simp only [Matrix.mulVec_diagonal, weightedLaw, Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt (hW i), ne_of_gt hm]
  refine ⟨?_,?_,?_⟩
  · rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul, hstat, smul_zero]
  · simp only [weightedLaw, ← Finset.sum_div]
    exact div_self (ne_of_gt hm)
  · intro i; exact div_pos (mul_pos (hW i) (hp i)) hm

omit [DecidableEq V] in
theorem sensor_dilution (W p : V → ℝ) (root : V) (R : ℝ)
    (hW : ∀ i, 0 < W i) (hp : ∀ i, 0 < p i)
    (hR : 0 < R) (hbound : R ≤ W root) :
    R * p root / mass W p = (R / W root) * weightedLaw W p root ∧
    0 < R / W root ∧ R / W root ≤ 1 := by
  refine ⟨?_,div_pos hR (hW root),(div_le_one (hW root)).mpr hbound⟩
  unfold weightedLaw
  field_simp [ne_of_gt (hW root), ne_of_gt (mass_pos W p hW hp)]

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
omit [DecidableEq E] in
theorem effective_edge_generator (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (W : Fin (n + 1) → ℝ) :
    CXS61.PhysicalResponse.rateGenerator src dst
      (fun e => f e / W (src e)) (fun e => r e / W (dst e)) =
    CXS61.PhysicalResponse.rateGenerator src dst f r * diagonal (fun i => 1 / W i) := by
  have hV : CXS61.PhysicalResponse.edgeRateTranspose src dst
      (fun e => f e / W (src e)) (fun e => r e / W (dst e)) =
      (CXS61.PhysicalResponse.edgeRateTranspose src dst f r *
        diagonal (fun i => 1 / W i) : Matrix E (Fin (n+1)) ℝ) := by
    ext e i
    simp only [CXS61.PhysicalResponse.edgeRateTranspose, Matrix.mul_diagonal]
    by_cases hs : i = src e
    · by_cases hd : i = dst e
      · have he : src e = dst e := hs.symm.trans hd
        simp [hs, he, div_eq_mul_inv]
        ring
      · have he : src e ≠ dst e := fun h => hd (hs.trans h)
        simp [hs, he, div_eq_mul_inv]
    · by_cases hd : i = dst e
      · have he : dst e ≠ src e := fun h => hs (hd.trans h)
        simp [hd, he, div_eq_mul_inv]
      · simp [hs, hd]
  simp only [CXS61.PhysicalResponse.rateGenerator]
  rw [hV]
  exact (Matrix.mul_assoc (CXS61.PhysicalResponse.edgeIncidence src dst)
    (CXS61.PhysicalResponse.edgeRateTranspose src dst f r)
    (diagonal (fun i => 1 / W i))).symm

end
end CXS6106n.WeightedObservations
