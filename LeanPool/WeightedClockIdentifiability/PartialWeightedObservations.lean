/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.WeightedObservations
public import LeanPool.WeightedClockIdentifiability.ConnectedEdgeResponse

/-! Fixed positive state weights and unknown gain for actual connected finite
edge networks. The effective stationary law is derived from stationarity and
normalization; no global root star or matrix-tree representation is assumed. -/

@[expose] public section

namespace CXS6106n.PartialWeightedObservations
open Matrix CXS61.PhysicalResponse CXS61.PhysicalRankOne CXS61.PositiveResponse
open CXS61.PartialStationarity CXS61.PartialGreen
open WeightedObservations ConnectedEdgeResponse
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Every actual normalized stationary coordinate is nonnegative. Root
positivity is sufficient below; strict positivity of every coordinate is not
assumed as a premise. -/
theorem stationary_nonneg (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hcol : ∀ j, ∑ i, L i j = 0)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0)
    (hpath : ∀ i : Fin n, Relation.ReflTransGen (fun i j => L j i < 0) i.succ 0)
    (π : Fin (n+1) → ℝ) (hπ : IsNormalizedStationary L π) :
    ∀ i, 0 ≤ π i := by
  have hc := stationary_coordinates L hcol hoff hpath π hπ
  have hn := (physical_killed_prerequisites L hcol hoff hpath).2.1
  intro i
  refine Fin.cases (le_of_lt hc.2.2) (fun j => ?_) i
  rw [hc.2.1 j]
  apply mul_nonneg (le_of_lt hc.2.2)
  change 0 ≤ ∑ k, (killed L)⁻¹ j k * injections L k
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (hn j k) (neg_nonneg.mpr (hoff k.succ 0 (Fin.succ_ne_zero k)))

/-- Positive root mass and positive fixed weights imply a positive weighted
normalizer even when only nonnegative hidden occupations are available. -/
theorem mass_pos_of_root (W π : Fin (n + 1) → ℝ)
    (hW : ∀ i, 0 < W i) (hπ : ∀ i, 0 ≤ π i) (hroot : 0 < π 0) :
    0 < mass W π := by
  have hs : 0 ≤ ∑ i : Fin n, W i.succ * π i.succ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hW i.succ)) (hπ i.succ))
  have hr := mul_pos (hW 0) hroot
  simpa only [mass, Fin.sum_univ_succ] using add_pos_of_pos_of_nonneg hr hs

/-- Algebraic reweighting establishes the actual stationary and normalization
conditions for the effective source-scaled generator. -/
theorem weighted_stationary (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (W π : Fin (n + 1) → ℝ) (hW : ∀ i, 0 < W i)
    (hm : 0 < mass W π) (hπ : IsNormalizedStationary L π) :
    IsNormalizedStationary (L * diagonal (fun i => 1 / W i)) (weightedLaw W π) := by
  have hd : diagonal (fun i => 1 / W i) *ᵥ weightedLaw W π =
      (mass W π)⁻¹ • π := by
    ext i
    simp only [Matrix.mulVec_diagonal, weightedLaw, Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt (hW i), ne_of_gt hm]
  refine ⟨?_,?_⟩
  · rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul, hπ.1, smul_zero]
  · simp only [weightedLaw, ← Finset.sum_div]
    exact div_self (ne_of_gt hm)

omit [DecidableEq E] in
/-- The effective law is the actual uniquely normalized stationary law of
rates divided by their source-state weights. -/
theorem effective_law (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (W : Fin (n + 1) → ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hW : ∀ i, 0 < W i) (hc : ConnectedToSensor src dst) :
    law (rateGenerator src dst (fun e => f e / W (src e)) (fun e => r e / W (dst e))) =
      weightedLaw W (law (rateGenerator src dst f r)) := by
  classical
  let L := rateGenerator src dst f r
  have hcol := rateGenerator_column_sum src dst f r
  have hoff := rateGenerator_offdiag_nonpos src dst f r
    (fun e => le_of_lt (hf e)) (fun e => le_of_lt (hr e))
  have hp := positive_paths src dst f r hf hr hc
  have hstat := law_stationary_unique L hcol hoff hp
  have hm := mass_pos_of_root W (law L) hW
    (stationary_nonneg L hcol hoff hp _ hstat.1) hstat.2.1
  have he : IsNormalizedStationary
      (rateGenerator src dst (fun e => f e / W (src e)) (fun e => r e / W (dst e)))
      (weightedLaw W (law L)) := by
    rw [effective_edge_generator]
    exact weighted_stationary L W (law L) hW hm hstat.1
  have hfe : ∀ e, 0 < f e / W (src e) := fun e => div_pos (hf e) (hW _)
  have hre : ∀ e, 0 < r e / W (dst e) := fun e => div_pos (hr e) (hW _)
  exact ((law_stationary_unique _
    (rateGenerator_column_sum src dst _ _)
    (rateGenerator_offdiag_nonpos src dst _ _ (fun e => le_of_lt (hfe e))
      (fun e => le_of_lt (hre e)))
    (positive_paths src dst _ _ hfe hre hc)).2.2 _ he).symm

/-- Literal physical weighted sensor reading, with weights and gain held fixed
through the symmetric barrier experiment. -/
noncomputable def reading (src dst : E → Fin (n + 1)) (f r : E → ℝ)
    (W : Fin (n + 1) → ℝ) (R : ℝ) (c : E → ℝ) : ℝ :=
  R * law (rateGenerator src dst (fun e => (1+c e)*f e)
    (fun e => (1+c e)*r e)) 0 /
      mass W (law (rateGenerator src dst (fun e => (1+c e)*f e)
        (fun e => (1+c e)*r e)))

omit [DecidableEq E] in
/-- The weighted reading equals an actual effective-rate occupation reading
at every positive symmetric barrier. R may be any positive fixed gain; the
optional physical dilution bound is separated below. -/
theorem reading_eq_effective (src dst : E → Fin (n + 1)) (f r c : E → ℝ)
    (W : Fin (n + 1) → ℝ) (R : ℝ) (hf : ∀ e, 0 < f e) (hr : ∀ e, 0 < r e)
    (hW : ∀ i, 0 < W i) (hb : ∀ e, 0 < 1 + c e) (hc : ConnectedToSensor src dst) :
    reading src dst f r W R c = ConnectedEdgeResponse.reading src dst
      (fun e => f e / W (src e)) (fun e => r e / W (dst e)) (R / W 0) c := by
  have he := effective_law src dst (fun e => (1+c e)*f e)
    (fun e => (1+c e)*r e) W (fun e => mul_pos (hb e) (hf e))
    (fun e => mul_pos (hb e) (hr e)) hW hc
  have hfe : (fun e => (1+c e)*f e / W (src e)) =
      (fun e => (1+c e)*(f e / W (src e))) := by ext e; ring
  have hre : (fun e => (1+c e)*r e / W (dst e)) =
      (fun e => (1+c e)*(r e / W (dst e))) := by ext e; ring
  rw [hfe,hre] at he
  rw [ConnectedEdgeResponse.reading, he]
  simp only [reading, weightedLaw]
  field_simp [ne_of_gt (hW 0)]

/-- The source's R≤W₀ assumption makes the effective gain a dilution factor. -/
theorem effective_dilution (W : Fin (n + 1) → ℝ) (R : ℝ)
    (hW : ∀ i, 0 < W i) (hR : 0 < R) (hbound : R ≤ W 0) :
    0 < R / W 0 ∧ R / W 0 ≤ 1 :=
  ⟨div_pos hR (hW 0), (div_le_one (hW 0)).mpr hbound⟩

end
end CXS6106n.PartialWeightedObservations
