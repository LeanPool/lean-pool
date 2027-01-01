/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowKernels

public import LeanPool.ThreeFourStateParity.ThreeState.RegularTwoState

public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Slow two-state variation and an explicit bound for the fast transient -/

@[expose] public section

noncomputable section
open Matrix Set MeasureTheory
open scoped BigOperators Matrix.Norms.Operator

namespace C153.RegularFastSlow
open C153.RegularTwoState

/-- The two-state matrix ring with the finite row-sum operator norm. -/
local instance : NormedRing Mat := Matrix.linftyOpNormedRing
/-- The two-state real-scalar algebra with the finite row-sum operator norm. -/
local instance : NormedAlgebra ℝ Mat := Matrix.linftyOpNormedAlgebra
/-- The two-state complex-scalar algebra with the finite row-sum operator norm. -/
local instance : NormedAlgebra ℂ Mat := Matrix.linftyOpNormedAlgebra

theorem norm_matrix_exp_le (A : Mat) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  simp only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  let p : ℕ → ℝ := fun n => ‖(n.factorial⁻¹ : ℝ) • A^n‖
  let q : ℕ → ℝ := fun n => (n.factorial⁻¹ : ℝ) • ‖A‖^n
  have hp : Summable p := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A
  have hq : Summable q := NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖A‖
  refine (norm_tsum_le_tsum_norm hp).trans (hp.tsum_le_tsum ?_ hq)
  intro n
  dsimp only [p, q]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

private theorem hasDerivAt_mulVec (A : ℝ → Mat) (x : ℝ → Vec) (t : ℝ)
    (A' : Mat) (x' : Vec) (hA : ∀ i j, HasDerivAt (fun u => A u i j) (A' i j) t)
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun u => A u *ᵥ x u) (A' *ᵥ x t + A t *ᵥ x') t := by
  apply hasDerivAt_pi.mpr
  intro i
  have dA (j : Fin 2) : HasDerivAt (fun u => A u i j) (A' i j) t := hA i j
  have dx (j : Fin 2) : HasDerivAt (fun u => x u j) (x' j) t := hasDerivAt_pi.mp hx j
  simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two,
    Pi.add_apply, add_left_comm, add_assoc, add_comm] using
    ((dA 0).fun_mul (dx 0)).fun_add ((dA 1).fun_mul (dx 1))

/-- Weighted variation-of-constants identity for a possibly nonnormal slow
matrix. Multiplication order is fixed by the physical column convention. -/
theorem slow_weighted_variation (G : Mat) (s f : ℝ → Vec) (t : ℝ)
    (hs : ∀ u, HasDerivAt s (G *ᵥ s u + f u) u) (hf : Continuous f) :
    (∫ u in 0..t, NormedSpace.exp ((-u) • G) *ᵥ f u) =
      NormedSpace.exp ((-t) • G) *ᵥ s t - s 0 := by
  have h (u : ℝ) : HasDerivAt (fun a : ℝ => NormedSpace.exp ((-a) • G) *ᵥ s a)
      (NormedSpace.exp ((-u) • G) *ᵥ f u) u := by
    have he (i j : Fin 2) : HasDerivAt (fun a : ℝ => NormedSpace.exp ((-a) • G) i j)
        ((-(NormedSpace.exp ((-u) • G) * G)) i j) u := by
      have hraw := ((entry i j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-G) u)
      change HasDerivAt (fun a : ℝ => NormedSpace.exp (a • (-G)) i j)
        ((NormedSpace.exp (u • (-G)) * (-G)) i j) u at hraw
      simpa only [smul_neg, neg_smul, mul_neg] using hraw
    have hp := hasDerivAt_mulVec (fun a : ℝ => NormedSpace.exp ((-a) • G)) s u _ _ he (hs u)
    simpa only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
      neg_add_cancel_left] using hp
  have hM : Continuous (fun u : ℝ => NormedSpace.exp ((-u) • G)) :=
    NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
  have hcont := hM.matrix_mulVec hf
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    (hcont.intervalIntegrable 0 t)
  simpa only [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using heq

theorem slow_variation_difference (G : Mat) (s f : ℝ → Vec) (t : ℝ)
    (hs : ∀ u, HasDerivAt s (G *ᵥ s u + f u) u) (hf : Continuous f) :
    s t - NormedSpace.exp (t • G) *ᵥ s 0 =
      NormedSpace.exp (t • G) *ᵥ (∫ u in 0..t, NormedSpace.exp ((-u) • G) *ᵥ f u) := by
  have he := slow_weighted_variation G s f t hs hf
  have hc : Commute (t • G) ((-t) • G) := ((Commute.refl G).smul_left t).smul_right (-t)
  have hunit : NormedSpace.exp (t • G) * NormedSpace.exp ((-t) • G) = 1 := by
    have heq := (NormedSpace.exp_add_of_commute hc).symm
    have hz : t • G + (-t) • G = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
    rw [hz, NormedSpace.exp_zero] at heq
    exact heq
  rw [he, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]

/-- Slow perturbation bound in terms of the integrated forcing. It needs
neither normality nor diagonalizability. The deliberately conservative
constant exp(2T‖G‖) is uniform for bounded G. -/
theorem slow_variation_norm_bound (G : Mat) (s f : ℝ → Vec) (t T : ℝ)
    (ht : 0 ≤ t) (hT : t ≤ T)
    (hs : ∀ u, HasDerivAt s (G *ᵥ s u + f u) u) (hf : Continuous f) :
    ‖s t - NormedSpace.exp (t • G) *ᵥ s 0‖ ≤
      (Real.exp (T*‖G‖))^2 * (∫ u in 0..t, ‖f u‖) := by
  let A : ℝ → Mat := fun u => NormedSpace.exp ((-u) • G)
  let E := Real.exp (T*‖G‖)
  have epos : 0 ≤ E := (Real.exp_pos _).le
  have he : ‖NormedSpace.exp (t • G)‖ ≤ E := by
    apply (norm_matrix_exp_le _).trans
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hM : Continuous A := NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
  have hcont := hM.matrix_mulVec hf
  have hi : ‖∫ u in 0..t, A u *ᵥ f u‖ ≤ E * (∫u in 0..t, ‖f u‖) := by
    apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht (hcont.norm.intervalIntegrable _ _)
      ((continuous_const.mul hf.norm).intervalIntegrable _ _)
    intro u hu
    have huE : ‖A u‖ ≤ E := by
      apply (norm_matrix_exp_le _).trans
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hu.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hu.2.trans hT) (norm_nonneg _))
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right huE (norm_nonneg _))
  rw [slow_variation_difference G s f t hs hf]
  change ‖NormedSpace.exp (t • G) *ᵥ (∫ u in 0..t, A u *ᵥ f u)‖ ≤
    E^2 * (∫ u in 0..t, ‖f u‖)
  calc
    _ ≤ ‖NormedSpace.exp (t • G)‖ * ‖∫ u in 0..t, A u *ᵥ f u‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ E * (E * (∫ u in 0..t, ‖f u‖)) := mul_le_mul he hi (norm_nonneg _) epos
    _ = _ := by ring

end C153.RegularFastSlow
