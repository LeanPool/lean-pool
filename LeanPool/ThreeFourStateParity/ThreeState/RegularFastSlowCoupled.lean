/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.RegularFastSlowSlowKernel

public import Mathlib.Topology.Order.Compact

/-! # Coupled fast–slow absorption estimate for the genuine C.5 ODE -/

@[expose] public section

noncomputable section
open Matrix Set MeasureTheory
open scoped Matrix.Norms.Operator

namespace C153.RegularFastSlow
open C153.RegularTwoState

/-- The uniform bound for the transformed slow solution on the fixed time interval. -/
def slowBound (G : Mat) (T H d : ℝ) (r₀ : ℂ) (s₀ : Vec) : ℝ :=
  2 * (Real.exp (T*‖G‖) * ‖s₀‖ +
    (Real.exp (T*‖G‖))^2 * H * ‖r₀‖ / d)

/-- Fast damping and slow errors are obtained together, without assuming a
uniform bound for s or any decay for r. The inequality on d is the explicit
absorption threshold; coefficients B,H bound the two fixed couplings. -/
theorem coupled_variation_absorption (G : Mat) (γ : ℂ) (r f : ℝ → ℂ)
    (s g : ℝ → Vec) (T B H : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hγ : 0 < γ.re)
    (hLarge : 2 * ((Real.exp (T * ‖G‖)) ^ 2 * H * T * B) ≤ γ.re)
    (hr : ∀ t, HasDerivAt r (-γ * r t + f t) t) (hf : Continuous f)
    (hs : ∀ t, HasDerivAt s (G *ᵥ s t + g t) t) (hg : Continuous g)
    (hF : ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ B * ‖s t‖)
    (hG : ∀ t ∈ Icc (0 : ℝ) T, ‖g t‖ ≤ H * ‖r t‖) :
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖s t‖ ≤ slowBound G T H γ.re (r 0) (s 0) ∧
      ‖r t‖ ≤ Real.exp (-γ.re*t)*‖r 0‖ +
        B*slowBound G T H γ.re (r 0) (s 0)/γ.re ∧
      ‖s t - NormedSpace.exp (t • G) *ᵥ s 0‖ ≤
        (Real.exp (T*‖G‖))^2 * H *
          ((‖r 0‖ + t* (B*slowBound G T H γ.re (r 0) (s 0)))/γ.re) := by
  let E := Real.exp (T*‖G‖)
  let Q := E^2*H
  let K := slowBound G T H γ.re (r 0) (s 0)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _) hH
  have h_s : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  have h_r : Continuous r := continuous_iff_continuousAt.mpr fun t => (hr t).continuousAt
  obtain ⟨tₘ, htₘ, hM⟩ := isCompact_Icc.exists_isMaxOn
    (f := fun t : ℝ => ‖s t‖) ⟨0, le_rfl,hT⟩ h_s.norm.continuousOn
  let M := ‖s tₘ‖
  have hMn : 0 ≤ M := norm_nonneg _
  have hmax (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖s t‖ ≤ M := hM ht
  have hforceM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖f t‖ ≤ B*M :=
    (hF t ht).trans (mul_le_mul_of_nonneg_left (hmax t ht) hB)
  have hpert (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖s t - NormedSpace.exp (t • G) *ᵥ s 0‖ ≤ Q * ((‖r 0‖+t*(B*M))/γ.re) := by
    have hi : (∫ u in 0..t, ‖g u‖) ≤ H * (∫ u in 0..t, ‖r u‖) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1 (hg.norm.intervalIntegrable _ _)
        ((continuous_const.mul h_r.norm).intervalIntegrable _ _)
        (fun u hu => hG u ⟨hu.1,hu.2.trans ht.2⟩)
    have hfL := fast_L1_bound r f γ t (B*M) ht.1 hγ (mul_nonneg hB hMn) hr hf
      (fun u hu => hforceM u ⟨hu.1, hu.2.trans ht.2⟩)
    calc
      _ ≤ E^2 * (∫ u in 0..t, ‖g u‖) := slow_variation_norm_bound G s g t T ht.1 ht.2 hs hg
      _ ≤ E^2 * (H * (∫ u in 0..t, ‖r u‖)) := mul_le_mul_of_nonneg_left hi (sq_nonneg _)
      _ = Q * (∫ u in 0..t, ‖r u‖) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hfL hQ
  have hbase (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖NormedSpace.exp (t • G) *ᵥ s 0‖ ≤ E*‖s 0‖ := by
    apply (Matrix.linfty_opNorm_mulVec _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_matrix_exp_le _).trans
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
  have hMfirst : M ≤ E*‖s 0‖ + Q*((‖r 0‖ + T*(B*M))/γ.re) := by
    calc
      M ≤ ‖NormedSpace.exp (tₘ • G) *ᵥ s 0‖ +
          ‖s tₘ - NormedSpace.exp (tₘ • G) *ᵥ s 0‖ := norm_le_insert' _ _
      _ ≤ E*‖s 0‖ + Q*((‖r 0‖ + tₘ*(B*M))/γ.re) :=
        add_le_add (hbase _ htₘ) (hpert _ htₘ)
      _ ≤ _ := by
        gcongr
        exact htₘ.2
  have hcoef : Q*T*B/γ.re ≤ 1/2 := by
    apply (div_le_iff₀ hγ).2
    have hh : 2*(Q*T*B) ≤ γ.re := hLarge
    linarith
  have hMsecond : M ≤ E*‖s 0‖ + Q*‖r 0‖/γ.re + M/2 := by
    calc
      _ ≤ _ := hMfirst
      _ = E*‖s 0‖ + Q*‖r 0‖/γ.re + (Q*T*B/γ.re)*M := by ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hcoef hMn
        linarith
  have hMK : M ≤ K := by
    change M ≤ 2*(E*‖s 0‖ + Q*‖r 0‖/γ.re)
    linarith
  have hFK : B*M ≤ B*K := mul_le_mul_of_nonneg_left hMK hB
  intro t ht
  refine ⟨(hmax t ht).trans hMK, ?_, ?_⟩
  · exact (fast_norm_bound r f γ t (B*M) ht.1 hγ (mul_nonneg hB hMn) hr hf
      (fun u hu => hforceM u ⟨hu.1,hu.2.trans ht.2⟩)).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right hFK hγ.le))
  · apply (hpert t ht).trans
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hFK ht.1)) hγ.le) hQ

/-- The literal row coupling's norm bound, with the finite l¹ observation
row and the actual slow operator. -/
theorem norm_dotProduct_bound (v y : Vec) :
    ‖v ⬝ᵥ y‖ ≤ (∑ j : Fin 2, ‖v j‖) * ‖y‖ := by
  unfold dotProduct
  calc
    _ ≤ ∑ j : Fin 2, ‖v j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 2, ‖v j‖ * ‖y‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

end C153.RegularFastSlow
