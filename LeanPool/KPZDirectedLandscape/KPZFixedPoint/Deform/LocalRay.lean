/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.DeformFree
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Phase.CompactPhase
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.AiryMajorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The normalized ray integrals rescale to the frozen Airy ray directions.
On each fixed compact interval, the landed logarithmic phase bound gives
uniform convergence of the exponentiated weights.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Entire limiting weight without its contour differential or normalization. -/
noncomputable def deformAiryExp (r : TASEP.Positive) (x H : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp ((r.val : ℂ) * ζ ^ 3 / 3 + x * ζ ^ 2 + H * ζ)

/-- Cutoff in the Airy coordinate of the intersection with the circle. -/
noncomputable def deformRayCutoff (ε : TASEP.Positive) : ℝ := (1 / 2) / Real.sqrt ε.val

theorem deform_mesh_tendsto :
    Tendsto (fun ε : TASEP.Positive => Real.sqrt ε.val) positiveAtZero (𝓝 0) := by
  have h : Tendsto (Subtype.val : TASEP.Positive → ℝ) positiveAtZero (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  simpa only [Real.sqrt_zero] using h.sqrt

theorem deformRayCutoff_eventually_ge (K : ℝ) :
    ∀ᶠ ε in positiveAtZero, K ≤ deformRayCutoff ε := by
  filter_upwards [(deform_mesh_tendsto.const_mul K).eventually_le_const
      (by norm_num : K * 0 < (1 : ℝ) / 2)] with ε hε
  exact (le_div_iff₀ (Real.sqrt_pos_of_pos ε.property)).mpr hε

theorem deformRayIntegral_rescale (bar upper : Bool) (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) :
    (Real.sqrt ε.val : ℂ)⁻¹ *
      deformRayIntegral (deformWeight bar ε r n y p) upper (1 / 2) =
    deformRayIntegral (discreteAiryWeight bar ε r n y p) upper (deformRayCutoff ε) := by
  let δ := Real.sqrt ε.val
  let f : ℝ → ℂ := fun u => deformWeight bar ε r n y p ((u : ℂ) * deformRayDir upper) *
    deformRayDir upper
  have hδ : δ ≠ 0 := (Real.sqrt_pos_of_pos ε.property).ne'
  change (δ : ℂ)⁻¹ * (∫ u in (0 : ℝ)..1 / 2, f u) = _
  have hsubst := intervalIntegral.integral_comp_mul_left (f := f) (a := 0)
    (b := deformRayCutoff ε) hδ
  rw [mul_zero, show δ * deformRayCutoff ε = 1 / 2 by
    unfold deformRayCutoff
    change δ * ((1 / 2) / δ) = _
    field_simp] at hsubst
  rw [Complex.real_smul, Complex.ofReal_inv] at hsubst
  rw [← hsubst]
  unfold deformRayIntegral
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [f]
  rw [Complex.ofReal_mul, mul_assoc, deformWeight_scaled]

private theorem deform_exp_error (z w : ℂ) (h : ‖z - w‖ ≤ 1) :
    ‖Complex.exp z - Complex.exp w‖ ≤ 2 * ‖z - w‖ * Real.exp ‖w‖ := by
  rw [show z = w + (z - w) by ring, Complex.exp_add]
  -- Use the difference in the original order in the bound.
  have he : Complex.exp w * Complex.exp (z - w) - Complex.exp w =
      Complex.exp w * (Complex.exp (z - w) - 1) := by ring
  simp only [add_sub_cancel_left] at *
  rw [he, norm_mul, Complex.norm_exp]
  calc
    _ ≤ Real.exp w.re * (2 * ‖z - w‖) :=
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le h) (Real.exp_pos _).le
    _ ≤ Real.exp ‖w‖ * (2 * ‖z - w‖) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Complex.re_le_norm _)) (by positivity)
    _ = _ := by ring

theorem deformWeight_compact_error (r : TASEP.Positive) (R K τ : ℝ)
    (hR : 0 ≤ R) (hτ : 0 < τ) :
    ∀ᶠ ε in positiveAtZero, ∀ (bar : Bool) (n : ℕ+) (y p : ℤ) (ζ : ℂ),
      |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R → ‖ζ‖ ≤ K →
      ‖discreteAiryWeight bar ε r n y p ζ -
        deformAiryExp r ((if bar then -1 else 1) * airySpatialCoord ε y p)
          (airyHeightCoord ε r n y p) ζ‖ ≤ τ := by
  let L := max R K
  let M := r.val * K ^ 3 / 3 + R * K ^ 2 + R * K
  obtain ⟨C, hC, hphase⟩ := discreteAiryPhase_compact_error r L (hR.trans (le_max_left _ _))
  filter_upwards [hphase, (deform_mesh_tendsto.const_mul C).eventually_le_const
      (by norm_num : C * 0 < 1),
    (deform_mesh_tendsto.const_mul (2 * C * Real.exp M)).eventually_le_const
      (by simpa only [mul_zero] using hτ),
    (deform_mesh_tendsto.mul_const K).eventually_lt_const (by norm_num : 0 * K < 1)] with
    ε hε hsmall htol hdisk
  intro bar n y p ζ hX hH hζ
  let x : ℝ := (if bar then -1 else 1) * airySpatialCoord ε y p
  let H := airyHeightCoord ε r n y p
  let P : ℂ := (r.val : ℂ) * ζ ^ 3 / 3 + x * ζ ^ 2 + H * ζ
  have hx : |x| ≤ R := by cases bar <;> simpa [x] using hX
  have hP : ‖P‖ ≤ M := by
    have hc : ‖(r.val : ℂ) * ζ ^ 3 / 3‖ ≤ r.val * K ^ 3 / 3 := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg r.property.le, Complex.norm_ofNat]
      gcongr
      exact r.property.le
    have hq : ‖(x : ℂ) * ζ ^ 2‖ ≤ R * K ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hx (pow_le_pow_left₀ (norm_nonneg _) hζ _) (by positivity) hR
    have hl : ‖(H : ℂ) * ζ‖ ≤ R * K := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hH hζ (norm_nonneg _) hR
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hc hq)) hl)
  have he : ‖discreteAiryPhase bar ε r n y p ζ - P‖ ≤ C * Real.sqrt ε.val :=
    hε bar n y p ζ (hX.trans (le_max_left _ _)) (hH.trans (le_max_left _ _))
      (hζ.trans (le_max_right _ _))
  have hd : ‖(Real.sqrt ε.val : ℂ) * ζ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hζ (Real.sqrt_nonneg _)).trans_lt hdisk
  rw [← exp_discreteAiryPhase bar ε r n y p ζ hd, deformAiryExp]
  change ‖Complex.exp (discreteAiryPhase bar ε r n y p ζ) - Complex.exp P‖ ≤ τ
  calc
    _ ≤ 2 * ‖discreteAiryPhase bar ε r n y p ζ - P‖ * Real.exp ‖P‖ :=
      deform_exp_error _ _ (he.trans hsmall)
    _ ≤ (2 * C * Real.exp M) * Real.sqrt ε.val := by
      rw [show 2 * C * Real.exp M * Real.sqrt ε.val =
        (2 * (C * Real.sqrt ε.val)) * Real.exp M by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) (Real.exp_le_exp.mpr hP)
        (Real.exp_pos _).le (by positivity)
    _ ≤ τ := htol

end KPZDirectedLandscape.KPZFixedPoint
