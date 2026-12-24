/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.FreeCircle
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.LocalRay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compact reference tips and a Gaussian bound for the free circle's absolute integral. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem saddles_reference_tip (r : TASEP.Positive) (R a : ℝ) (hR : 0 ≤ R) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ε in positiveAtZero, ∀ (bar : Bool) (n : ℕ+) (y p : ℤ),
      |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
      ‖deformWeight bar ε r n y p ((a * Real.sqrt ε.val : ℝ) : ℂ)‖ ≤ B := by
  let M := r.val * a ^ 3 / 3 + R * a ^ 2 + R * a
  refine ⟨1 + Real.exp M, by positivity, ?_⟩
  filter_upwards [deformWeight_compact_error r R a 1 hR zero_lt_one] with ε hε
  intro bar n y p hX hH
  let x : ℝ := (if bar then -1 else 1) * airySpatialCoord ε y p
  let H := airyHeightCoord ε r n y p
  have hx : x ≤ R := by
    have hh : |x| ≤ R := by cases bar <;> simpa [x] using hX
    exact (le_abs_self _).trans hh
  have hh : H ≤ R := (le_abs_self _).trans hH
  have he := hε bar n y p (a : ℂ) hX hH (by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha])
  have hA : ‖deformAiryExp r x H (a : ℂ)‖ ≤ Real.exp M := by
    rw [deformAiryExp, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re]
    dsimp [M]
    gcongr
  rw [Complex.ofReal_mul, mul_comm, deformWeight_scaled]
  calc
    _ ≤ ‖discreteAiryWeight bar ε r n y p (a : ℂ) - deformAiryExp r x H (a : ℂ)‖ +
        ‖deformAiryExp r x H (a : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add he hA

theorem saddles_deformWeight_norm_pos (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+)
    (y p : ℤ) {z : ℂ} (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    0 < ‖deformWeight bar ε r n y p z‖ := by
  apply norm_pos_iff.mpr
  rw [deformWeight]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ hp))
    (zpow_ne_zero _ hm)

private theorem saddle_free_height_algebra (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    (R a : ℝ) (hR : 0 ≤ R) (hδ : Real.sqrt ε.val ≤ 1) (hlarge : 6 * (R + 1) ≤ r.val * a)
    (hX : |airySpatialCoord ε y p| ≤ R) (hH : |airyHeightCoord ε r n y p| ≤ R) :
    (n.val : ℝ) - r.val / (Real.sqrt ε.val) ^ 3 / 2 ≤
      r.val * a / (4 * (Real.sqrt ε.val) ^ 2) := by
  let δ := Real.sqrt ε.val
  let T := r.val / δ ^ 3
  let D := ((p - y : ℤ) : ℝ)
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hs : δ ^ 2 = ε.val := Real.sq_sqrt ε.property.le
  have hT : r.val / (ε.val * δ) = T := by rw [← hs]; congr 1
  have hx : -R ≤ δ ^ 2 * D / 2 := by
    rw [hs]
    exact (abs_le.mp hX).1
  have hh : δ * (2 * (n.val : ℝ) + D - T) ≤ R := by
    have h := (abs_le.mp hH).2
    rwa [airyHeightCoord, show Real.sqrt ε.val = δ by rfl, hT] at h
  have hh' := mul_le_mul_of_nonneg_left hh hd.le
  have hRd := mul_le_mul_of_nonneg_left hδ hR
  change (n.val : ℝ) - T / 2 ≤ r.val * a / (4 * δ ^ 2)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hx, hh', hRd, hlarge]

theorem saddles_freeCircle_log_reference (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    (R a θ : ℝ) (hR : 0 ≤ R) (ha : 0 < a) (hδ : Real.sqrt ε.val ≤ 1)
    (hl' : a * Real.sqrt ε.val ≤ 1 / 2) (hlarge : 6 * (R + 1) ≤ r.val * a)
    (hX : |airySpatialCoord ε y p| ≤ R) (hH : |airyHeightCoord ε r n y p| ≤ R) :
    let l := a * Real.sqrt ε.val
    let z := saddlesFreeCircle l θ
    Real.log ‖deformWeight false ε r n y p z‖ -
      Real.log ‖deformWeight false ε r n y p (l : ℂ)‖ ≤
        -(r.val * a / (2 * (Real.sqrt ε.val) ^ 2)) * (z.re - l) := by
  let δ := Real.sqrt ε.val
  let T := r.val / δ ^ 3
  let l := a * δ
  let z := saddlesFreeCircle l θ
  let q := z.re - l
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hl : 0 < l := mul_pos ha hd
  have hp : (1 + (l : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + l ≠ 0 by positivity)
  have hm : (1 - (l : ℂ)) ≠ 0 := by exact_mod_cast (show 1 - l ≠ 0 by linarith)
  obtain ⟨hzp, hzm⟩ := saddles_freeCircle_avoids l θ hl hl'
  have htip : ‖1 + (l : ℂ)‖ = 1 + l := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by positivity)]
  have htip' : ‖1 - (l : ℂ)‖ = 1 - l := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  have hn := saddle_free_height_algebra ε r n y p R a hR hδ hlarge hX hH
  have hq : 0 ≤ q := by
    dsimp only [q, z]
    rw [saddles_freeCircle_re, add_sub_cancel_left]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one θ))
  have hlT : T * l = r.val * a / δ ^ 2 := by dsimp [T, l]; field_simp
  have hr : 0 < r.val := r.property
  change Real.log ‖deformWeight false ε r n y p z‖ -
      Real.log ‖deformWeight false ε r n y p (l : ℂ)‖ ≤
      -(r.val * a / (2 * δ ^ 2)) * q
  rw [deformWeight_log_norm _ _ _ _ _ _ hzp hzm, deformWeight_log_norm _ _ _ _ _ _ hp hm,
    saddles_freeCircle_minus_norm l θ (by linarith), htip, htip']
  simp only [airyPlusExponent, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, Complex.ofReal_re]
  have hlog := saddles_freeCircle_log l θ hl hl'
  have hN : 0 ≤ (n.val : ℝ) := by positivity
  have hterm := mul_le_mul_of_nonneg_left hlog hN
  have hc : -T + (n.val : ℝ) * (2 * (1 - l)) ≤ -(r.val * a / (2 * δ ^ 2)) := by
    have hcoef := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2 * (1 - l) by linarith)
    have hsub : 0 ≤ r.val * a / (4 * δ ^ 2) * l := by positivity
    change (n.val : ℝ) - T / 2 ≤ r.val * a / (4 * δ ^ 2) at hn
    rw [show -(r.val * a / (2 * δ ^ 2)) = - (T * l) / 2 by rw [hlT]; ring]
    have hrat : r.val * a / (4 * δ ^ 2) = T * l / 4 := by rw [hlT]; ring
    rw [hrat] at hcoef hsub
    nlinarith only [hcoef, hsub]
  have hcq := mul_le_mul_of_nonneg_right hc hq
  change -T * z.re + _ + _ - (-T * l + _ + _) ≤ _
  dsimp only [q] at hcq
  nlinarith only [hterm, hcq]

theorem saddles_free_reference_integral (r : TASEP.Positive) (R a : ℝ)
    (hR : 0 ≤ R) (ha : 0 < a) (hlarge : 6 * (R + 1) ≤ r.val * a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in positiveAtZero, ∀ (n : ℕ+) (y p : ℤ),
      |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
      let l := a * Real.sqrt ε.val
      (∫ t in -Real.pi..Real.pi,
        ‖deformWeight false ε r n y p (saddlesFreeCircle l t) *
          saddlesFreeVelocity l t‖) ≤ C * Real.sqrt ε.val := by
  obtain ⟨B, hB, htip⟩ := saddles_reference_tip r R a hR ha
  let c := r.val * a / (2 * Real.pi ^ 2)
  have hr : 0 < r.val := r.property
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨B * Real.sqrt (Real.pi / c), by positivity, ?_⟩
  filter_upwards [htip, (deform_mesh_tendsto.const_mul a).eventually_le_const
      (by norm_num : a * 0 < (1 : ℝ) / 2),
    deform_mesh_tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with ε hε hl' hδ
  intro n y p hX hH
  let δ := Real.sqrt ε.val
  let l := a * δ
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hl : 0 < l := mul_pos ha hd
  have hG := integrable_exp_neg_mul_sq (show 0 < c / δ ^ 2 by positivity)
  have hG' := hG.const_mul B
  have hπ : -Real.pi ≤ Real.pi := neg_le_self Real.pi_pos.le
  let F (t : ℝ) := ‖deformWeight false ε r n y p (saddlesFreeCircle l t) *
    saddlesFreeVelocity l t‖
  have hF : Continuous F := by
    have hz : Continuous (saddlesFreeCircle l) := by unfold saddlesFreeCircle; fun_prop
    have hv : Continuous (saddlesFreeVelocity l) := by unfold saddlesFreeVelocity; fun_prop
    have hw : Continuous (fun t => deformWeight false ε r n y p (saddlesFreeCircle l t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      obtain ⟨hp, hm⟩ := saddles_freeCircle_avoids l t hl hl'
      have h := deformWeight_differentiableAt false ε r n y p (z := saddlesFreeCircle l t)
        (fun h => hp (by rw [h]; ring)) (fun h => hm (by rw [h]; ring))
      exact h.continuousAt.comp hz.continuousAt
    exact (hw.mul hv).norm
  change (∫ t in -Real.pi..Real.pi, F t) ≤ _
  calc
    _ ≤ ∫ t in -Real.pi..Real.pi, B * Real.exp (-(c / δ ^ 2) * t ^ 2) := by
      apply intervalIntegral.integral_mono_on hπ (hF.intervalIntegrable _ _)
        hG'.intervalIntegrable
      intro t ht
      have hlog := saddles_freeCircle_log_reference ε r n y p R a t hR ha hδ hl' hlarge hX hH
      let z := saddlesFreeCircle l t
      change Real.log ‖deformWeight false ε r n y p z‖ -
        Real.log ‖deformWeight false ε r n y p (l : ℂ)‖ ≤
        -(r.val * a / (2 * δ ^ 2)) * (z.re - l) at hlog
      have hpos := saddles_freeCircle_avoids l t hl hl'
      have hW := saddles_deformWeight_norm_pos false ε r n y p (z := z) hpos.1 hpos.2
      have hs := saddles_freeCircle_gaussian l t hl' (abs_le.mpr ht)
      have hk : -(r.val * a / (2 * δ ^ 2)) * (z.re - l) ≤ -(c / δ ^ 2) * t ^ 2 := by
        calc
          _ ≤ -(r.val * a / (2 * δ ^ 2)) * (t ^ 2 / Real.pi ^ 2) :=
            mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr (by positivity))
          _ = _ := by dsimp [c]; ring
      have hex : ‖deformWeight false ε r n y p z‖ ≤
          ‖deformWeight false ε r n y p (l : ℂ)‖ * Real.exp (-(c / δ ^ 2) * t ^ 2) := by
        have htp : 0 < ‖deformWeight false ε r n y p (l : ℂ)‖ :=
          saddles_deformWeight_norm_pos false ε r n y p
            (by exact_mod_cast (show 1 + l ≠ 0 by positivity))
            (by exact_mod_cast (show 1 - l ≠ 0 by linarith))
        have hh := Real.exp_le_exp.mpr ((sub_le_iff_le_add.mp (hlog.trans hk)))
        simpa only [Real.exp_log hW, Real.exp_add, Real.exp_log htp, mul_comm] using hh
      dsimp only [F]
      rw [norm_mul, saddles_freeCircle_velocity_norm l t (by linarith)]
      calc
        _ ≤ ‖deformWeight false ε r n y p z‖ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_one]
          exact hex.trans (mul_le_mul_of_nonneg_right (hε false n y p hX hH) (Real.exp_pos _).le)
    _ ≤ ∫ t : ℝ, B * Real.exp (-(c / δ ^ 2) * t ^ 2) := by
      rw [intervalIntegral.integral_of_le hπ]
      exact setIntegral_le_integral hG' (Eventually.of_forall fun _ => by positivity)
    _ = _ := by
      rw [integral_const_mul, integral_gaussian,
        show Real.pi / (c / δ ^ 2) = δ ^ 2 * (Real.pi / c) by field_simp,
        Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hd.le]
      ring

end KPZDirectedLandscape.KPZFixedPoint
