/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Saddles.BarredCurve
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The length of the barred contour in strips of its real coordinate. -/

public section

open Filter MeasureTheory Set

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem saddle_bar_argument_norm_sq (l θ : ℝ) :
    ‖saddlesBarArgument l θ‖ ^ 2 =
      (l ^ 2) ^ 2 + 2 * (1 - l ^ 2) * (1 - Real.cos θ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [saddlesBarArgument, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero, Complex.exp_re, Complex.exp_im,
    Complex.I_re, Complex.I_im, mul_one, Real.exp_zero, one_mul]
  nlinarith only [congrArg (fun x : ℝ => (1 - l ^ 2) ^ 2 * x) (Real.sin_sq_add_cos_sq θ)]

private theorem saddle_bar_angle_norm (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2)
    (hθ : |θ| ≤ Real.pi) :
    |θ| ≤ 2 * ‖saddlesBarCurve l θ‖ ^ 2 := by
  let ρ := 1 - l ^ 2
  have hρ : 3 / 4 ≤ ρ := by
    have hh := pow_le_pow_left₀ hl.le hsmall 2
    norm_num at hh
    dsimp [ρ]
    linarith only [hh]
  have hπ : Real.pi ^ 2 ≤ 16 * ρ := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    norm_num at h
    linarith only [h, hρ]
  have hh : θ ^ 2 / 4 ≤ 2 * ρ * (1 - Real.cos θ) := by
    calc
      _ ≤ (16 * ρ / Real.pi ^ 2) * (θ ^ 2 / 4) := by
        have h : 1 ≤ 16 * ρ / Real.pi ^ 2 := (le_div_iff₀ (by positivity)).mpr (by
          rw [one_mul]; exact hπ)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ θ ^ 2 / 4)
      _ = 2 * ρ * (2 / Real.pi ^ 2 * θ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.cos_le_one_sub_mul_cos_sq hθ])
        (by linarith only [hρ])
  have hb : (|θ| / 2) ^ 2 ≤ ‖saddlesBarArgument l θ‖ ^ 2 := by
    rw [saddle_bar_argument_norm_sq, div_pow, sq_abs]
    nlinarith only [hh, sq_nonneg (l ^ 2)]
  have he := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hb
  rw [← saddles_barCurve_sq l θ hl hsmall, norm_pow] at he
  linarith only [he]

private theorem saddle_bar_angle_re (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2)
    (hθ : |θ| ≤ Real.pi) :
    |θ| ≤ 4 * (saddlesBarCurve l θ).re ^ 2 := by
  let z := saddlesBarCurve l θ
  have hs := congrArg Complex.re (saddles_barCurve_sq l θ hl hsmall)
  rw [pow_two, Complex.mul_re, saddles_barArgument_re] at hs
  have hρ : 0 ≤ 1 - l ^ 2 := by
    nlinarith only [hl, hsmall, mul_nonneg hl.le (sub_nonneg.mpr hsmall)]
  have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hρ
  have ha := saddle_bar_angle_norm l θ hl hsmall hθ
  rw [Complex.sq_norm, Complex.normSq_apply] at ha
  change _ ≤ 4 * z.re ^ 2
  nlinarith only [ha, hs, hc, sq_nonneg l]

private theorem saddle_bar_velocity_bound (l θ : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2)
    (hθ : |θ| ≤ Real.pi) (hne : θ ≠ 0) :
    ‖saddlesBarVelocity l θ‖ ≤ (3 / 4 : ℝ) * (Real.sqrt |θ|)⁻¹ := by
  let z := saddlesBarCurve l θ
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have ht : 0 < Real.sqrt |θ| := Real.sqrt_pos_of_pos (abs_pos.mpr hne)
  have hs : Real.sqrt |θ| ≤ (3 / 2) * ‖z‖ := by
    apply (sq_le_sq₀ ht.le (by positivity)).mp
    rw [Real.sq_sqrt (abs_nonneg _)]
    nlinarith only [saddle_bar_angle_norm l θ hl hsmall hθ, sq_nonneg ‖z‖]
  rw [saddlesBarVelocity, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, ← norm_neg (saddlesBarCurve l θ ^ 2 - 1), neg_sub,
    saddles_barCurve_quad_norm l θ hl hsmall]
  change (1 - l ^ 2) / (2 * ‖z‖) ≤ 3 / 4 * (Real.sqrt |θ|)⁻¹
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) ht]
  calc
    _ ≤ 1 * Real.sqrt |θ| := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg l]) ht.le
    _ ≤ _ := by linarith only [hs]

private theorem saddle_bar_length_envelope {M : ℝ} (hM : 0 ≤ M) :
    let L := 4 * M ^ 2
    let G := fun t : ℝ => (3 / 4 : ℝ) * (Real.sqrt |t|)⁻¹
    IntegrableOn G (Icc (-L) L) ∧ (∫ t in Icc (-L) L, G t) = 6 * M := by
  let L := 4 * M ^ 2
  let G := fun t : ℝ => (3 / 4 : ℝ) * (Real.sqrt |t|)⁻¹
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hG (t : ℝ) (ht : 0 ≤ t) : G t = (3 / 4 : ℝ) * t ^ (-1 / 2 : ℝ) := by
    dsimp only [G]
    rw [abs_of_nonneg ht, Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht]
  have hi₀ : IntervalIntegrable G volume 0 L := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L)
      (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul (3 / 4)
    apply h.congr
    intro t ht
    rw [uIoc_of_le hL] at ht
    exact (hG t ht.1.le).symm
  have heven (t : ℝ) : G (-t) = G t := by simp [G]
  have hi₁ : IntervalIntegrable G volume (-L) 0 := by
    apply (IntervalIntegrable.iff_comp_neg (a := -L) (b := 0)).mpr
    simpa only [heven, neg_zero, neg_neg] using hi₀.symm
  have he₀ : (∫ t in (0 : ℝ)..L, G t) = 3 * M := by
    calc
      _ = ∫ t in (0 : ℝ)..L, (3 / 4 : ℝ) * t ^ (-1 / 2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hL] at ht
        exact hG t ht.1
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
        norm_num only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
          Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow]
        rw [show L = (2 * M) ^ 2 by dsimp [L]; ring, Real.sqrt_sq (by positivity)]
        ring
  have he₁ : (∫ t in -L..(0 : ℝ), G t) = 3 * M := by
    rw [← show (∫ t in (0 : ℝ)..L, G (-t)) = ∫ t in -L..(0 : ℝ), G t by
      rw [intervalIntegral.integral_comp_neg, neg_zero]]
    simpa only [heven] using he₀
  change IntegrableOn G (Icc (-L) L) ∧ _
  have hab : -L ≤ L := neg_le_self hL
  constructor
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (hi₁.trans hi₀).1
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₀, he₁, he₀]
    ring

/-- A set of angles in the real-part cutoff `Re z ≤ M` has length at most `6M`.
The two angular halves each contribute at most `3M`. -/
theorem saddles_barCurve_strip_length (l M : ℝ) (hl : 0 < l) (hsmall : l ≤ 1 / 2)
    (hM : 0 ≤ M) {S : Set ℝ} (hS : MeasurableSet S) (hθ : S ⊆ Icc (-Real.pi) Real.pi)
    (hu : ∀ t ∈ S, (saddlesBarCurve l t).re ≤ M) :
    (∫ t in S, ‖saddlesBarVelocity l t‖) ≤ 6 * M := by
  let L := 4 * M ^ 2
  let G := fun t : ℝ => (3 / 4 : ℝ) * (Real.sqrt |t|)⁻¹
  obtain ⟨hi, he⟩ := saddle_bar_length_envelope hM
  have hsub : S ⊆ Icc (-L) L := by
    intro t ht
    apply abs_le.mp
    calc
      |t| ≤ 4 * (saddlesBarCurve l t).re ^ 2 :=
        saddle_bar_angle_re l t hl hsmall (abs_le.mpr (hθ ht))
      _ ≤ L := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (saddles_barCurve_re_pos l t hl hsmall).le (hu t ht) 2) (by norm_num)
  have hv := ((saddles_barVelocity_continuous l hl hsmall).norm.continuousOn.integrableOn_compact
    (μ := volume) isCompact_Icc).mono_set hθ
  change IntegrableOn G (Icc (-L) L) at hi
  change (∫ t in Icc (-L) L, G t) = 6 * M at he
  calc
    _ ≤ ∫ t in S, G t := by
      apply setIntegral_mono_on_ae hv (hi.mono_set hsub) hS
      filter_upwards [volume.ae_ne (0 : ℝ)] with t ht htS
      exact saddle_bar_velocity_bound l t hl hsmall (abs_le.mpr (hθ htS)) ht
    _ ≤ ∫ t in Icc (-L) L, G t :=
      setIntegral_mono_set hi (Eventually.of_forall fun _ => by dsimp [G]; positivity)
        (Eventually.of_forall hsub)
    _ = _ := he

end KPZDirectedLandscape.KPZFixedPoint
