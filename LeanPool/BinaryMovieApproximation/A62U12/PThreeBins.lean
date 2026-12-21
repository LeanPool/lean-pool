/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.OPeak
public import LeanPool.BinaryMovieApproximation.A62U12.KFisherEnergy

/-! Actual integral form of geometric three-bin bound. Unlike the grid
certificate this concerns full-duration marks on continuous movies. -/

@[expose] public section
noncomputable section
namespace A62U12
open MeasureTheory Set
theorem interval_CS {a b : ℝ} (hab : a ≤ b) (F G H : ℝ → ℝ)
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hH : IntervalIntegrable H volume a b) (hf : ∀ t ∈ Icc a b, 0 ≤ F t)
    (hg : ∀ t ∈ Icc a b, 0 ≤ G t) (hp : ∀ t ∈ Icc a b, (H t) ^ 2 ≤ F t * G t) :
    (∫ t in a..b, H t)^2 ≤ (∫ t in a..b, F t)*(∫ t in a..b, G t) := by
  let X := ∫ t in a..b, F t
  let Y := ∫ t in a..b, H t
  let Z := ∫ t in a..b, G t
  have hX : 0 ≤ X := intervalIntegral.integral_nonneg hab hf
  have hZ : 0 ≤ Z := intervalIntegral.integral_nonneg hab hg
  have quad (c : ℝ) : 2*c*Y ≤ c^2*X+Z := by
    have hb := intervalIntegral.integral_mono_on hab (hH.const_mul (2*c))
      ((hF.const_mul (c^2)).add hG) (fun t ht => by
        have hsq := mul_le_mul_of_nonneg_left (hp t ht) (sq_nonneg c)
        have hs : (c*H t)^2 ≤ (c^2*F t)*G t := by linarith only [hsq]
        have := two_mul_le_add_of_sq_le_mul (mul_nonneg (sq_nonneg c) (hf t ht)) (hg t ht) hs
        linarith)
    change (∫ t in a..b, 2*c*H t) ≤ ∫ t in a..b, c^2*F t + G t at hb
    rwa [intervalIntegral.integral_add (hF.const_mul _) hG,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hb
  change Y^2 ≤ X*Z
  rcases hX.eq_or_lt with h|h
  · by_cases hy : Y=0
    · simp [hy,h.symm]
    · have hh := quad ((Z+1)/(2*Y))
      rw [← h,mul_zero,zero_add,show 2*((Z+1)/(2*Y))*Y = Z+1 by field_simp] at hh; linarith
  · have hh := quad (Y/X); field_simp [h.ne'] at hh; linarith

theorem geometric_three_bins (f : ℝ → ℝ) {b q rate : ℝ} (hb : 0 < b) (hq : 1 < q)
    (hr : 0 ≤ rate) (hf : Continuous f) (h0 : ∀ t, 0 < t → 0 ≤ f t)
    (hmid :
      ∀ t,
        0 < t → (f t) ^ 2 ≤ Real.exp (rate * t * (q + 1 / q - 2)) * f (t / q) * f (q * t)) :
    (∫ t in b..b * q, f t) ^ 2 ≤
      Real.exp (rate * b * (q - 1) ^ 2) * (∫ t in b / q..b, f t) *
        (∫ t in b * q..b * q ^ 2, f t) := by
  have hq' : 0 < q := by linarith
  have hbq : b ≤ b * q := by nlinarith [mul_pos hb (sub_pos.mpr hq)]
  let E := Real.exp (rate * b * (q - 1) ^ 2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hfrac : q + 1 / q - 2 = (q - 1) ^ 2 / q := by field_simp; ring
  have hcap (t : ℝ) (ht : t ≤ b * q) : Real.exp (rate * t * (q + 1 / q - 2)) ≤ E := by
    apply Real.exp_le_exp.mpr
    have h :=
      mul_le_mul_of_nonneg_right ht (mul_nonneg hr (div_nonneg (sq_nonneg (q - 1)) hq'.le))
    rw [hfrac]; field_simp [hq'.ne'] at h ⊢; linarith
  have hci : Continuous (fun t => E * f (t / q)) :=
    continuous_const.mul (hf.comp (continuous_id.div_const q))
  have hcj : Continuous (fun t => f (t * q)) := hf.comp (continuous_id.mul_const q)
  have hc :=
    interval_CS hbq _ _ _ (hci.intervalIntegrable _ _) (hcj.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
      (fun t ht => mul_nonneg hE (h0 _ (div_pos (hb.trans_le ht.1) hq')))
      (fun t ht => h0 _ (mul_pos (hb.trans_le ht.1) hq'))
      (fun t ht => by
        have hm := hmid t (hb.trans_le ht.1)
        have h :=
          mul_le_mul_of_nonneg_right (hcap t ht.2)
            (mul_nonneg (h0 _ (div_pos (hb.trans_le ht.1) hq'))
              (h0 _ (mul_pos hq' (hb.trans_le ht.1))))
        rw [mul_comm t q]; linarith)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div f hq'.ne',
    intervalIntegral.integral_comp_mul_right f hq'.ne', mul_div_cancel_right₀ b hq'.ne',
    show b * q * q = b * q ^ 2 by ring] at hc
  simp only [smul_eq_mul] at hc
  convert hc using 1; dsimp [E]; field_simp
end A62U12
