/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Airy.Profile

/-! # Quantitative contrast on the Airy profile -/

namespace C19Airy

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate Interval

private theorem kernel_continuous (y : ℝ) : Continuous (airyKernel y) := by
  unfold airyKernel phase
  fun_prop

private theorem kernel_abs (y q : ℝ) : ‖airyKernel y q‖ = 1 := norm_phase _

private theorem kernel_integral_abs {y a b : ℝ} (hab : a ≤ b) :
    ‖∫ q in a..b, airyKernel y q‖ ≤ b - a := by
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  simp_rw [kernel_abs]
  simp [intervalIntegral.integral_const]

private theorem symmetric_le_double {R y : ℝ} (hR : 0 ≤ R) :
    ‖truncatedAiry R y‖ ≤ 2 * ‖∫ q in 0..R, airyKernel y q‖ := by
  let f := airyKernel y
  have hneg (q : ℝ) : f (-q) = conj (f q) := by
    change airyKernel y (-q) = conj (airyKernel y q)
    unfold airyKernel
    rw [← phase_neg]
    congr 1
    ring
  have hflip := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := R)
  rw [show -(0 : ℝ) = 0 by norm_num] at hflip
  simp_rw [hneg] at hflip
  rw [intervalIntegral.integral_of_le hR, _root_.integral_conj,
    ← intervalIntegral.integral_of_le hR] at hflip
  change ‖∫ q in -R..R, f q‖ ≤ 2 * ‖∫ q in 0..R, f q‖
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((kernel_continuous y).intervalIntegrable (-R) 0)
    ((kernel_continuous y).intervalIntegrable 0 R), ← hflip]
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_conj]
  change ‖∫ q in 0..R, f q‖ + ‖∫ q in 0..R, f q‖ ≤ 2 * ‖∫ q in 0..R, f q‖
  linarith

/-- A stationary region of width 1/32 suffices for a uniform bound on the
negative side once the stationary momentum is at least 2048. -/
theorem airy_negative_dark {y : ℝ} (hy : y ≤ -(4194304 : ℝ)) :
    ‖airyProfile y‖ ≤ 1 / 4 := by
  let k := Real.sqrt (-y)
  let a := k - (1 / 64 : ℝ)
  let b := k + (1 / 64 : ℝ)
  have hk2 : k ^ 2 = -y := Real.sq_sqrt (by linarith)
  have hk : (2048 : ℝ) ≤ k := by
    by_contra! h
    nlinarith only [hk2, hy, mul_pos (sub_pos.mpr h)
      (show 0 < 2048 + k by dsimp [k]; positivity)]
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hlow : 63 ≤ -(a ^ 2 + y) := by
    dsimp [a]
    nlinarith only [hk, hk2]
  have hhigh : 64 ≤ b ^ 2 + y := by
    dsimp [b]
    nlinarith only [hk, hk2]
  apply le_of_tendsto (truncatedAiry_tendsto y).norm
  obtain ⟨N, hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  have hbn : b ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  let J := fun u v : ℝ => ∫ q in u..v, airyKernel y q
  have hparts (u v w : ℝ) : J u v + J v w = J u w :=
    intervalIntegral.integral_add_adjacent_intervals
      ((kernel_continuous y).intervalIntegrable u v) ((kernel_continuous y).intervalIntegrable v w)
  have heq : J 0 (n : ℝ) = (J 0 a + J a b) + J b (n : ℝ) := by
    rw [hparts, hparts]
  have h₁ : ‖J 0 a‖ ≤ 2 / 63 :=
    (before_stationary_tail_bound le_rfl ha (by linarith)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlow)
  have h₂ : ‖J a b‖ ≤ 1 / 32 :=
    (kernel_integral_abs hab).trans (by dsimp [a, b]; ring_nf; norm_num)
  have h₃ : ‖J b (n : ℝ)‖ ≤ 2 / 64 :=
    (positive_tail_bound (ha.trans hab) hbn (by linarith)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hhigh)
  have hsum : ‖J 0 (n : ℝ)‖ ≤ (2 / 63 + 1 / 32 + 2 / 64 : ℝ) := by
    rw [heq]
    exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h₁ h₂)) h₃)
  exact (symmetric_le_double hn0).trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans
    (by norm_num))

/-- An explicit, two-sided contrast marker for the bright Airy lobe. -/
theorem airy_dark_outside {y : ℝ} (hy : (4194304 : ℝ) ≤ |y|) :
    ‖airyProfile y‖ ≤ 1 / 4 := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h] at hy
    exact (airyProfile_positive_side_bound (by linarith)).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy).trans (by norm_num))
  · rw [abs_of_neg h] at hy
    exact airy_negative_dark (by linarith)

theorem airy_lobe_contrast {y : ℝ} (hy : (4194304 : ℝ) ≤ |y|) :
    ‖airyProfile y‖ + 1 / 4 < ‖airyProfile 0‖ := by
  have h := Complex.abs_re_le_norm (airyProfile 0)
  rw [abs_of_pos (by linarith [airyProfile_bright_at_origin])] at h
  linarith [airy_dark_outside hy, airyProfile_bright_at_origin]

/-- The positive-frequency native branch has the opposite quadratic phase
sign from the Airy comparison. Momentum reflection followed by conjugation
preserves the measured magnitude. -/
theorem freeTruncation_neg_time_norm (R t x : ℝ) (hR : 0 ≤ R) :
    ‖freeTruncation R (-t) x‖ = ‖freeTruncation R t x‖ := by
  let f := fun q : ℝ => phase (q ^ 3 / 3 + t * q ^ 2 + x * q)
  have hflip := intervalIntegral.integral_comp_neg (f := f) (a := -R) (b := R)
  rw [neg_neg] at hflip
  have hphase (q : ℝ) : f (-q) = conj (phase (q ^ 3 / 3 + (-t) * q ^ 2 + x * q)) := by
    unfold f
    rw [← phase_neg]
    congr 1
    ring
  simp_rw [hphase] at hflip
  have hle : -R ≤ R := by linarith
  rw [intervalIntegral.integral_of_le hle, _root_.integral_conj,
    ← intervalIntegral.integral_of_le hle] at hflip
  change conj (freeTruncation R (-t) x) = freeTruncation R t x at hflip
  rw [← hflip, Complex.norm_conj]

/-- With one fixed cutoff the three comparison windows have room for
native dispersion and aperture error in the detector's 1/16 budget. -/
theorem explicit_cutoff_readout {t x : ℝ} (ht : 0 ≤ t) (hT : t ≤ 8192)
    (hx : |x| ≤ 100663296) :
    |‖freeTruncation 65536 (-t) x‖ - ‖airyProfile (x - t ^ 2)‖| ≤ 1 / 128 := by
  have hy : 1024 ≤ (65536 - t) ^ 2 + (x - t ^ 2) := by
    nlinarith only [hT, (abs_le.mp hx).1]
  have h := freeTruncation_airy_error (R := 65536) (y := x - t ^ 2) ht
    (by linarith) (by linarith)
  rw [sub_add_cancel] at h
  have hh := abs_norm_sub_norm_le (freeTruncation 65536 t x)
    (phase (2 * t ^ 3 / 3 - t * x) * airyProfile (x - t ^ 2))
  rw [norm_mul, norm_phase, one_mul] at hh
  rw [freeTruncation_neg_time_norm _ _ _ (by norm_num)]
  exact hh.trans (h.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy).trans
      (by norm_num)))

end
end C19Airy
