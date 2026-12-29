/-
Copyright (c) 2026 Joris Roos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

/- Adapted for Lean Pool from roos-j/lean-trilinearht at
7b4209609e6a7fb9d9935973ee8541495f943660. Imports, names, proof organization and
Mathlib interfaces have been updated; original authorship is retained above. -/

meta import LeanPool.TrilinearHilbertTransform.Auto.ProofTools -- shake: keep

public import LeanPool.TrilinearHilbertTransform.Auto.Sec112bFiniteBaseDataPairs.Setup

/-!
# Fourier bounds for the exceptional-scale count

A low-frequency estimate and scalar bounds for the two logarithmic counts.
-/

@[expose] public section

section

namespace TrilinearHT.Auto
open MeasureTheory Metric
open scoped FourierTransform ComplexConjugate ENNReal

theorem continuous_fourierChar_mul (ν : ℝ) :
    Continuous fun x : ℝ => (Real.fourierChar (ν * x) : ℂ) :=
  continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (continuous_const.mul
      continuous_id))

theorem hasCompactSupport_of_abs_le {f : ℝ → ℂ} {R : ℝ} (hs : ∀ x, R < |x| → f x = 0) :
    HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => hs x (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx; linarith [not_le.mp hx])

/-- A function with vanishing integral against a low frequency. -/
theorem zero_mean_fourier_small {f : ℝ → ℂ} {K R : ℝ} (hR : 0 ≤ R) (hf : Continuous f)
    (hK : ∀ x, ‖f x‖ ≤ K) (hs : ∀ x, R < |x| → f x = 0) (h0 : ∫ x, f x = 0) (ν : ℝ) :
    ‖∫ x, f x * (Real.fourierChar (ν * x) : ℂ)‖ ≤ 2 * Real.pi * K * |ν| * R * (2 * R) := by
  have hfc := hasCompactSupport_of_abs_le hs
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  have hcont : Continuous fun x => f x * (Real.fourierChar (ν * x) : ℂ) :=
    hf.mul (continuous_fourierChar_mul ν)
  have hint : Integrable fun x => f x * (Real.fourierChar (ν * x) : ℂ) :=
    hcont.integrable_of_hasCompactSupport (hfc.mul_right)
  have he : (∫ x, f x * (Real.fourierChar (ν * x) : ℂ)) =
      ∫ x, f x * ((Real.fourierChar (ν * x) : ℂ) - 1) := by
    rw [show (fun x => f x * ((Real.fourierChar (ν * x) : ℂ) - 1)) =
      fun x => f x * (Real.fourierChar (ν * x) : ℂ) - f x by funext x; ring,
      integral_sub hint hfi, h0, sub_zero]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hbound : ∀ x, ‖f x * ((Real.fourierChar (ν * x) : ℂ) - 1)‖ ≤
      Set.indicator (Set.Icc (-R) R) (fun _ => K * (2 * Real.pi * (|ν| * R))) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hx, norm_mul]
      refine mul_le_mul (hK x) ((chart_fourierChar_sub_one_norm_le _).trans ?_) (norm_nonneg _)
        hK0
      rw [abs_mul]
      gcongr
      exact abs_le.mpr hx
    · rw [Set.indicator_of_notMem hx]
      have hx' : R < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hs x hx', zero_mul, norm_zero]
  rw [he]
  calc _ ≤ ∫ x, Set.indicator (Set.Icc (-R) R) (fun _ => K * (2 * Real.pi * (|ν| * R))) x :=
        norm_integral_le_of_norm_le ((continuous_const.integrableOn_Icc).integrable_indicator
            measurableSet_Icc)
          (Filter.Eventually.of_forall hbound)
    _ = _ := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul,
          max_eq_left (by linarith)]
        ring

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith

theorem exp_two_ge_seven : (7.38 : ℝ) ≤ Real.exp 2 := by
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have h := Real.exp_one_gt_d9
  have : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by gcongr
  rw [e]; norm_num at this ⊢; linarith

theorem log_seven_le_two : Real.log 7 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [exp_two_ge_seven]

theorem log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]; linarith [exp_two_ge_seven, Real.pi_lt_d2]

theorem le_exp_seven : (1008 : ℝ) ≤ Real.exp 7 := by
  have e7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
  have h := Real.exp_one_gt_d9
  have : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := by gcongr; linarith
  rw [e7]; norm_num at this ⊢; linarith

theorem log_lattice_const_le {d : ℕ} {Z : ℝ} (hZ1 : 1 ≤ Z) (hdZ : (d : ℝ) ≤ Z) :
    Real.log (2 * 7 ^ (d + d) * (2 * Real.pi) ^ ((d + 1) ^ 2)) ≤ 13 * Z ^ 2 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow]
  have h2 := log_two_le_one
  have h7 := log_seven_le_two
  have hπ := log_two_pi_le_two
  have h70 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have hπ0 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  push_cast
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have a1 : ((d : ℝ) + d) * Real.log 7 ≤ (Z + Z) * 2 := mul_le_mul (by linarith) h7 h70 (by
      linarith)
  have a2 : ((d : ℝ) + 1) ^ 2 * Real.log (2 * Real.pi) ≤ 2 * Z ^ 2 + 4 * Z + 2 := by
    calc _ ≤ (Z + 1) ^ 2 * 2 := mul_le_mul (by gcongr) hπ hπ0 (by positivity)
      _ = _ := by ring
  have hZZ : Z ≤ Z ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hZ1
  have hZ1' : 1 ≤ Z ^ 2 := one_le_pow₀ hZ1
  linarith

/-- The threshold that dominates all errors of the scale estimate. -/
theorem count_threshold_big {K E E₁ G ε Z a : ℝ} {m : ℕ} (hK : 1 ≤ K) (hE : 1 ≤ E)
    (hE₁ : 1 ≤ E₁) (hG : 1 ≤ G) (hε : 0 < ε) (hZ1 : 1 ≤ Z) (hZm : Z ≤ Z ^ m)
    (hZ2m : Z ^ 2 ≤ Z ^ m) (hlK : Real.log K ≤ Z) (hlε : Real.log ε⁻¹ ≤ Z)
    (hlG : Real.log G ≤ 13 * Z ^ 2) (hlE : Real.log E ≤ a * Z ^ m)
    (hlE₁ : Real.log E₁ ≤ a * Z ^ m) :
    (1000 + 8 * G * E₁) * K ^ 2 * E / ε ≤ Real.exp ((2 * a + 23) * Z ^ m) := by
  have hK0 : 0 < K := by linarith
  have hE0 : 0 < E := by linarith
  have hGE : 1 ≤ G * E₁ := one_le_mul_of_one_le_of_one_le hG hE₁
  have hpos : 0 < (1000 + 8 * G * E₁) * K ^ 2 * E / ε := by
    have : 0 < 1000 + 8 * G * E₁ := by nlinarith only [hE₁, hG]
    positivity
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  have h1 : Real.log (1000 + 8 * G * E₁) ≤ 7 + Real.log G + Real.log E₁ := by
    have : 1000 + 8 * G * E₁ ≤ Real.exp 7 * (G * E₁) := by
      have := mul_le_mul_of_nonneg_right le_exp_seven (by linarith : (0 : ℝ) ≤ G * E₁)
      linarith
    calc Real.log (1000 + 8 * G * E₁) ≤ Real.log (Real.exp 7 * (G * E₁)) :=
          Real.log_le_log (by linarith) this
      _ = 7 + Real.log G + Real.log E₁ := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_exp,
            Real.log_mul (by linarith) (by linarith)]; ring
  have h1000 : (0 : ℝ) < 1000 + 8 * G * E₁ := by linarith
  rw [div_eq_mul_inv, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hE0.ne', Real.log_mul h1000.ne' (by positivity),
    Real.log_pow]
  have hZm1 : 1 ≤ Z ^ m := hZ1.trans hZm
  have he : (2 * a + 23) * Z ^ m = 2 * (a * Z ^ m) + 23 * Z ^ m := by ring
  rw [he]
  push_cast
  linarith

/-- The thresholds `α = α₁ = e^{-Y}`, `β₁ = e^Y`, `2^{K₀} ≈ e^Y` make the errors at most `ε`. -/
theorem count_threshold_err {K E E₁ G ε Y : ℝ} (hK : 1 ≤ K) (hE : 1 ≤ E) (hE₁ : 1 ≤ E₁)
    (hG : 1 ≤ G) (hY : 0 < Y) (hbig : (1000 + 8 * G * E₁) * K ^ 2 * E / ε ≤ Real.exp Y)
    (hε : 0 < ε) :
    E * (4 * K * (4 * Real.pi * K * Real.exp (-Y) + 2 * K / Real.exp Y) +
      8 * (K ^ 2 * (2 * Real.pi * (9 * Real.exp (-Y))))) +
      8 * (K ^ 2 * (E * (E₁ * (G / 2 ^ ⌈Y / Real.log 2⌉₊)))) ≤ ε ∧
    Real.exp Y ≤ 2 ^ ⌈Y / Real.log 2⌉₊ ∧ (2 : ℝ) ^ ⌈Y / Real.log 2⌉₊ ≤ 2 * Real.exp Y := by
  set K₀ := ⌈Y / Real.log 2⌉₊ with hK₀
  set α := Real.exp (-Y) with hα
  have! hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have! h2K : Real.exp Y ≤ 2 ^ K₀ := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    apply Real.exp_le_exp.mpr
    have := Nat.le_ceil (Y / Real.log 2)
    rw [div_le_iff₀ hlog2] at this
    linarith
  have! h2K' : (2 : ℝ) ^ K₀ ≤ 2 * Real.exp Y := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    have! hY0 : 0 ≤ Y / Real.log 2 := by positivity
    have := Nat.ceil_lt_add_one hY0
    rw [show (2 : ℝ) * Real.exp Y = Real.exp (Real.log 2 + Y) by
      rw [Real.exp_add, Real.exp_log (by norm_num)]]
    apply Real.exp_le_exp.mpr
    have! h' : (K₀ : ℝ) * Real.log 2 ≤ (Y / Real.log 2 + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right this.le hlog2.le
    rw [add_mul, div_mul_cancel₀ _ hlog2.ne'] at h'
    linarith
  refine ⟨?_, h2K, h2K'⟩
  have! hαpos : 0 < α := Real.exp_pos _
  have! hαY : α * Real.exp Y = 1 := by rw [hα, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have! hinv : 1 / Real.exp Y = α := by rw [hα, Real.exp_neg, one_div]
  have! hG2 : G / 2 ^ K₀ ≤ G * α := by
    rw [div_le_iff₀ (by positivity)]
    calc G = G * (α * Real.exp Y) := by rw [hαY, mul_one]
      _ ≤ G * (α * 2 ^ K₀) := by gcongr
      _ = G * α * 2 ^ K₀ := by ring
  have! h2 : 2 * K / Real.exp Y = 2 * K * α := by rw [← hinv]; ring
  rw [h2]
  have! hK0 : 0 < K := by linarith
  have! hE0 : 0 < E := by linarith
  have! h0 : 0 ≤ α * K ^ 2 * E := by positivity
  have! hπ := Real.pi_lt_d2
  have! hmain : E * (4 * K * (4 * Real.pi * K * α + 2 * K * α) +
      8 * (K ^ 2 * (2 * Real.pi * (9 * α)))) + 8 * (K ^ 2 * (E * (E₁ * (G * α)))) ≤
      α * ((1000 + 8 * G * E₁) * K ^ 2 * E) := by
    have! e1 : E * (4 * K * (4 * Real.pi * K * α + 2 * K * α) +
        8 * (K ^ 2 * (2 * Real.pi * (9 * α)))) + 8 * (K ^ 2 * (E * (E₁ * (G * α)))) =
        (α * K ^ 2 * E) * (160 * Real.pi + 8) + 8 * ((α * K ^ 2 * E) * (G * E₁)) := by ring
    have! e2 : α * ((1000 + 8 * G * E₁) * K ^ 2 * E) =
        (α * K ^ 2 * E) * 1000 + 8 * ((α * K ^ 2 * E) * (G * E₁)) := by ring
    rw [e1, e2]
    have : (α * K ^ 2 * E) * (160 * Real.pi + 8) ≤ (α * K ^ 2 * E) * 1000 :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    linarith
  have! hfin : α * ((1000 + 8 * G * E₁) * K ^ 2 * E) ≤ ε := by
    have := mul_le_mul_of_nonneg_left hbig hαpos.le
    rw [hαY, mul_div_assoc', div_le_one hε] at this
    exact this
  calc _ ≤ E * (4 * K * (4 * Real.pi * K * α + 2 * K * α) +
        8 * (K ^ 2 * (2 * Real.pi * (9 * α)))) + 8 * (K ^ 2 * (E * (E₁ * (G * α)))) := by
        gcongr
    _ ≤ _ := hmain.trans hfin

/-- The logarithmic count is polynomial. -/
theorem count_logs_le {d m : ℕ} {Z a E Y : ℝ} {K₀ : ℕ} (hZ2 : 2 ≤ Z) (hdZ : (d : ℝ) ≤ Z)
    (ha : 1 ≤ a) (hE : 1 ≤ E) (hlE : Real.log E ≤ a * Z ^ m)
    (hY : Y = (2 * a + 23) * Z ^ m) (h2K : (2 : ℝ) ^ K₀ ≤ 2 * Real.exp Y) :
    9 * (32 * (((d * d + 1 : ℕ) : ℝ) + 1) ^ 4 *
        (Real.log (2 * E) + Real.log (2 * E / Real.exp (-Y)))) +
      32 * (((d + 1 : ℕ) : ℝ) + 1) ^ 4 *
        (Real.log (2 * (E * (1 + 2 ^ K₀))) + Real.log (2 * Real.exp Y / Real.exp (-Y))) ≤
      (4608 * (4 * a + 25) + 512 * (7 * a + 73)) * Z ^ (m + 8) := by
  have! hZ1 : 1 ≤ Z := by linarith
  have! hZm1 : 1 ≤ Z ^ m := one_le_pow₀ hZ1
  have! hE0 : 0 < E := by linarith
  have! hYpos : 0 < Y := by rw [hY]; positivity
  have! h2 := log_two_le_one
  have! hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have! hlE0 : 0 ≤ Real.log E := Real.log_nonneg hE
  have! hYe : Y = 2 * (a * Z ^ m) + 23 * Z ^ m := by rw [hY]; ring
  have! hlogA : Real.log (2 * E) + Real.log (2 * E / Real.exp (-Y)) =
      2 * Real.log 2 + 2 * Real.log E + Y := by
    rw [Real.log_mul (by norm_num) hE0.ne', Real.log_div (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) hE0.ne', Real.log_exp]; ring
  have! hl1 : Real.log (2 * E) + Real.log (2 * E / Real.exp (-Y)) ≤ (4 * a + 25) * Z ^ m := by
    rw [hlogA]
    have! he : (4 * a + 25) * Z ^ m = 4 * (a * Z ^ m) + 25 * Z ^ m := by ring
    rw [he]; linarith
  have! hl1' : 0 ≤ Real.log (2 * E) + Real.log (2 * E / Real.exp (-Y)) := by
    rw [hlogA]; linarith
  have! hEY : 1 + (2 : ℝ) ^ K₀ ≤ Real.exp 2 * Real.exp Y := by
    have! h3 : 3 ≤ Real.exp 2 := by linarith [exp_two_ge_seven]
    have! hY1 : 1 ≤ Real.exp Y := Real.one_le_exp hYpos.le
    have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ Real.exp Y)
    linarith
  have! hlog3 : Real.log (2 * (E * (1 + 2 ^ K₀))) ≤ Real.log 2 + Real.log E + 2 + Y := by
    calc Real.log (2 * (E * (1 + 2 ^ K₀))) ≤ Real.log (2 * (E * (Real.exp 2 * Real.exp Y))) :=
          Real.log_le_log (by positivity) (by gcongr)
      _ = Real.log 2 + Real.log E + 2 + Y := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hE0.ne' (by positivity),
            Real.log_mul (by positivity) (by positivity)]
          simp only [Real.log_exp]; ring
  have! hlog3' : 0 ≤ Real.log (2 * (E * (1 + 2 ^ K₀))) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ 2 ^ K₀ := one_le_pow₀ (by norm_num)
    have := one_le_mul_of_one_le_of_one_le hE (by linarith : (1 : ℝ) ≤ 1 + 2 ^ K₀)
    linarith)
  have! hlog4 : Real.log (2 * Real.exp Y / Real.exp (-Y)) = Real.log 2 + 2 * Y := by
    rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num)
      (Real.exp_pos _).ne']
    simp only [Real.log_exp]; ring
  have! hl2' : Real.log (2 * (E * (1 + 2 ^ K₀))) + Real.log (2 * Real.exp Y / Real.exp (-Y)) ≤
      (7 * a + 73) * Z ^ m := by
    rw [hlog4]
    have! he : (7 * a + 73) * Z ^ m = 7 * (a * Z ^ m) + 73 * Z ^ m := by ring
    rw [he]; linarith
  have! hl2'' : 0 ≤ Real.log (2 * (E * (1 + 2 ^ K₀))) +
      Real.log (2 * Real.exp Y / Real.exp (-Y)) := by
    rw [hlog4]; linarith
  have! hd1 : (((d * d + 1 : ℕ) : ℝ) + 1) ≤ 2 * Z ^ 2 := by
    push_cast
    have! h1 := mul_le_mul hdZ hdZ (Nat.cast_nonneg d) (by linarith)
    have! h2 : (2 : ℝ) * 2 ≤ Z * Z := mul_le_mul hZ2 hZ2 (by norm_num) (by linarith)
    rw [sq]; linarith
  have! hd2 : (((d + 1 : ℕ) : ℝ) + 1) ≤ 2 * Z := by push_cast; linarith
  have! hb1 : (((d * d + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ 16 * Z ^ 8 := by
    calc _ ≤ (2 * Z ^ 2) ^ 4 := by gcongr
      _ = 16 * Z ^ 8 := by ring
  have! hb2 : (((d + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ 16 * Z ^ 8 := by
    calc _ ≤ (2 * Z) ^ 4 := by gcongr
      _ = 16 * Z ^ 4 := by ring
      _ ≤ 16 * Z ^ 8 := by gcongr; norm_num
  have! hZ8 : Z ^ (m + 8) = Z ^ 8 * Z ^ m := by rw [pow_add, mul_comm]
  calc _ ≤ 9 * (32 * (16 * Z ^ 8) * ((4 * a + 25) * Z ^ m)) +
        32 * (16 * Z ^ 8) * ((7 * a + 73) * Z ^ m) := by
        gcongr
    _ = _ := by rw [hZ8]; ring

end TrilinearHT.Auto

end
