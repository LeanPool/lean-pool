/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.MultiplierCap

/-!
# Windows from derivative bounds, the function `r` with mean zero, Parseval (PROOF.md, 3)

Three ingredients of the multiplier. A `C²` function that vanishes off an interval is a window
function of some height (`exists_isWindow`, used for every fixed bump). Some `r` in the Wiener
algebra has mean value `0` and is `1` away from `π` (`exists_r`). The integral of `|P|²` over a
period is at most `2π` times the largest coefficient of `P` times its norm (`parseval_le`).
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- The smooth step `Real.smoothTransition` is `C²`. -/
theorem contDiff_smooth : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff

/-- Every `C²` function that vanishes off `[a, a + ℓ]` is a window function of some height there. -/
theorem exists_isWindow (f : ℝ → ℂ) (a ℓ : ℝ) (hℓ : 0 < ℓ) (hf : ContDiff ℝ 2 f)
    (h0 : ∀ x ∉ Icc a (a + ℓ), f x = 0) : ∃ B, 0 < B ∧ IsWindow f a ℓ B := by
  have c0 : Continuous f := hf.continuous
  have c1 : ContDiff ℝ 1 (deriv f) := by
    have : ContDiff ℝ (1 + 1) f := by simpa [one_add_one_eq_two] using hf
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have c2 : Continuous (deriv (deriv f)) := c1.continuous_deriv le_rfl
  have bd : ∀ g : ℝ → ℂ, Continuous g → (∀ x ∉ Icc a (a + ℓ), g x = 0) → ∃ K, ∀ x, ‖g x‖ ≤ K :=
    fun g hg hg0 => (HasCompactSupport.intro isCompact_Icc hg0).exists_bound_of_continuous hg
  obtain ⟨K0, h0'⟩ := bd f c0 h0
  obtain ⟨K1, h1⟩ := bd _ c1.continuous (deriv_zero_off h0)
  obtain ⟨K2, h2⟩ := bd _ c2 (deriv_zero_off (deriv_zero_off h0))
  refine ⟨max 1 (max K0 (max (K1 * ℓ) (K2 * ℓ ^ 2))), by positivity, hf, h0,
    fun x => ?_, fun x => ?_,
    fun x => ?_⟩
  · exact (h0' x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [le_div_iff₀ hℓ]
    exact (mul_le_mul_of_nonneg_right (h1 x) hℓ.le).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (h2 x) (by positivity)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- The mean value of the constant function `1` is `1`. -/
theorem coeff_one_zero : coeff 1 0 = 1 := by
  obtain ⟨e, -, he, hc⟩ := exists_character 0
  have : (1 : Wiener) = e := ev_ext fun x => by rw [he x, AddCircle.fourier_zero, ev_one]
  rw [this, hc]; simp

/-- Some `r` in the Wiener algebra has mean value `0` and is `1` away from `π`, namely where
`|sin (w / 2)| < 1 / 5`. -/
theorem exists_r : ∃ r : Wiener, coeff r 0 = 0 ∧
    ∀ w : ℝ, |Real.sin (w / 2)| < 1 / 5 → ev r (w : 𝕋) = 1 := by
  let b : ℝ → ℂ := fun x => ((Real.smoothTransition (x - Real.pi + 1) *
    Real.smoothTransition (1 - (x - Real.pi)) : ℝ) : ℂ)
  have hb : ContDiff ℝ 2 b :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_smooth.comp (by fun_prop)).mul
      (contDiff_smooth.comp (by fun_prop)))
  have hb0 : ∀ x ∉ Icc (Real.pi - 1) (Real.pi - 1 + 2), b x = 0 := by
    intro x hx
    simp only [b]
    by_cases h : x < Real.pi - 1
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x - Real.pi + 1 ≤ 0)]; simp
    · have : Real.pi - 1 + 2 < x := by
        by_contra h'; exact hx ⟨by linarith, by linarith⟩
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : 1 - (x - Real.pi) ≤ 0)]; simp
  obtain ⟨B, -, hW⟩ := exists_isWindow b (Real.pi - 1) 2 (by norm_num) hb hb0
  obtain ⟨C, -, hE⟩ := exists_wiener_of_isWindow
  obtain ⟨g, -, hg, hgc⟩ := hE b (Real.pi - 1) 2 B 0 (by norm_num) (by norm_num) hW
  -- the mean value of `b` is not zero
  have hm : coeff g 0 ≠ 0 := by
    rw [hgc 0]
    have e1 : ∀ x : ℝ, b x * Complex.exp (((0 : ℝ) - ((0 : ℤ) : ℂ)) * x * Complex.I) =
        ((Real.smoothTransition (x - Real.pi + 1) *
          Real.smoothTransition (1 - (x - Real.pi)) : ℝ) : ℂ) := by
      intro x; simp [b]
    simp only [e1]
    rw [integral_complex_ofReal]
    refine mul_ne_zero ?_ ?_
    · exact_mod_cast (inv_pos.mpr Real.two_pi_pos).ne'
    · have hc : Continuous fun x : ℝ => Real.smoothTransition (x - Real.pi + 1) *
          Real.smoothTransition (1 - (x - Real.pi)) :=
        (Real.smoothTransition.continuous.comp (by fun_prop)).mul
          (Real.smoothTransition.continuous.comp (by fun_prop))
      have hpos : 0 < ∫ x : ℝ, Real.smoothTransition (x - Real.pi + 1) *
          Real.smoothTransition (1 - (x - Real.pi)) := by
        refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := Real.pi) ?_ ?_ ?_
        · refine HasCompactSupport.intro
            (isCompact_Icc (a := Real.pi - 1) (b := Real.pi - 1 + 2)) ?_
          intro x hx
          have := hb0 x hx
          simp only [b] at this
          exact_mod_cast this
        · intro x
          exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
        · simp
      exact_mod_cast hpos.ne'
  refine ⟨1 - (coeff g 0)⁻¹ • g, ?_, ?_⟩
  · have e : (1 : Wiener) - (coeff g 0)⁻¹ • g = 1 + (-(coeff g 0)⁻¹) • g := by
      rw [neg_smul, sub_eq_add_neg]
    rw [e, coeff_add, coeff_smul, coeff_one_zero, neg_mul, inv_mul_cancel₀ hm]; ring
  · intro w hw
    obtain ⟨y, hy, hyw⟩ := exists_rep (Real.pi - 1) (w : 𝕋)
    have hz : b y = 0 := by
      refine hb0 y fun hy' => ?_
      have hc : Real.cos w = Real.cos y := cos_eq_of_coe hyw.symm
      have h1 : Real.cos w = 1 - 2 * Real.sin (w / 2) ^ 2 := by
        have := Real.cos_two_mul (w / 2)
        rw [show 2 * (w / 2) = w by ring] at this
        rw [this]; nlinarith [Real.sin_sq_add_cos_sq (w / 2)]
      have h2 : Real.sin (w / 2) ^ 2 < 1 / 25 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (w / 2))]
      have h3 : Real.cos y = -Real.cos (y - Real.pi) := by rw [Real.cos_sub_pi]; ring
      have h4 : 1 - (y - Real.pi) ^ 2 / 2 ≤ Real.cos (y - Real.pi) := Real.one_sub_sq_div_two_le_cos
      have h5 : (y - Real.pi) ^ 2 ≤ 1 := by nlinarith [hy'.1, hy'.2]
      nlinarith
    rw [← hyw, ev_sub, ev_smul, hg y hy, hz, ev_one]; simp

/-- Parseval, as an inequality: `∫ |P|² ≤ 2π · sup |P̂| · ‖P‖_A`. -/
theorem parseval_le (P : Wiener) (κ : ℝ) (h : ∀ n, ‖coeff P n‖ ≤ κ) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), ‖ev P (z : 𝕋)‖ ^ 2 ≤ 2 * Real.pi * (κ * wnorm P) := by
  have e1 : ∫ z in (0 : ℝ)..(2 * Real.pi), ‖ev P (z : 𝕋)‖ ^ 2 = ∫ x : 𝕋, ‖ev P x‖ ^ 2 := by
    have := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 fun x : 𝕋 => ‖ev P x‖ ^ 2
    rwa [zero_add] at this
  have e2 : ∫ x : 𝕋, ‖ev P x‖ ^ 2 =
      2 * Real.pi * ∫ x : 𝕋, ‖ev P x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
  have e3 : ∑' n : ℤ, ‖coeff P n‖ ^ 2 = ∫ x : 𝕋, ‖ev P x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have h1 := AddCircle.tsum_sq_fourierCoeff (T := 2 * Real.pi)
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (P : C(𝕋, ℂ)))
    have h2 : ∀ n : ℤ,
        AddCircle.fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (P : C(𝕋, ℂ))) n =
        coeff P n := fun n => AddCircle.fourierCoeff_toLp (P : C(𝕋, ℂ)) n
    simp only [h2] at h1
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      AddCircle.haarAddCircle (P : C(𝕋, ℂ))]
      with x hx
    rw [hx]; rfl
  rw [e1, e2, ← e3]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (h 0)
  have h3 : ∀ n : ℤ, ‖coeff P n‖ ^ 2 ≤ κ * ‖coeff P n‖ := fun n => by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)
  have h4 : Summable fun n : ℤ => κ * ‖coeff P n‖ := (summable_norm_coeff P).mul_left κ
  calc ∑' n : ℤ, ‖coeff P n‖ ^ 2 ≤ ∑' n : ℤ, κ * ‖coeff P n‖ :=
        (Summable.of_nonneg_of_le (fun _ => by positivity) h3 h4).tsum_le_tsum h3 h4
    _ = κ * wnorm P := tsum_mul_left

end Uniq
