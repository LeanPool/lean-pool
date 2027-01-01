/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Fourier coefficients and Fejér smoothing for periodic trapezoids, with coefficient bounds. -/

@[expose] public section

namespace Li2611

/-- Representative of `t (mod 1)` in `[-1/2, 1/2)` (`PROOF.md`, Section 2.1). -/
noncomputable def rho (t : ℝ) : ℝ :=
  t - (⌊t + 1 / 2⌋ : ℝ)

/-- The `1`-periodic trapezoid function `v_{2δ}` (`PROOF.md`, Section 2.1). -/
noncomputable def trapezoid (δ t : ℝ) : ℝ :=
  min 1 (max 0 (2 - |rho t| / (2 * δ)))

/-- Real Fourier coefficient `v̂_{2δ}(k)` (`PROOF.md`, Lemma 2). -/
noncomputable def vHat (δ : ℝ) (k : ℤ) : ℝ :=
  ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), trapezoid δ x * Real.cos (2 * Real.pi * (k : ℝ) * x)

/-- Real Fejér kernel `K_L(s)` (`PROOF.md`, Section 2.2). -/
noncomputable def fejerKernel (L : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
    (1 - |(k : ℝ)| / ((L : ℝ) + 1)) * Real.cos (2 * Real.pi * (k : ℝ) * s)

/-- Fejér-smoothed trapezoid `u_{δ, L}(t)` (`PROOF.md`, Section 2.2). -/
noncomputable def uSmooth (δ : ℝ) (L : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), trapezoid δ (t - s) * fejerKernel L s

/-- Coefficient `c_{δ, L}(k)` of `u_{δ, L}` (`PROOF.md`, Section 2.2). -/
noncomputable def uCoeff (δ : ℝ) (L : ℕ) (k : ℤ) : ℝ :=
  (1 - |(k : ℝ)| / ((L : ℝ) + 1)) * vHat δ k

/-- Coefficient of `1 - u_{δ, L}` at frequency `k` (`PROOF.md`, Section 2.2). -/
noncomputable def uTildeCoeff (δ : ℝ) (L : ℕ) (k : ℤ) : ℝ :=
  if k = 0 then 1 - uCoeff δ L 0 else -uCoeff δ L k

lemma rho_add_int (t : ℝ) (m : ℤ) : rho (t + (m : ℝ)) = rho t := by
  unfold rho
  have hfl : ⌊t + (m : ℝ) + 1 / 2⌋ = ⌊t + 1 / 2⌋ + m := by
    rw [Int.floor_eq_iff]
    exact ⟨by push_cast; linarith [Int.floor_le (t + 1 / 2)],
      by push_cast; linarith [Int.lt_floor_add_one (t + 1 / 2)]⟩
  rw [hfl]
  push_cast
  ring

lemma rho_periodic : Function.Periodic rho 1 := by
  intro t
  simpa using rho_add_int t 1

lemma rho_eq_self_of_mem {x : ℝ} (hlo : -1 / 2 ≤ x) (hhi : x < 1 / 2) : rho x = x := by
  unfold rho
  have hfl : ⌊x + 1 / 2⌋ = 0 := by
    rw [Int.floor_eq_iff]
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [hfl]
  simp

lemma abs_rho_eq_abs_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |rho x| = |x| := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · rw [rho_eq_self_of_mem (by linarith) hlt]
  · unfold rho
    norm_num

lemma abs_rho_neg (t : ℝ) : |rho (-t)| = |rho t| := by
  let m : ℤ := ⌊t + 1 / 2⌋
  have hm1 : (m : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have hm2 : t + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
  rcases eq_or_lt_of_le hm1 with heq | hlt
  · have ht : rho t = -1 / 2 := by
      unfold rho
      change t - (m : ℝ) = -1 / 2
      linarith
    have hneg_arg : -t + 1 / 2 = ((1 - m : ℤ) : ℝ) := by
      push_cast
      linarith
    have hneg_rho : rho (-t) = -1 / 2 := by
      unfold rho
      rw [hneg_arg, Int.floor_intCast]
      push_cast
      linarith
    rw [ht, hneg_rho]
  · have hfl_neg : ⌊-t + 1 / 2⌋ = -m := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hneg_rho : rho (-t) = -rho t := by
      unfold rho
      rw [hfl_neg]
      change -t - ((-m : ℤ) : ℝ) = -(t - (m : ℝ))
      push_cast
      ring
    rw [hneg_rho, abs_neg]

lemma trapezoid_nonneg (δ t : ℝ) : 0 ≤ trapezoid δ t := by
  unfold trapezoid
  exact le_min (by norm_num) (le_max_left _ _)

lemma trapezoid_le_one (δ t : ℝ) : trapezoid δ t ≤ 1 := by
  unfold trapezoid
  exact min_le_left _ _

lemma trapezoid_add_int (δ t : ℝ) (m : ℤ) : trapezoid δ (t + (m : ℝ)) = trapezoid δ t := by
  unfold trapezoid
  rw [rho_add_int]

lemma trapezoid_sub_int (δ t : ℝ) (m : ℤ) : trapezoid δ (t - (m : ℝ)) = trapezoid δ t := by
  have h : t - (m : ℝ) = t + ((-m : ℤ) : ℝ) := by push_cast; ring
  rw [h, trapezoid_add_int]

lemma trapezoid_periodic (δ : ℝ) : Function.Periodic (trapezoid δ) 1 := by
  intro t
  simpa using trapezoid_add_int δ t 1

lemma trapezoid_neg (δ t : ℝ) : trapezoid δ (-t) = trapezoid δ t := by
  unfold trapezoid
  rw [abs_rho_neg]

lemma trapezoid_eq_zero_of_Ioo {δ y : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48)
    (hy1 : 1 / 4 < y) (hy2 : y < 3 / 4) : trapezoid δ y = 0 := by
  have hquarter : 1 / 4 < |rho y| := by
    rcases lt_or_ge y (1 / 2) with hlt | hge
    · rw [rho_eq_self_of_mem (by linarith) hlt, abs_of_pos (by linarith)]
      exact hy1
    · have hfl : ⌊y + 1 / 2⌋ = 1 := by
        rw [Int.floor_eq_iff]
        exact ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hry : rho y = y - 1 := by unfold rho; rw [hfl]; norm_num
      rw [hry, abs_of_neg (by linarith)]
      linarith
  have hdiv : 2 ≤ |rho y| / (2 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold trapezoid
  rw [max_eq_left (by linarith), min_eq_right (by norm_num)]

lemma trapezoid_continuous {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) :
    Continuous (trapezoid δ) := by
  rw [continuous_iff_continuousAt]
  intro t
  let m : ℤ := ⌊t + 1 / 4⌋
  let x : ℝ := t - (m : ℝ)
  have hm1 : (m : ℝ) ≤ t + 1 / 4 := Int.floor_le (t + 1 / 4)
  have hm2 : t + 1 / 4 < (m : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 4)
  have hx_lo : -1 / 4 ≤ x := by dsimp [x]; linarith
  have hx_hi : x < 3 / 4 := by dsimp [x]; linarith
  have hcat_x : ContinuousAt (trapezoid δ) x := by
    rcases lt_or_ge x (1 / 2) with hlt | hge
    · let g : ℝ → ℝ := fun y ↦ min 1 (max 0 (2 - |y| / (2 * δ)))
      have hg_cont : Continuous g :=
        continuous_const.min
          (continuous_const.max (continuous_const.sub (continuous_abs.div_const (2 * δ))))
      have heq : trapezoid δ =ᶠ[nhds x] g := by
        filter_upwards [Ioo_mem_nhds (by linarith : (-1 / 2 : ℝ) < x) hlt] with y hy
        unfold trapezoid g
        rw [rho_eq_self_of_mem (le_of_lt hy.1) hy.2]
      exact hg_cont.continuousAt.congr heq.symm
    · have heq : trapezoid δ =ᶠ[nhds x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds (by linarith : (1 / 4 : ℝ) < x) hx_hi] with y hy
        exact trapezoid_eq_zero_of_Ioo hδ0 hδ hy.1 hy.2
      exact continuousAt_const.congr heq.symm
  have hshift : trapezoid δ = (trapezoid δ) ∘ (fun y : ℝ ↦ y - (m : ℝ)) := by
    funext y
    exact (trapezoid_sub_int δ y m).symm
  rw [hshift]
  exact ContinuousAt.comp hcat_x (continuousAt_id.sub continuousAt_const)

lemma vHat_neg (δ : ℝ) (k : ℤ) : vHat δ (-k) = vHat δ k := by
  unfold vHat
  congr 1
  ext x
  push_cast
  have harg : 2 * Real.pi * -(k : ℝ) * x = -(2 * Real.pi * (k : ℝ) * x) := by ring
  rw [harg, Real.cos_neg]

private lemma vHat_eq_two_mul_half {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (k : ℤ) :
    vHat δ k =
      2 * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), trapezoid δ x * Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  unfold vHat
  let f : ℝ → ℝ := fun x ↦ trapezoid δ x * Real.cos (2 * Real.pi * (k : ℝ) * x)
  have hf_cont : Continuous f :=
    (trapezoid_continuous hδ0 hδ).mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) 0)
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
  change ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x = 2 * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x
  rw [← hsplit]
  have hneg : ∫ x in (-1 / 2 : ℝ)..(0 : ℝ), f x = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x := by
    have hc := intervalIntegral.integral_comp_neg f (a := 0) (b := 1 / 2)
    simp only [neg_zero, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr (fun x _ ↦ ?_)
    dsimp [f]
    rw [trapezoid_neg]
    have harg : 2 * Real.pi * (k : ℝ) * (-x) = -(2 * Real.pi * (k : ℝ) * x) := by ring
    rw [harg, Real.cos_neg]
  linarith

private lemma vHat_split_two_pieces {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (k : ℤ) :
    vHat δ k =
      2 * ((∫ x in (0 : ℝ)..(2 * δ), Real.cos (2 * Real.pi * (k : ℝ) * x)) +
        (∫ x in (2 * δ)..(4 * δ),
          (2 - x / (2 * δ)) * Real.cos (2 * Real.pi * (k : ℝ) * x))) := by
  rw [vHat_eq_two_mul_half hδ0 hδ k]
  let f : ℝ → ℝ := fun x ↦ trapezoid δ x * Real.cos (2 * Real.pi * (k : ℝ) * x)
  have hf_cont : Continuous f :=
    (trapezoid_continuous hδ0 hδ).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * δ))
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (2 * δ) (4 * δ))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (4 * δ))
    (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (4 * δ) (1 / 2))
  change 2 * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x = _
  rw [← hs2, ← hs1]
  have hp1 : ∫ x in (0 : ℝ)..(2 * δ), f x =
      ∫ x in (0 : ℝ)..(2 * δ), Real.cos (2 * Real.pi * (k : ℝ) * x) := by
    refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
    rw [Set.uIcc_of_le (by linarith)] at hx
    rcases hx with ⟨hx0, hx1⟩
    dsimp [f]
    have hrho : |rho x| = x := by
      rw [rho_eq_self_of_mem (by linarith) (by linarith), abs_of_nonneg hx0]
    have hdiv : |rho x| / (2 * δ) ≤ 1 := by
      rw [hrho, div_le_one (by positivity)]
      exact hx1
    have htr : trapezoid δ x = 1 := by
      unfold trapezoid
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    rw [htr, one_mul]
  have hp2 : ∫ x in (2 * δ)..(4 * δ), f x =
      ∫ x in (2 * δ)..(4 * δ), (2 - x / (2 * δ)) * Real.cos (2 * Real.pi * (k : ℝ) * x) := by
    refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
    rw [Set.uIcc_of_le (by linarith)] at hx
    rcases hx with ⟨hx0, hx1⟩
    dsimp [f]
    have hrho : |rho x| = x := by
      rw [rho_eq_self_of_mem (by linarith) (by linarith), abs_of_nonneg (by linarith)]
    have hlo_div : 1 ≤ x / (2 * δ) := (one_le_div (by positivity)).mpr hx0
    have hhi_div : x / (2 * δ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have htr : trapezoid δ x = 2 - x / (2 * δ) := by
      unfold trapezoid
      rw [hrho, max_eq_right (by linarith), min_eq_right (by linarith)]
    rw [htr]
  have hp3 : ∫ x in (4 * δ)..(1 / 2 : ℝ), f x = 0 := by
    have hcongr : ∫ x in (4 * δ)..(1 / 2 : ℝ), f x = ∫ _ in (4 * δ)..(1 / 2 : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
      rw [Set.uIcc_of_le (by linarith)] at hx
      rcases hx with ⟨hx0, hx1⟩
      dsimp [f]
      have hrho : |rho x| = x := by
        rw [abs_rho_eq_abs_of_abs_le (abs_le.mpr ⟨by linarith, hx1⟩),
          abs_of_nonneg (by linarith)]
      have hdiv : 2 ≤ |rho x| / (2 * δ) := by
        rw [hrho, le_div_iff₀ (by positivity)]
        linarith
      have htr : trapezoid δ x = 0 := by
        unfold trapezoid
        rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
      rw [htr, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hp1, hp2, hp3, add_zero]

lemma vHat_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) : vHat δ 0 = 6 * δ := by
  rw [vHat_split_two_pieces hδ0 hδ 0]
  simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
  have hi1 : ∫ _ in (0 : ℝ)..(2 * δ), (1 : ℝ) = 2 * δ := by
    simp
  let F : ℝ → ℝ := fun x ↦ 2 * x - x ^ 2 / (4 * δ)
  have hderiv : ∀ x ∈ Set.uIcc (2 * δ) (4 * δ), HasDerivAt F (2 - x / (2 * δ)) x := by
    intro x _
    dsimp [F]
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (4 * δ)) (x / (2 * δ)) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      convert hsq.div_const (4 * δ) using 1
      field_simp [ne_of_gt hδ0]
      ring
    exact hd1.sub hd2
  have hint : IntervalIntegrable (fun x : ℝ ↦ 2 - x / (2 * δ))
      MeasureTheory.volume (2 * δ) (4 * δ) :=
    (continuous_const.sub (continuous_id.div_const (2 * δ))).intervalIntegrable _ _
  have hi2 : ∫ x in (2 * δ)..(4 * δ), (2 - x / (2 * δ)) = F (4 * δ) - F (2 * δ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hi1, hi2]
  dsimp [F]
  field_simp [ne_of_gt hδ0]
  ring

/-- The antiderivative of `cos (ω * x)` for nonzero frequency. -/
lemma hasDerivAt_sin_mul_div (ω x : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y) / ω) (Real.cos (ω * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by
    simpa using (hasDerivAt_id x).const_mul ω
  simpa only [mul_div_cancel_right₀ _ hω] using hlin.sin.div_const ω

lemma vHat_eq_of_ne_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) {k : ℤ} (hk : k ≠ 0) :
    vHat δ k =
      (Real.cos (4 * Real.pi * (k : ℝ) * δ) - Real.cos (8 * Real.pi * (k : ℝ) * δ)) /
        (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * δ) := by
  rw [vHat_split_two_pieces hδ0 hδ k]
  let ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hω_ne : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hk_ne
  let F1 : ℝ → ℝ := fun x ↦ Real.sin (ω * x) / ω
  have hdF1 : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * δ), HasDerivAt F1 (Real.cos (ω * x)) x := by
    intro x _
    exact hasDerivAt_sin_mul_div ω x hω_ne
  have hi1 : ∫ x in (0 : ℝ)..(2 * δ), Real.cos (ω * x) = F1 (2 * δ) - F1 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdF1
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  let F2 : ℝ → ℝ := fun x ↦
    (2 - x / (2 * δ)) * (Real.sin (ω * x) / ω) - Real.cos (ω * x) / (2 * δ * ω ^ 2)
  have hdF2 : ∀ x ∈ Set.uIcc (2 * δ) (4 * δ),
      HasDerivAt F2 ((2 - x / (2 * δ)) * Real.cos (ω * x)) x := by
    intro x _
    dsimp [F2]
    have hlin : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have hd_aff : HasDerivAt (fun y : ℝ ↦ 2 - y / (2 * δ)) (-(1 / (2 * δ))) x := by
      convert ((hasDerivAt_id' x).div_const (2 * δ)).const_sub (2 : ℝ) using 1
    have hd_sin : HasDerivAt (fun y : ℝ ↦ Real.sin (ω * y) / ω) (Real.cos (ω * x)) x := by
      exact hasDerivAt_sin_mul_div ω x hω_ne
    have hd_cos : HasDerivAt (fun y : ℝ ↦ Real.cos (ω * y) / (2 * δ * ω ^ 2))
        (-Real.sin (ω * x) * ω / (2 * δ * ω ^ 2)) x :=
      hlin.cos.div_const (2 * δ * ω ^ 2)
    convert (hd_aff.mul hd_sin).sub hd_cos using 1
    field_simp [ne_of_gt hδ0, hω_ne]
    ring
  have hi2 : ∫ x in (2 * δ)..(4 * δ), (2 - x / (2 * δ)) * Real.cos (ω * x) =
      F2 (4 * δ) - F2 (2 * δ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdF2
      (((continuous_const.sub (continuous_id.div_const (2 * δ))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
  change 2 * ((∫ x in (0 : ℝ)..(2 * δ), Real.cos (ω * x)) +
      (∫ x in (2 * δ)..(4 * δ), (2 - x / (2 * δ)) * Real.cos (ω * x))) = _
  rw [hi1, hi2]
  dsimp [F1, F2, ω]
  rw [mul_zero, Real.sin_zero, zero_div, sub_zero]
  have harg4 : 2 * Real.pi * (k : ℝ) * (2 * δ) = 4 * Real.pi * (k : ℝ) * δ := by ring
  have harg8 : 2 * Real.pi * (k : ℝ) * (4 * δ) = 8 * Real.pi * (k : ℝ) * δ := by ring
  rw [harg4, harg8]
  field_simp [ne_of_gt hδ0, hpi_ne, hk_ne]
  ring

lemma abs_vHat_le_six_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (k : ℤ) :
    |vHat δ k| ≤ 6 * δ := by
  have h0 := vHat_zero hδ0 hδ
  have hf_int : IntervalIntegrable (trapezoid δ) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    (trapezoid_continuous hδ0 hδ).intervalIntegrable _ _
  have hg_int : IntervalIntegrable
      (fun x ↦ trapezoid δ x * Real.cos (2 * Real.pi * (k : ℝ) * x))
      MeasureTheory.volume (-1 / 2) (1 / 2) :=
    ((trapezoid_continuous hδ0 hδ).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have h0_eq : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), trapezoid δ x = 6 * δ := by
    simpa [vHat] using h0
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hneg : -(6 * δ) = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), -trapezoid δ x := by
      rw [intervalIntegral.integral_neg, h0_eq]
    rw [hneg]
    refine intervalIntegral.integral_mono_on (by norm_num) hf_int.neg hg_int (fun x _ ↦ ?_)
    have htr := trapezoid_nonneg δ x
    have hcos := Real.neg_one_le_cos (2 * Real.pi * (k : ℝ) * x)
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left hcos htr
  · rw [← h0_eq]
    refine intervalIntegral.integral_mono_on (by norm_num) hg_int hf_int (fun x _ ↦ ?_)
    have htr := trapezoid_nonneg δ x
    have hcos := Real.cos_le_one (2 * Real.pi * (k : ℝ) * x)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hcos htr

lemma abs_vHat_le_inv_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) {k : ℤ} (hk : k ≠ 0) :
    |vHat δ k| ≤ 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * δ) := by
  rw [vHat_eq_of_ne_zero hδ0 hδ hk]
  have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hden_pos : 0 < 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * δ := by positivity
  rw [abs_div, abs_of_pos hden_pos]
  have hnum : |Real.cos (4 * Real.pi * (k : ℝ) * δ) -
      Real.cos (8 * Real.pi * (k : ℝ) * δ)| ≤ 2 := by
    calc
      |Real.cos (4 * Real.pi * (k : ℝ) * δ) - Real.cos (8 * Real.pi * (k : ℝ) * δ)|
        ≤ |Real.cos (4 * Real.pi * (k : ℝ) * δ)| + |Real.cos (8 * Real.pi * (k : ℝ) * δ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  calc
    |Real.cos (4 * Real.pi * (k : ℝ) * δ) - Real.cos (8 * Real.pi * (k : ℝ) * δ)| /
        (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * δ)
      ≤ 2 / (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * δ) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
    _ = 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2 * δ) := by
        field_simp [ne_of_gt hpi_pos, ne_of_gt hk2_pos, ne_of_gt hδ0]
        ring

private lemma sum_Icc_even_int (L : ℕ) (g : ℤ → ℝ) (heven : ∀ k : ℤ, g (-k) = g k) :
    ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g k =
      g 0 + 2 * ∑ k ∈ Finset.range L, g ((k : ℤ) + 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    have hsub1 : (-(n : ℤ) - 1) ∉ insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp
      omega
    have hsub2 : ((n : ℤ) + 1) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp
    have hset : Finset.Icc (-(((n + 1 : ℕ) : ℤ))) (((n + 1 : ℕ) : ℤ)) =
        insert (-(n : ℤ) - 1) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext k
      simp only [Nat.cast_add, Nat.cast_one, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert hsub1, Finset.sum_insert hsub2, ih, Finset.sum_range_succ]
    have hneg_term : g (-(n : ℤ) - 1) = g ((n : ℤ) + 1) := by
      have : -(n : ℤ) - 1 = -((n : ℤ) + 1) := by ring
      rw [this, heven]
    rw [hneg_term]
    ring

lemma sum_abs_vHat_le_eight {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) :
    ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), |vHat δ k| ≤ 8 := by
  rw [sum_Icc_even_int L (fun k ↦ |vHat δ k|) (fun k ↦ by rw [vHat_neg])]
  let M : ℕ := ⌊1 / (2 * δ)⌋₊
  have h24_le : 24 ≤ 1 / (2 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hM_ge1 : 1 ≤ M := by
    have : 24 ≤ M := Nat.le_floor h24_le
    omega
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast hM_ge1
  have hM_le : (M : ℝ) ≤ 1 / (2 * δ) := Nat.floor_le (by positivity)
  have hM_gt : 1 / (3 * δ) < (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (2 * δ))
    change 1 / (2 * δ) < (M : ℝ) + 1 at hlt
    have hgap : 1 / (3 * δ) + 1 ≤ 1 / (2 * δ) := by
      have hsub : 1 / (2 * δ) - 1 / (3 * δ) = 1 / (6 * δ) := by
        field_simp [ne_of_gt hδ0]
        ring
      have h6 : 1 ≤ 1 / (6 * δ) := by
        rw [one_le_div (by positivity)]
        linarith
      linarith
    linarith
  let N : ℕ := max M L
  have hmono : ∑ k ∈ Finset.range L, |vHat δ ((k : ℤ) + 1)| ≤
      ∑ k ∈ Finset.range N, |vHat δ ((k : ℤ) + 1)| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right M L))
      (fun _ _ _ ↦ abs_nonneg _)
  have hsplit_N : N = M + (N - M) := (Nat.add_sub_of_le (le_max_left M L)).symm
  have hsum_N : ∑ k ∈ Finset.range N, |vHat δ ((k : ℤ) + 1)| =
      (∑ k ∈ Finset.range M, |vHat δ ((k : ℤ) + 1)|) +
      (∑ j ∈ Finset.range (N - M), |vHat δ (((M + j : ℕ) : ℤ) + 1)|) := by
    conv_lhs => rw [hsplit_N]
    rw [Finset.sum_range_add]
  have hhead : ∑ k ∈ Finset.range M, |vHat δ ((k : ℤ) + 1)| ≤ (M : ℝ) * (6 * δ) := by
    calc
      ∑ k ∈ Finset.range M, |vHat δ ((k : ℤ) + 1)|
        ≤ ∑ _ ∈ Finset.range M, (6 * δ) :=
          Finset.sum_le_sum (fun k _ ↦ abs_vHat_le_six_delta hδ0 hδ _)
      _ = (M : ℝ) * (6 * δ) := by simp
  have htail : ∑ j ∈ Finset.range (N - M), |vHat δ (((M + j : ℕ) : ℤ) + 1)| ≤
      1 / (2 * Real.pi ^ 2 * δ * (M : ℝ)) := by
    let K : ℕ := N - M
    let f : ℕ → ℝ := fun j ↦ 1 / ((M : ℝ) + (j : ℝ))
    have hterm : ∀ j ∈ Finset.range K,
        |vHat δ (((M + j : ℕ) : ℤ) + 1)| ≤
          (1 / (2 * Real.pi ^ 2 * δ)) * (f j - f (j + 1)) := by
      intro j _
      have hk_ne : (((M + j : ℕ) : ℤ) + 1) ≠ 0 := by omega
      have hb := abs_vHat_le_inv_sq hδ0 hδ hk_ne
      have hcast : ((((M + j : ℕ) : ℤ) + 1 : ℤ) : ℝ) = (M : ℝ) + (j : ℝ) + 1 := by
        push_cast; ring
      rw [hcast] at hb
      let a : ℝ := (M : ℝ) + (j : ℝ)
      have ha_pos : 0 < a := by dsimp [a]; positivity
      have ha1_pos : 0 < a + 1 := by positivity
      have hdiff : f j - f (j + 1) = 1 / (a * (a + 1)) := by
        dsimp [f, a]
        push_cast
        have h1 : (M : ℝ) + ((j : ℝ) + 1) = a + 1 := by dsimp [a]; ring
        rw [h1]
        field_simp [ne_of_gt ha_pos, ne_of_gt ha1_pos]
        ring
      have hsq_ge : a * (a + 1) ≤ (a + 1) ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by linarith only) ha1_pos.le
      have hinv_le : 1 / ((a + 1) ^ 2) ≤ 1 / (a * (a + 1)) :=
        one_div_le_one_div_of_le (by positivity) hsq_ge
      calc
        |vHat δ (((M + j : ℕ) : ℤ) + 1)|
          ≤ 1 / (2 * Real.pi ^ 2 * (a + 1) ^ 2 * δ) := hb
        _ = (1 / (2 * Real.pi ^ 2 * δ)) * (1 / ((a + 1) ^ 2)) := by
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt ha1_pos, ne_of_gt hδ0]
        _ ≤ (1 / (2 * Real.pi ^ 2 * δ)) * (1 / (a * (a + 1))) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (1 / (2 * Real.pi ^ 2 * δ)) * (f j - f (j + 1)) := by rw [hdiff]
    calc
      ∑ j ∈ Finset.range K, |vHat δ (((M + j : ℕ) : ℤ) + 1)|
        ≤ ∑ j ∈ Finset.range K, (1 / (2 * Real.pi ^ 2 * δ)) * (f j - f (j + 1)) :=
          Finset.sum_le_sum hterm
      _ = (1 / (2 * Real.pi ^ 2 * δ)) * ∑ j ∈ Finset.range K, (f j - f (j + 1)) := by
          rw [← Finset.mul_sum]
      _ = (1 / (2 * Real.pi ^ 2 * δ)) * (f 0 - f K) := by
          rw [Finset.sum_range_sub' f K]
      _ ≤ (1 / (2 * Real.pi ^ 2 * δ)) * f 0 := by
          have hfK_nn : 0 ≤ f K := by dsimp [f]; positivity
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / (2 * Real.pi ^ 2 * δ * (M : ℝ)) := by
          dsimp [f]
          simp only [Nat.cast_zero, add_zero]
          field_simp [ne_of_gt Real.pi_pos, ne_of_gt hδ0, ne_of_gt hM_pos]
  have h2M_delta : 2 * (M : ℝ) * δ ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * δ)).mp hM_le
    linarith
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2_gt9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith only [hpi_gt3, Real.pi_pos]
  have hdelta_M_gt : 1 / 3 < δ * (M : ℝ) := by
    have := (div_lt_iff₀ (by positivity : 0 < 3 * δ)).mp hM_gt
    linarith
  have hdenom_gt3 : 3 < Real.pi ^ 2 * δ * (M : ℝ) := by
    calc
      (3 : ℝ) = 9 * (1 / 3) := by norm_num
      _ < Real.pi ^ 2 * (δ * (M : ℝ)) :=
          mul_lt_mul'' hpi2_gt9 hdelta_M_gt (by norm_num) (by norm_num)
      _ = Real.pi ^ 2 * δ * (M : ℝ) := by ring
  have htail2 : 2 * (1 / (2 * Real.pi ^ 2 * δ * (M : ℝ))) < 1 / 3 := by
    have heq : 2 * (1 / (2 * Real.pi ^ 2 * δ * (M : ℝ))) =
        1 / (Real.pi ^ 2 * δ * (M : ℝ)) := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hδ0, ne_of_gt hM_pos]
    rw [heq]
    exact one_div_lt_one_div_of_lt (by norm_num) hdenom_gt3
  have hv0 : |vHat δ 0| = 6 * δ := by
    rw [vHat_zero hδ0 hδ, abs_of_pos (by positivity)]
  linarith

private lemma sum_off_diag_step (m : ℕ) (g : ℤ → ℝ) :
    (∑ j ∈ Finset.range m, g ((j : ℤ) - (m : ℤ))) + g 0 +
      (∑ j' ∈ Finset.range m, g ((m : ℤ) - (j' : ℤ))) =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), g k := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hsub1 : (-(n : ℤ) - 1) ∉ insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp
      omega
    have hsub2 : ((n : ℤ) + 1) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by simp
    have hset : Finset.Icc (-(((n + 1 : ℕ) : ℤ))) (((n + 1 : ℕ) : ℤ)) =
        insert (-(n : ℤ) - 1) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext k
      simp only [Nat.cast_add, Nat.cast_one, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert hsub1, Finset.sum_insert hsub2, ← ih]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hs1 : ∑ k ∈ Finset.range n, g ((((k + 1 : ℕ) : ℤ)) - (((n + 1 : ℕ) : ℤ))) =
        ∑ k ∈ Finset.range n, g ((k : ℤ) - (n : ℤ)) := by
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      push_cast; ring_nf
    have hs2 : ∑ k ∈ Finset.range n, g ((((n + 1 : ℕ) : ℤ)) - (((k + 1 : ℕ) : ℤ))) =
        ∑ k ∈ Finset.range n, g ((n : ℤ) - (k : ℤ)) := by
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      push_cast; ring_nf
    rw [hs1, hs2]
    push_cast
    have h0a : (0 : ℤ) - ((n : ℤ) + 1) = -(n : ℤ) - 1 := by ring
    have h0b : ((n : ℤ) + 1) - 0 = (n : ℤ) + 1 := by ring
    rw [h0a, h0b]
    ring

private lemma double_sum_sub_eq_Icc (L : ℕ) (g : ℤ → ℝ) :
    ∑ j ∈ Finset.range (L + 1), ∑ j' ∈ Finset.range (L + 1), g ((j : ℤ) - (j' : ℤ)) =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ((L : ℝ) + 1 - |(k : ℝ)|) * g k := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hinner : ∑ x ∈ Finset.range (n + 1),
        ∑ j' ∈ Finset.range (n + 2), g ((x : ℤ) - (j' : ℤ)) =
        (∑ x ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1), g ((x : ℤ) - (j' : ℤ))) +
        (∑ x ∈ Finset.range (n + 1), g ((x : ℤ) - (((n + 1 : ℕ) : ℤ)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      exact Finset.sum_range_succ (fun j' ↦ g ((x : ℤ) - (j' : ℤ))) (n + 1)
    have hlast : ∑ j' ∈ Finset.range (n + 2), g ((((n + 1 : ℕ) : ℤ)) - (j' : ℤ)) =
        (∑ j' ∈ Finset.range (n + 1), g ((((n + 1 : ℕ) : ℤ)) - (j' : ℤ))) + g 0 := by
      rw [Finset.sum_range_succ]
      simp
    rw [hinner, hlast, ih]
    have hstep := sum_off_diag_step (n + 1) g
    have hrhs : ∑ k ∈ Finset.Icc (-(((n + 1 : ℕ) : ℤ))) (((n + 1 : ℕ) : ℤ)),
        ((((n + 1 : ℕ) : ℝ)) + 1 - |(k : ℝ)|) * g k =
        (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((n : ℝ) + 1 - |(k : ℝ)|) * g k) +
        (∑ k ∈ Finset.Icc (-(((n + 1 : ℕ) : ℤ))) (((n + 1 : ℕ) : ℤ)), g k) := by
      have hsub1 : (-(n : ℤ) - 1) ∉ insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
        simp
        omega
      have hsub2 : ((n : ℤ) + 1) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by simp
      have hset : Finset.Icc (-(((n + 1 : ℕ) : ℤ))) (((n + 1 : ℕ) : ℤ)) =
          insert (-(n : ℤ) - 1) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext k
        simp only [Nat.cast_add, Nat.cast_one, Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert hsub1, Finset.sum_insert hsub2,
        Finset.sum_insert hsub1, Finset.sum_insert hsub2]
      have habs1 : |((-(n : ℤ) - 1 : ℤ) : ℝ)| = (n : ℝ) + 1 := by
        have h : ((-(n : ℤ) - 1 : ℤ) : ℝ) = -((n : ℝ) + 1) := by push_cast; ring
        rw [h, abs_neg, abs_of_pos (by positivity)]
      have habs2 : |(((n : ℤ) + 1 : ℤ) : ℝ)| = (n : ℝ) + 1 := by
        have h : (((n : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [h, abs_of_pos (by positivity)]
      have hmid : ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ((((n + 1 : ℕ) : ℝ)) + 1 - |(k : ℝ)|) * g k =
          (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ((n : ℝ) + 1 - |(k : ℝ)|) * g k) +
          (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        push_cast; ring
      rw [habs1, habs2, hmid]
      push_cast
      ring
    linarith

lemma fejerKernel_eq_norm_sq (L : ℕ) (s : ℝ) :
    fejerKernel L s =
      (1 / ((L : ℝ) + 1)) *
        ‖∑ j ∈ Finset.range (L + 1),
          Complex.exp (((2 * Real.pi * (j : ℝ) * s : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  let e : ℕ → ℂ := fun j ↦ Complex.exp (((2 * Real.pi * (j : ℝ) * s : ℝ) : ℂ) * Complex.I)
  have hnorm_sq : ‖∑ j ∈ Finset.range (L + 1), e j‖ ^ 2 =
      ((∑ j ∈ Finset.range (L + 1), e j) *
        starRingEnd ℂ (∑ j' ∈ Finset.range (L + 1), e j')).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
  have hprod : ((∑ j ∈ Finset.range (L + 1), e j) *
      starRingEnd ℂ (∑ j' ∈ Finset.range (L + 1), e j')).re =
      ∑ j ∈ Finset.range (L + 1), ∑ j' ∈ Finset.range (L + 1),
        Real.cos (2 * Real.pi * (((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) * s) := by
    rw [map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j' _ ↦ ?_)
    dsimp [e]
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (((2 * Real.pi * (j' : ℝ) * s : ℝ) : ℂ) * Complex.I) =
        ((-(2 * Real.pi * (j' : ℝ) * s) : ℝ) : ℂ) * Complex.I := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hconj, ← Complex.exp_add]
    have hadd : (((2 * Real.pi * (j : ℝ) * s : ℝ) : ℂ) * Complex.I +
        ((-(2 * Real.pi * (j' : ℝ) * s) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * (((j : ℤ) - (j' : ℤ) : ℤ) : ℝ) * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hadd, Complex.exp_ofReal_mul_I_re]
  change fejerKernel L s = (1 / ((L : ℝ) + 1)) * ‖∑ j ∈ Finset.range (L + 1), e j‖ ^ 2
  rw [hnorm_sq, hprod,
    double_sum_sub_eq_Icc L (fun k : ℤ ↦ Real.cos (2 * Real.pi * (k : ℝ) * s))]
  unfold fejerKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hL : (L : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hL]

lemma fejerKernel_nonneg (L : ℕ) (s : ℝ) : 0 ≤ fejerKernel L s := by
  rw [fejerKernel_eq_norm_sq]
  positivity

lemma fejerKernel_continuous (L : ℕ) : Continuous (fejerKernel L) := by
  unfold fejerKernel
  exact continuous_finsetSum _ (fun k _ ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

lemma integral_cos_int_unit (k : ℤ) :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * (k : ℝ) * s) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
    norm_num
  · let ω : ℝ := 2 * Real.pi * (k : ℝ)
    have hω_ne : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℝ := fun s ↦ Real.sin (ω * s) / ω
    have hdF : ∀ s ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ), HasDerivAt F (Real.cos (ω * s)) s := by
      intro s _
      exact hasDerivAt_sin_mul_div ω s hω_ne
    change ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.cos (ω * s) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    dsimp [F, ω]
    have harg1 : 2 * Real.pi * (k : ℝ) * (1 / 2 : ℝ) = (k : ℝ) * Real.pi := by ring
    have harg2 : 2 * Real.pi * (k : ℝ) * (-1 / 2 : ℝ) = -((k : ℝ) * Real.pi) := by ring
    rw [harg1, harg2, Real.sin_neg, Real.sin_int_mul_pi]
    simp

lemma fejerKernel_integral_one (L : ℕ) :
    ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerKernel L s = 1 := by
  unfold fejerKernel
  rw [intervalIntegral.integral_finsetSum (f := fun (k : ℤ) (s : ℝ) ↦
      (1 - |(k : ℝ)| / ((L : ℝ) + 1)) * Real.cos (2 * Real.pi * (k : ℝ) * s))
    (fun k _ ↦ (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  have hterm : ∀ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (1 - |(k : ℝ)| / ((L : ℝ) + 1)) * Real.cos (2 * Real.pi * (k : ℝ) * s) =
        if k = 0 then 1 else 0 := by
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_cos_int_unit]
    split_ifs with hk
    · subst hk; simp
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp

lemma fejerKernel_le_jordan (L : ℕ) {s : ℝ} (hs0 : s ≠ 0) (hs : |s| ≤ 1 / 2) :
    fejerKernel L s ≤ 1 / (4 * ((L : ℝ) + 1) * s ^ 2) := by
  rw [fejerKernel_eq_norm_sq]
  let z : ℂ := Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
  have hpow : ∀ j : ℕ,
      Complex.exp (((2 * Real.pi * (j : ℝ) * s : ℝ) : ℂ) * Complex.I) = z ^ j := by
    intro j
    dsimp [z]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast; ring
  have hsum_pow : ∑ j ∈ Finset.range (L + 1),
      Complex.exp (((2 * Real.pi * (j : ℝ) * s : ℝ) : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range (L + 1), z ^ j :=
    Finset.sum_congr rfl (fun j _ ↦ hpow j)
  rw [hsum_pow]
  have hden_eq : z - 1 =
      Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.sin (Real.pi * s) : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]
    have h2 : (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) =
        (((Real.pi * s : ℝ) : ℂ) * Complex.I) + (((Real.pi * s : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have h1 : (1 : ℂ) =
        Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(Real.pi * s) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      have : (((Real.pi * s : ℝ) : ℂ) * Complex.I +
          ((-(Real.pi * s) : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    rw [h2, Complex.exp_add]
    conv_lhs => rw [h1]
    rw [← mul_sub]
    congr 1
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hden_norm : ‖z - 1‖ = 2 * |Real.sin (Real.pi * s)| := by
    rw [hden_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Complex.norm_I, one_mul, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpis : |Real.pi * s| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc
      Real.pi * |s| ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hjordan : 2 * |s| ≤ |Real.sin (Real.pi * s)| := by
    have h := Real.mul_abs_le_abs_sin hpis
    rw [abs_mul, abs_of_pos Real.pi_pos] at h
    have hsim : 2 / Real.pi * (Real.pi * |s|) = 2 * |s| := by
      field_simp [Real.pi_ne_zero]
    rwa [hsim] at h
  have hs_abs_pos : 0 < |s| := abs_pos.mpr hs0
  have hden_lb : 4 * |s| ≤ ‖z - 1‖ := by linarith
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    rw [hz1, sub_self, norm_zero] at hden_lb
    linarith
  rw [geom_sum_eq hz_ne1, norm_div]
  have hnum_ub : ‖z ^ (L + 1) - 1‖ ≤ 2 := by
    calc
      ‖z ^ (L + 1) - 1‖ ≤ ‖z ^ (L + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, norm_one]
      _ = 2 := by norm_num
  have hquot_ub : ‖z ^ (L + 1) - 1‖ / ‖z - 1‖ ≤ 1 / (2 * |s|) := by
    calc
      ‖z ^ (L + 1) - 1‖ / ‖z - 1‖
        ≤ 2 / ‖z - 1‖ := div_le_div_of_nonneg_right hnum_ub (norm_nonneg _)
      _ ≤ 2 / (4 * |s|) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_lb
      _ = 1 / (2 * |s|) := by
          field_simp [ne_of_gt hs_abs_pos]
          ring
  have hsq_ub : (‖z ^ (L + 1) - 1‖ / ‖z - 1‖) ^ 2 ≤ (1 / (2 * |s|)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hquot_ub 2
  calc
    (1 / ((L : ℝ) + 1)) * (‖z ^ (L + 1) - 1‖ / ‖z - 1‖) ^ 2
      ≤ (1 / ((L : ℝ) + 1)) * (1 / (2 * |s|)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ub (by positivity)
    _ = 1 / (4 * ((L : ℝ) + 1) * s ^ 2) := by
        have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
        have hL_pos : 0 < (L : ℝ) + 1 := by positivity
        calc
          (1 / ((L : ℝ) + 1)) * (1 / (2 * |s|)) ^ 2
            = 1 / (4 * ((L : ℝ) + 1) * |s| ^ 2) := by
                field_simp [ne_of_gt hL_pos, ne_of_gt hs_abs_pos]
                ring
          _ = 1 / (4 * ((L : ℝ) + 1) * s ^ 2) := by rw [hs2]

private lemma odd_trapezoid_sin_integral_zero {δ : ℝ} (k : ℤ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), trapezoid δ x * Real.sin (2 * Real.pi * (k : ℝ) * x) = 0 := by
  let f : ℝ → ℝ := fun x ↦ trapezoid δ x * Real.sin (2 * Real.pi * (k : ℝ) * x)
  have hneg_f : ∀ x : ℝ, f (-x) = -f x := by
    intro x
    dsimp [f]
    rw [trapezoid_neg]
    have harg : 2 * Real.pi * (k : ℝ) * (-x) = -(2 * Real.pi * (k : ℝ) * x) := by ring
    rw [harg, Real.sin_neg, mul_neg]
  have hc := intervalIntegral.integral_comp_neg f (a := -1 / 2) (b := 1 / 2)
  simp only [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hc
  have hlhs : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (-x) =
      -∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x := by
    have hcongr : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (-x) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), -f x :=
      intervalIntegral.integral_congr (fun x _ ↦ hneg_f x)
    rw [hcongr, intervalIntegral.integral_neg]
  change ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x = 0
  linarith

lemma uSmooth_eq_cos_sum {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) (t : ℝ) :
    uSmooth δ L t =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), uCoeff δ L k * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
  unfold uSmooth fejerKernel
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun (k : ℤ) (s : ℝ) ↦
      trapezoid δ (t - s) * ((1 - |(k : ℝ)| / ((L : ℝ) + 1)) *
        Real.cos (2 * Real.pi * (k : ℝ) * s)))
    (fun k _ ↦ by
      have htr : Continuous (fun s : ℝ ↦ trapezoid δ (t - s)) :=
        (trapezoid_continuous hδ0 hδ).comp (continuous_const.sub continuous_id)
      have hcs : Continuous (fun s : ℝ ↦
          (1 - |(k : ℝ)| / ((L : ℝ) + 1)) * Real.cos (2 * Real.pi * (k : ℝ) * s)) :=
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      exact (htr.mul hcs).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hpull : (fun s : ℝ ↦
      trapezoid δ (t - s) * ((1 - |(k : ℝ)| / ((L : ℝ) + 1)) *
        Real.cos (2 * Real.pi * (k : ℝ) * s))) =
      fun s : ℝ ↦ (1 - |(k : ℝ)| / ((L : ℝ) + 1)) *
        (trapezoid δ (t - s) * Real.cos (2 * Real.pi * (k : ℝ) * (t - (t - s)))) := by
    funext s
    have harg : t - (t - s) = s := by ring
    rw [harg]
    ring
  rw [hpull, intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun x ↦ trapezoid δ x * Real.cos (2 * Real.pi * (k : ℝ) * (t - x))
  have hg_per : Function.Periodic g 1 := by
    intro x
    dsimp [g]
    rw [trapezoid_periodic δ x]
    congr 1
    have harg : 2 * Real.pi * (k : ℝ) * (t - (x + 1)) =
        2 * Real.pi * (k : ℝ) * (t - x) - (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_sub_int_mul_two_pi]
  change (1 - |(k : ℝ)| / ((L : ℝ) + 1)) *
      (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (t - s)) = _
  rw [intervalIntegral.integral_comp_sub_left g t]
  have hend1 : t - (-1 / 2 : ℝ) = (t - 1 / 2) + 1 := by ring
  have hend2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [hend1, hg_per.intervalIntegral_add_eq (t - 1 / 2) (-1 / 2), hend2]
  have hexpand : ∀ x : ℝ, g x =
      Real.cos (2 * Real.pi * (k : ℝ) * t) *
        (trapezoid δ x * Real.cos (2 * Real.pi * (k : ℝ) * x)) +
      Real.sin (2 * Real.pi * (k : ℝ) * t) *
        (trapezoid δ x * Real.sin (2 * Real.pi * (k : ℝ) * x)) := by
    intro x
    dsimp [g]
    have hsub : 2 * Real.pi * (k : ℝ) * (t - x) =
        2 * Real.pi * (k : ℝ) * t - 2 * Real.pi * (k : ℝ) * x := by ring
    rw [hsub, Real.cos_sub]
    ring
  simp_rw [hexpand]
  have hint_c : IntervalIntegrable
      (fun x ↦ Real.cos (2 * Real.pi * (k : ℝ) * t) *
        (trapezoid δ x * Real.cos (2 * Real.pi * (k : ℝ) * x)))
      MeasureTheory.volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul ((trapezoid_continuous hδ0 hδ).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint_s : IntervalIntegrable
      (fun x ↦ Real.sin (2 * Real.pi * (k : ℝ) * t) *
        (trapezoid δ x * Real.sin (2 * Real.pi * (k : ℝ) * x)))
      MeasureTheory.volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul ((trapezoid_continuous hδ0 hδ).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint_c hint_s,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    odd_trapezoid_sin_integral_zero, mul_zero, add_zero]
  unfold uCoeff vHat
  ring

lemma uCoeff_neg (δ : ℝ) (L : ℕ) (k : ℤ) : uCoeff δ L (-k) = uCoeff δ L k := by
  unfold uCoeff
  rw [vHat_neg]
  push_cast
  rw [abs_neg]

private lemma sum_Icc_odd_int_zero (L : ℕ) (g : ℤ → ℝ) (hodd : ∀ k : ℤ, g (-k) = -g k) :
    ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), g k = 0 := by
  have hg0 : g 0 = 0 := by
    have := hodd 0
    simp at this
    linarith
  induction L with
  | zero => simp [hg0]
  | succ n ih =>
    have hsub1 : (-(n : ℤ) - 1) ∉ insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp
      omega
    have hsub2 : ((n : ℤ) + 1) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by simp
    have hset : Finset.Icc (-(((n + 1 : ℕ) : ℤ))) (((n + 1 : ℕ) : ℤ)) =
        insert (-(n : ℤ) - 1) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext k
      simp only [Nat.cast_add, Nat.cast_one, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert hsub1, Finset.sum_insert hsub2, ih]
    have hneg_term : g (-(n : ℤ) - 1) = -g ((n : ℤ) + 1) := by
      have : -(n : ℤ) - 1 = -((n : ℤ) + 1) := by ring
      rw [this, hodd]
    linarith

lemma uSmooth_eq_exp_sum {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) (t : ℝ) :
    (uSmooth δ L t : ℂ) =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (uCoeff δ L k : ℂ) * Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.re_sum, uSmooth_eq_cos_sum hδ0 hδ L t]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  · rw [Complex.ofReal_im, Complex.im_sum]
    symm
    refine sum_Icc_odd_int_zero L _ (fun k ↦ ?_)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    rw [uCoeff_neg]
    push_cast
    have harg : 2 * Real.pi * -(k : ℝ) * t = -(2 * Real.pi * (k : ℝ) * t) := by ring
    rw [harg, Real.sin_neg, mul_neg]

lemma one_sub_uSmooth_eq_exp_sum {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) (t : ℝ) :
    ((1 - uSmooth δ L t : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (uTildeCoeff δ L k : ℂ) *
          Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, uSmooth_eq_exp_sum hδ0 hδ L t]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by simp
  have h1 : (1 : ℂ) =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (if k = 0 then (1 : ℂ) else 0) *
          Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    have hterm : ∀ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (if k = 0 then (1 : ℂ) else 0) *
          Complex.exp (((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I) =
        if k = 0 then (1 : ℂ) else 0 := by
      intro k _
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [Finset.sum_congr rfl hterm]
    simp [h0_mem]
  conv_lhs => rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  unfold uTildeCoeff
  split_ifs with hk
  · subst hk; push_cast; ring
  · push_cast; ring

lemma uSmooth_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) (t : ℝ) :
    0 ≤ uSmooth δ L t := by
  unfold uSmooth
  have hint : IntervalIntegrable
      (fun s ↦ trapezoid δ (t - s) * fejerKernel L s) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    (((trapezoid_continuous hδ0 hδ).comp (continuous_const.sub continuous_id)).mul
      (fejerKernel_continuous L)).intervalIntegrable _ _
  have h0 : (0 : ℝ) = ∫ _ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (0 : ℝ) := by simp
  rw [h0]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (continuous_const.intervalIntegrable _ _) hint (fun s _ ↦ ?_)
  exact mul_nonneg (trapezoid_nonneg δ (t - s)) (fejerKernel_nonneg L s)

lemma uSmooth_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) (t : ℝ) :
    uSmooth δ L t ≤ 1 := by
  unfold uSmooth
  have hint1 : IntervalIntegrable
      (fun s ↦ trapezoid δ (t - s) * fejerKernel L s) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    (((trapezoid_continuous hδ0 hδ).comp (continuous_const.sub continuous_id)).mul
      (fejerKernel_continuous L)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fejerKernel L) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    (fejerKernel_continuous L).intervalIntegrable _ _
  calc
    (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), trapezoid δ (t - s) * fejerKernel L s)
      ≤ ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerKernel L s := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 (fun s _ ↦ ?_)
        have htr := trapezoid_le_one δ (t - s)
        have hfk := fejerKernel_nonneg L s
        simpa only [one_mul] using mul_le_mul_of_nonneg_right htr hfk
    _ = 1 := fejerKernel_integral_one L

lemma uCoeff_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) :
    uCoeff δ L 0 = 6 * δ := by
  unfold uCoeff
  simp [vHat_zero hδ0 hδ]

lemma abs_uCoeff_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ)
    {k : ℤ} (hk : k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ)) :
    |uCoeff δ L k| ≤ 6 * δ := by
  rw [Finset.mem_Icc] at hk
  have habs_k : |(k : ℝ)| ≤ (L : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  have hw_nn : 0 ≤ 1 - |(k : ℝ)| / ((L : ℝ) + 1) := by
    have hdiv : |(k : ℝ)| / ((L : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hw_le1 : 1 - |(k : ℝ)| / ((L : ℝ) + 1) ≤ 1 := by
    have : 0 ≤ |(k : ℝ)| / ((L : ℝ) + 1) := by positivity
    linarith
  unfold uCoeff
  rw [abs_mul, abs_of_nonneg hw_nn]
  calc
    (1 - |(k : ℝ)| / ((L : ℝ) + 1)) * |vHat δ k|
      ≤ 1 * |vHat δ k| := mul_le_mul_of_nonneg_right hw_le1 (abs_nonneg _)
    _ = |vHat δ k| := one_mul _
    _ ≤ 6 * δ := abs_vHat_le_six_delta hδ0 hδ k

lemma sum_abs_uTildeCoeff_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ) :
    ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), |uTildeCoeff δ L k| ≤ 9 := by
  have hterm : ∀ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      |uTildeCoeff δ L k| ≤ (if k = 0 then (1 : ℝ) else 0) + |vHat δ k| := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have habs_k : |(k : ℝ)| ≤ (L : ℝ) := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    have hw_nn : 0 ≤ 1 - |(k : ℝ)| / ((L : ℝ) + 1) := by
      have hdiv : |(k : ℝ)| / ((L : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hw_le1 : 1 - |(k : ℝ)| / ((L : ℝ) + 1) ≤ 1 := by
      have : 0 ≤ |(k : ℝ)| / ((L : ℝ) + 1) := by positivity
      linarith
    unfold uTildeCoeff
    split_ifs with hk0
    · subst hk0
      rw [uCoeff_zero hδ0 hδ L, abs_of_nonneg (by linarith), vHat_zero hδ0 hδ,
        abs_of_pos (by positivity)]
      linarith
    · rw [abs_neg]
      unfold uCoeff
      rw [abs_mul, abs_of_nonneg hw_nn, zero_add]
      calc
        (1 - |(k : ℝ)| / ((L : ℝ) + 1)) * |vHat δ k|
          ≤ 1 * |vHat δ k| := mul_le_mul_of_nonneg_right hw_le1 (abs_nonneg _)
        _ = |vHat δ k| := one_mul _
  calc
    ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), |uTildeCoeff δ L k|
      ≤ ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ((if k = 0 then (1 : ℝ) else 0) + |vHat δ k|) :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), if k = 0 then (1 : ℝ) else 0) +
        (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), |vHat δ k|) :=
        Finset.sum_add_distrib
    _ ≤ 1 + 8 := by
        have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by simp
        have h1 : (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), if k = 0 then (1 : ℝ) else 0) = 1 := by
          simp [h0_mem]
        linarith [sum_abs_vHat_le_eight hδ0 hδ L]
    _ = 9 := by norm_num

lemma one_sub_uSmooth_le_on_strip {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 48) (L : ℕ)
    {t : ℝ} {m : ℤ} (ht : |t - (m : ℝ)| < δ) :
    1 - uSmooth δ L t ≤ 1 / (2 * ((L : ℝ) + 1) * δ) := by
  let t' : ℝ := t - (m : ℝ)
  have hu_eq : uSmooth δ L t = uSmooth δ L t' := by
    unfold uSmooth
    refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
    have hshift : t - s = (t' - s) + (m : ℝ) := by dsimp [t']; ring
    rw [hshift, trapezoid_add_int]
  rw [hu_eq]
  let g : ℝ → ℝ := fun s ↦ (1 - trapezoid δ (t' - s)) * fejerKernel L s
  have hg_cont : Continuous g :=
    (continuous_const.sub
      ((trapezoid_continuous hδ0 hδ).comp (continuous_const.sub continuous_id))).mul
      (fejerKernel_continuous L)
  have hlhs_eq : 1 - uSmooth δ L t' = ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g s := by
    unfold uSmooth
    have h1 := (fejerKernel_integral_one L).symm
    have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (a := -1 / 2) (b := 1 / 2)
      (f := fejerKernel L) (g := fun s ↦ trapezoid δ (t' - s) * fejerKernel L s)
      ((fejerKernel_continuous L).intervalIntegrable _ _)
      ((((trapezoid_continuous hδ0 hδ).comp (continuous_const.sub continuous_id)).mul
        (fejerKernel_continuous L)).intervalIntegrable _ _)
    calc
      1 - ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), trapezoid δ (t' - s) * fejerKernel L s
        = (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), fejerKernel L s) -
            (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), trapezoid δ (t' - s) * fejerKernel L s) := by
          rw [← h1]
      _ = ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
            (fejerKernel L s - trapezoid δ (t' - s) * fejerKernel L s) := hsub.symm
      _ = ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g s := by
          refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
          dsimp [g]; ring
  rw [hlhs_eq]
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) (-δ))
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) δ)
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2))
  rw [← hs2, ← hs1]
  have hmid : ∫ s in (-δ)..δ, g s = 0 := by
    have hcongr : ∫ s in (-δ)..δ, g s = ∫ _ in (-δ)..δ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
      rw [Set.uIcc_of_le (by linarith)] at hs
      have hs_abs : |s| ≤ δ := abs_le.mpr hs
      have hts_abs : |t' - s| < 2 * δ := by
        calc
          |t' - s| ≤ |t'| + |s| := abs_sub _ _
          _ < δ + δ := add_lt_add_of_lt_of_le ht hs_abs
          _ = 2 * δ := by ring
      rcases abs_lt.mp hts_abs with ⟨hts_lo, hts_hi⟩
      have hrho : |rho (t' - s)| < 2 * δ := by
        rw [rho_eq_self_of_mem (by linarith) (by linarith)]
        exact hts_abs
      have hdiv : |rho (t' - s)| / (2 * δ) < 1 := (div_lt_one (by positivity)).mpr hrho
      have htr : trapezoid δ (t' - s) = 1 := by
        unfold trapezoid
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      dsimp [g]
      rw [htr, sub_self, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright_int : ∫ s in δ..(1 / 2 : ℝ), 1 / (4 * ((L : ℝ) + 1) * s ^ 2) =
      (1 / δ - 2) / (4 * ((L : ℝ) + 1)) := by
    let F : ℝ → ℝ := fun s ↦ (-1 / (4 * ((L : ℝ) + 1))) * s⁻¹
    have hL_pos : 0 < (L : ℝ) + 1 := by positivity
    have hdF : ∀ s ∈ Set.uIcc δ (1 / 2 : ℝ),
        HasDerivAt F (1 / (4 * ((L : ℝ) + 1) * s ^ 2)) s := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
      dsimp [F]
      convert (hasDerivAt_inv (ne_of_gt hs_pos)).const_mul (-1 / (4 * ((L : ℝ) + 1))) using 1
      field_simp [ne_of_gt hL_pos, ne_of_gt hs_pos]
    have hint_inv : IntervalIntegrable
        (fun s ↦ 1 / (4 * ((L : ℝ) + 1) * s ^ 2)) MeasureTheory.volume δ (1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
      exact (continuousAt_const.div
        (continuousAt_const.mul (continuousAt_id.pow 2)) (by dsimp; positivity)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint_inv]
    dsimp [F]
    field_simp [ne_of_gt hL_pos, ne_of_gt hδ0]
    ring
  have hright : ∫ s in δ..(1 / 2 : ℝ), g s ≤ (1 / δ - 2) / (4 * ((L : ℝ) + 1)) := by
    rw [← hright_int]
    have hint_inv : IntervalIntegrable
        (fun s ↦ 1 / (4 * ((L : ℝ) + 1) * s ^ 2)) MeasureTheory.volume δ (1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
      exact (continuousAt_const.div
        (continuousAt_const.mul (continuousAt_id.pow 2)) (by dsimp; positivity)).continuousWithinAt
    refine intervalIntegral.integral_mono_on (by linarith)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2)) hint_inv (fun s hs ↦ ?_)
    dsimp [g]
    have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
    have hs_abs : |s| ≤ 1 / 2 := by rw [abs_of_pos hs_pos]; exact hs.2
    have h1_sub : 1 - trapezoid δ (t' - s) ≤ 1 := by linarith [trapezoid_nonneg δ (t' - s)]
    have hfk_nn := fejerKernel_nonneg L s
    calc
      (1 - trapezoid δ (t' - s)) * fejerKernel L s
        ≤ 1 * fejerKernel L s := mul_le_mul_of_nonneg_right h1_sub hfk_nn
      _ = fejerKernel L s := one_mul _
      _ ≤ 1 / (4 * ((L : ℝ) + 1) * s ^ 2) := fejerKernel_le_jordan L (ne_of_gt hs_pos) hs_abs
  have hleft : ∫ s in (-1 / 2 : ℝ)..(-δ), g s ≤ (1 / δ - 2) / (4 * ((L : ℝ) + 1)) := by
    have hc := intervalIntegral.integral_comp_neg g (a := δ) (b := 1 / 2)
    simp only [show -(1 / 2 : ℝ) = -1 / 2 by ring] at hc
    rw [← hc, ← hright_int]
    have hint_neg : IntervalIntegrable (fun s ↦ g (-s)) MeasureTheory.volume δ (1 / 2) :=
      (hg_cont.comp continuous_neg).intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2)
    have hint_inv : IntervalIntegrable
        (fun s ↦ 1 / (4 * ((L : ℝ) + 1) * s ^ 2)) MeasureTheory.volume δ (1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
      exact (continuousAt_const.div
        (continuousAt_const.mul (continuousAt_id.pow 2)) (by dsimp; positivity)).continuousWithinAt
    refine intervalIntegral.integral_mono_on (by linarith) hint_neg hint_inv (fun s hs ↦ ?_)
    have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
    have hns_ne : -s ≠ 0 := neg_ne_zero.mpr (ne_of_gt hs_pos)
    have hns_abs : |-s| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos hs_pos]; exact hs.2
    have h1_sub : 1 - trapezoid δ (t' - (-s)) ≤ 1 := by linarith [trapezoid_nonneg δ (t' - (-s))]
    have hfk_nn := fejerKernel_nonneg L (-s)
    calc
      g (-s) = (1 - trapezoid δ (t' - (-s))) * fejerKernel L (-s) := rfl
      _ ≤ 1 * fejerKernel L (-s) := mul_le_mul_of_nonneg_right h1_sub hfk_nn
      _ = fejerKernel L (-s) := one_mul _
      _ ≤ 1 / (4 * ((L : ℝ) + 1) * (-s) ^ 2) := fejerKernel_le_jordan L hns_ne hns_abs
      _ = 1 / (4 * ((L : ℝ) + 1) * s ^ 2) := by rw [neg_sq]
  have hsum_ub : (1 / δ - 2) / (4 * ((L : ℝ) + 1)) + 0 + (1 / δ - 2) / (4 * ((L : ℝ) + 1)) ≤
      1 / (2 * ((L : ℝ) + 1) * δ) := by
    have hL_pos : 0 < (L : ℝ) + 1 := by positivity
    have heq : (1 / δ - 2) / (4 * ((L : ℝ) + 1)) + 0 + (1 / δ - 2) / (4 * ((L : ℝ) + 1)) =
        1 / (2 * ((L : ℝ) + 1) * δ) - 1 / ((L : ℝ) + 1) := by
      field_simp [ne_of_gt hL_pos, ne_of_gt hδ0]
      ring
    have hpos_inv : 0 < 1 / ((L : ℝ) + 1) := by positivity
    linarith
  linarith

end Li2611

end
