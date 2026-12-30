/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.GaussianComparison.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The expected maximum of independent Gaussians

For `n` independent standard Gaussians `g₁, …, gₙ`, `E maxᵢ gᵢ ≥ √(log n) / 4`
(`ProbabilityTheory.sqrt_log_card_div_four_le_integral_sup'`).

**Proof.** For `u ≥ 0`, `P(g > u) ≥ ∫_u^{u+1} φ ≥ φ(u + 1) ≥ e^{-u²} / (e √(2π))`.
For `n ≥ 13` and `u = √(log n) / 2`, `n φ(u + 1) ≥ n^{3/4} / (e √(2π)) ≥ 1`, so by independence
`P(max ≥ u) ≥ 1 - e^{-1} ≥ 5/8`; the negative part is at most `E |gₙ| P(g < 0)^{n-1} ≤ 1/16`,
since `max < 0` forces every `gᵢ < 0`. Hence `E max ≥ (5/16 - 1/16) √(log n)`. For
`2 ≤ n ≤ 12`, `max(x, y) ≥ y⁺ + x 1{y < 0}` and independence give
`E max ≥ E max(g₁, g₂) ≥ E g₂⁺ = 1/√(2π) ≥ √(log 12) / 4`, and for `n = 1` both sides vanish.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Finset Real

variable {κ : Type*} [Fintype κ]

/-! ### Integrals against `N(0, 1)^κ` -/

private theorem integrable_sup'_id [Nonempty κ] :
    Integrable (fun g : κ → ℝ ↦ univ.sup' univ_nonempty g) (gaussianPi κ) := by
  classical simpa using integrable_sup' univ univ_nonempty 0 fun i : κ ↦ Pi.single i 1

private theorem integrable_id' : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
  memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := 1) 1)

/-- Integrals of products of functions of distinct coordinates factor. -/
private theorem integral_prod_eval (f : κ → ℝ → ℝ) :
    ∫ g, ∏ i, f i (g i) ∂gaussianPi κ = ∏ i, ∫ x, f i x ∂gaussianReal 0 1 :=
  integral_fintype_prod_eq_prod (μ := fun _ ↦ gaussianReal 0 1) f

/-- `P(maxᵢ gᵢ < u) = P(g < u)^|κ|`. -/
private theorem measureReal_sup'_lt [Nonempty κ] (u : ℝ) :
    (gaussianPi κ).real {g | univ.sup' univ_nonempty g < u} =
      (gaussianReal 0 1).real (Set.Iio u) ^ Fintype.card κ := by
  have h : {g : κ → ℝ | univ.sup' univ_nonempty g < u} = Set.univ.pi fun _ ↦ Set.Iio u := by
    ext g
    simp [Finset.sup'_lt_iff]
  rw [h, measureReal_def, gaussianPi, Measure.pi_pi, ENNReal.toReal_prod, prod_const, card_univ,
    measureReal_def]

/-! ### One-dimensional facts -/

/-- **The Gaussian tail**: `P(g > u) ≥ φ(u + 1)` for `u ≥ 0`. -/
private theorem gaussianPDFReal_le_measureReal_Ioi {u : ℝ} (hu : 0 ≤ u) :
    gaussianPDFReal 0 1 (u + 1) ≤ (gaussianReal 0 1).real (Set.Ioi u) := by
  have h : ENNReal.ofReal (gaussianPDFReal 0 1 (u + 1)) ≤ gaussianReal 0 1 (Set.Ioi u) := by
    calc ENNReal.ofReal (gaussianPDFReal 0 1 (u + 1))
        = ∫⁻ _ in Set.Ioc u (u + 1), ENNReal.ofReal (gaussianPDFReal 0 1 (u + 1)) := by
          simp
      _ ≤ ∫⁻ x in Set.Ioc u (u + 1), gaussianPDF 0 1 x := by
          refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
          rw [gaussianPDF]
          exact ENNReal.ofReal_le_ofReal (TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
            (Set.mem_Ici.2 (by linarith [hx.1])) (Set.mem_Ici.2 (by linarith [hx.1])) hx.2)
      _ = gaussianReal 0 1 (Set.Ioc u (u + 1)) := (gaussianReal_apply 0 one_ne_zero _).symm
      _ ≤ gaussianReal 0 1 (Set.Ioi u) := measure_mono Set.Ioc_subset_Ioi_self
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h

/-- `P(g < u) ≤ 1 - φ(u + 1)` for `u ≥ 0`. -/
private theorem measureReal_Iio_le {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Set.Iio u) ≤ 1 - gaussianPDFReal 0 1 (u + 1) := by
  rw [← Set.compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
  linarith [gaussianPDFReal_le_measureReal_Ioi hu,
    measureReal_mono (μ := gaussianReal 0 1) (Set.Ioi_subset_Ici_self (a := u))]

/-- `E g⁺ = 1 / √(2π)`. -/
private theorem integral_max_zero : ∫ x, max x 0 ∂gaussianReal 0 1 = √(2 / π) / 2 := by
  have h : ∀ x : ℝ, max x 0 = (|x| + x) / 2 := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_right hx, abs_of_nonpos hx]
      ring
  simp_rw [h]
  rw [integral_div, integral_add integrable_id'.abs integrable_id',
    TauCeti.Probability.integral_abs_gaussianReal, integral_id_gaussianReal]
  norm_num

/-! ### Two coordinates: `E max(g_a, g_b) ≥ E (g_b)⁺` -/

/-- For `a ≠ b`, `E maxᵢ gᵢ ≥ E max(g_a, g_b) ≥ E (g_b)⁺ = 1 / √(2π)`, by
`max(x, y) ≥ y⁺ + x 1{y < 0}` and `E[g_a 1{g_b < 0}] = E g_a P(g_b < 0) = 0`. -/
private theorem sqrt_two_div_pi_div_two_le [Nonempty κ] {a b : κ} (hab : a ≠ b) :
    √(2 / π) / 2 ≤ ∫ g, univ.sup' univ_nonempty g ∂gaussianPi κ := by
  classical
  let f : κ → ℝ → ℝ := fun i ↦
    if i = a then fun x ↦ x else if i = b then (Set.Iio 0).indicator 1 else fun _ ↦ 1
  have hf : ∀ g : κ → ℝ, ∏ i, f i (g i) = g a * (Set.Iio 0).indicator 1 (g b) := fun g ↦ by
    rw [prod_eq_mul a b hab (fun c _ hc ↦ by simp [f, hc.1, hc.2]) (by simp) (by simp)]
    simp [f, hab.symm]
  have hfi : ∀ i, Integrable (f i) (gaussianReal 0 1) := fun i ↦ by
    by_cases ha : i = a
    · simpa [f, ha] using integrable_id'
    by_cases hb : i = b
    · subst hb
      simp only [f, ha, ↓reduceIte]
      exact (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    · simp [f, ha, hb]
  have hprod : ∫ g, ∏ i, f i (g i) ∂gaussianPi κ = 0 := by
    rw [integral_prod_eval, prod_eq_zero (mem_univ a)]
    simp [f, integral_id_gaussianReal]
  have hmax : ∫ g : κ → ℝ, max (g b) 0 ∂gaussianPi κ = √(2 / π) / 2 := by
    rw [← integral_max_zero]
    exact integral_comp_eval (μ := fun _ : κ ↦ gaussianReal 0 1) (i := b)
      (continuous_id.max continuous_const).aestronglyMeasurable
  have hpt : ∀ g : κ → ℝ, max (g b) 0 + ∏ i, f i (g i) ≤ univ.sup' univ_nonempty g := fun g ↦ by
    rw [hf]
    by_cases hg : g b < 0
    · rw [Set.indicator_of_mem hg, Pi.one_apply, mul_one, max_eq_right hg.le, zero_add]
      exact le_sup' g (mem_univ a)
    · rw [Set.indicator_of_notMem hg, mul_zero, add_zero, max_eq_left (not_lt.1 hg)]
      exact le_sup' g (mem_univ b)
  have hmi : Integrable (fun g : κ → ℝ ↦ max (g b) 0) (gaussianPi κ) :=
    (integrable_eval_gaussianPi b).pos_part
  have hpi : Integrable (fun g : κ → ℝ ↦ ∏ i, f i (g i)) (gaussianPi κ) :=
    Integrable.fintype_prod hfi
  calc √(2 / π) / 2 = ∫ g, max (g b) 0 + ∏ i, f i (g i) ∂gaussianPi κ := by
        rw [integral_add hmi hpi, hmax, hprod, add_zero]
    _ ≤ _ := integral_mono (hmi.add hpi) integrable_sup'_id hpt

/-! ### Many coordinates -/

/-- `E (maxᵢ gᵢ)⁻ ≤ E |g| P(g < 0)^{|κ| - 1}`, since `max < 0` forces every `gᵢ < 0`. -/
private theorem integral_max_neg_sup'_le [Nonempty κ] :
    ∫ g, max (-univ.sup' univ_nonempty g) 0 ∂gaussianPi κ ≤
      √(2 / π) * (gaussianReal 0 1).real (Set.Iio 0) ^ (Fintype.card κ - 1) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty κ›
  let f : κ → ℝ → ℝ := fun i ↦ if i = a then fun x ↦ |x| else (Set.Iio 0).indicator 1
  have hfi : ∀ i, Integrable (f i) (gaussianReal 0 1) := fun i ↦ by
    by_cases ha : i = a
    · simpa [f, ha] using integrable_id'.abs
    · simp only [f, ha, ↓reduceIte]
      exact (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hf0 : ∀ i x, 0 ≤ f i x := fun i x ↦ by
    by_cases ha : i = a
    · simp [f, ha]
    · simp only [f, ha, ↓reduceIte]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hpt : ∀ g : κ → ℝ, max (-univ.sup' univ_nonempty g) 0 ≤ ∏ i, f i (g i) := fun g ↦ by
    by_cases hg : univ.sup' univ_nonempty g < 0
    · have hneg : ∀ i, g i < 0 := fun i ↦ (Finset.sup'_lt_iff _).1 hg i (mem_univ i)
      rw [prod_eq_single a (fun i _ hi ↦ by simp [f, hi, hneg i]) (by simp),
        max_eq_left (by linarith)]
      simp only [f, ↓reduceIte, abs_of_neg (hneg a)]
      exact neg_le_neg (le_sup' g (mem_univ a))
    · rw [max_eq_right (by linarith [not_lt.1 hg])]
      exact prod_nonneg fun i _ ↦ hf0 i _
  calc _ ≤ ∫ g, ∏ i, f i (g i) ∂gaussianPi κ :=
        integral_mono integrable_sup'_id.neg.pos_part (Integrable.fintype_prod hfi) hpt
    _ = _ := by
        rw [integral_prod_eval, ← mul_prod_erase univ _ (mem_univ a)]
        congr 1
        · simp [f, TauCeti.Probability.integral_abs_gaussianReal]
        · rw [prod_congr rfl fun i hi ↦ ?_, prod_const, card_erase_of_mem (mem_univ a),
            card_univ]
          simp [f, ne_of_mem_erase hi, integral_indicator_one measurableSet_Iio]

/-- At `u = √(log n) / 2`, `n φ(u + 1) ≥ 1` for `n ≥ 13`: `(u + 1)² / 2 ≤ u² + 1` and
`n³ ≥ 4π² e⁴`. -/
private theorem one_le_mul_gaussianPDFReal {n : ℝ} (hn : 13 ≤ n) :
    1 ≤ n * gaussianPDFReal 0 1 (√(Real.log n) / 2 + 1) := by
  set L := Real.log n
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hu : (√L / 2) ^ 2 = L / 4 := by
    rw [div_pow, Real.sq_sqrt hL]
    norm_num
  have hn' : n = exp L := (Real.exp_log (by linarith)).symm
  have h1 : exp (-(L / 4 + 1)) ≤ exp (-((√L / 2 + 1) ^ 2 / 2)) := by
    rw [exp_le_exp]
    nlinarith [sq_nonneg (√L / 2 - 1)]
  have h2 : √(2 * π) ≤ exp (3 * L / 4 - 1) := by
    rw [← pow_le_pow_iff_left₀ (sqrt_nonneg _) (exp_pos _).le four_ne_zero]
    have e4 : exp (3 * L / 4 - 1) ^ 4 = n ^ 3 / exp 1 ^ 4 := by
      rw [← exp_natCast_mul, hn', ← exp_natCast_mul, ← exp_natCast_mul, ← exp_sub]
      congr 1
      push_cast
      ring
    have s4 : √(2 * π) ^ 4 = (2 * π) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (by positivity)]
    rw [e4, s4, le_div_iff₀ (by positivity)]
    have he : exp 1 ^ 4 < 2.7182818286 ^ 4 :=
      pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le four_ne_zero
    have hp : π ^ 2 < 3.15 ^ 2 := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le two_ne_zero
    have hpe := mul_lt_mul'' hp he (by positivity) (by positivity)
    have hn3 : (13 : ℝ) ^ 3 ≤ n ^ 3 := pow_le_pow_left₀ (by norm_num) hn 3
    nlinarith
  calc 1 ≤ exp (3 * L / 4 - 1) / √(2 * π) := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact h2
    _ = n * ((√(2 * π))⁻¹ * exp (-(L / 4 + 1))) := by
        rw [hn', mul_left_comm, ← exp_add, div_eq_inv_mul]
        congr 2
        ring
    _ ≤ n * gaussianPDFReal 0 1 (√L / 2 + 1) := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        gcongr

/-- `P(g < 0)^{n - 1} ≤ 1/16` for `n ≥ 13`, from `P(g < 0) ≤ 1 - φ(1) ≤ 19/25`. -/
private theorem measureReal_Iio_zero_pow_le {n : ℕ} (hn : 13 ≤ n) :
    (gaussianReal 0 1).real (Set.Iio 0) ^ (n - 1) ≤ 1 / 16 := by
  have he : exp (1 / 2) < 33 / 20 := by
    rw [← pow_lt_pow_iff_left₀ (exp_pos _).le (by norm_num) two_ne_zero, ← exp_natCast_mul]
    norm_num
    linarith [exp_one_lt_d9]
  have hs : √(2 * π) < 251 / 100 := by
    rw [sqrt_lt' (by norm_num)]
    nlinarith [pi_lt_d2]
  have hse := mul_le_mul hs.le he.le (exp_pos _).le (by norm_num)
  have hφ : 6 / 25 ≤ gaussianPDFReal 0 1 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← div_eq_inv_mul,
      le_div_iff₀ (by positivity), show -((1 : ℝ) ^ 2 / 2) = -(1 / 2) by norm_num, exp_neg,
      ← one_div, le_div_iff₀ (exp_pos _)]
    nlinarith
  have hc := measureReal_Iio_le (u := 0) le_rfl
  rw [zero_add] at hc
  calc _ ≤ (19 / 25 : ℝ) ^ (n - 1) := pow_le_pow_left₀ measureReal_nonneg (by linarith) _
    _ ≤ (19 / 25 : ℝ) ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ 1 / 16 := by norm_num

/-- **The case `|κ| ≥ 13`**: with `u = √(log n) / 2`, `E max ≥ u P(max ≥ u) - E max⁻`, where
`P(max ≥ u) ≥ 1 - (1 - φ(u + 1))ⁿ ≥ 1 - e⁻¹ ≥ 5/8` and `E max⁻ ≤ 1/16`. -/
private theorem large_case [Nonempty κ] (hn : 13 ≤ Fintype.card κ) :
    √(Real.log (Fintype.card κ)) / 4 ≤ ∫ g, univ.sup' univ_nonempty g ∂gaussianPi κ := by
  set n := Fintype.card κ
  set L := √(Real.log n)
  set p := gaussianPDFReal 0 1 (L / 2 + 1)
  set M : (κ → ℝ) → ℝ := fun g ↦ univ.sup' univ_nonempty g with hM
  have hMi : Integrable M (gaussianPi κ) := integrable_sup'_id
  have hn' : (13 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    have : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [exp_one_lt_d9]
    rw [show (1 : ℝ) = √1 from sqrt_one.symm]
    exact sqrt_le_sqrt this
  have hu : 0 ≤ L / 2 := by positivity
  have hMc : Continuous M := Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i
  have hset : MeasurableSet {g | L / 2 ≤ M g} := measurableSet_le measurable_const hMc.measurable
  have hpt : ∀ g, L / 2 * {g | L / 2 ≤ M g}.indicator 1 g - max (-M g) 0 ≤ M g := fun g ↦ by
    by_cases hg : L / 2 ≤ M g
    · rw [Set.indicator_of_mem hg, Pi.one_apply, mul_one, max_eq_right (by linarith)]
      linarith
    · rw [Set.indicator_of_notMem hg, mul_zero, zero_sub, neg_le]
      exact le_max_left _ _
  have hind : Integrable (fun g ↦ L / 2 * {g | L / 2 ≤ M g}.indicator 1 g) (gaussianPi κ) :=
    ((integrable_const (1 : ℝ)).indicator hset).const_mul _
  have hneg : Integrable (fun g ↦ max (-M g) 0) (gaussianPi κ) := hMi.neg.pos_part
  have h1 : ∫ g, (L / 2 * {g | L / 2 ≤ M g}.indicator 1 g - max (-M g) 0) ∂gaussianPi κ ≤
      ∫ g, M g ∂gaussianPi κ :=
    integral_mono (hind.sub hneg) hMi hpt
  rw [integral_sub hind hneg, integral_const_mul, integral_indicator_one hset] at h1
  -- `P(M ≥ u) ≥ 1 - (1 - p)ⁿ`
  have h2 : 1 - (1 - p) ^ n ≤ (gaussianPi κ).real {g | L / 2 ≤ M g} := by
    have hc : {g | L / 2 ≤ M g} = {g | M g < L / 2}ᶜ := by
      ext g
      simp
    rw [hc, measureReal_compl (measurableSet_lt hMc.measurable measurable_const), probReal_univ,
      hM, measureReal_sup'_lt]
    have := measureReal_Iio_le hu
    gcongr
  -- `(1 - p)ⁿ ≤ e^{-n p} ≤ e⁻¹ ≤ 3/8`
  have h3 : (1 - p) ^ n ≤ 3 / 8 := by
    have hp0 : 0 ≤ 1 - p := measureReal_nonneg.trans (measureReal_Iio_le hu)
    calc (1 - p) ^ n ≤ exp (-p) ^ n := pow_le_pow_left₀ hp0 (one_sub_le_exp_neg p) _
      _ = exp (-(n * p)) := by rw [← exp_natCast_mul, mul_neg]
      _ ≤ exp (-1) := exp_le_exp.2 (neg_le_neg (one_le_mul_gaussianPDFReal hn'))
      _ ≤ 3 / 8 := by
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        linarith [exp_one_gt_d9]
  -- `E M⁻ ≤ 1/16`
  have h4 : ∫ g, max (-M g) 0 ∂gaussianPi κ ≤ 1 / 16 := by
    have hs : √(2 / π) ≤ 1 := by
      rw [sqrt_le_one, div_le_one pi_pos]
      linarith [pi_gt_three]
    calc _ ≤ _ := integral_max_neg_sup'_le
      _ ≤ 1 * (1 / 16) := by
        gcongr
        exact measureReal_Iio_zero_pow_le hn
      _ = 1 / 16 := one_mul _
  have h5 := mul_le_mul_of_nonneg_left (show 5 / 8 ≤ (gaussianPi κ).real {g | L / 2 ≤ M g} by
    linarith) hu
  linarith

/-- **The expected maximum of independent standard Gaussians**:
`E max_{i ∈ κ} gᵢ ≥ √(log |κ|) / 4` for `g ~ N(0, 1)^κ`. -/
theorem sqrt_log_card_div_four_le_integral_sup' {κ : Type*} [Fintype κ] [Nonempty κ] :
    √(Real.log (Fintype.card κ)) / 4 ≤ ∫ g, univ.sup' univ_nonempty g ∂gaussianPi κ := by
  rcases le_or_gt 13 (Fintype.card κ) with h13 | h13
  · exact large_case h13
  rcases le_or_gt 2 (Fintype.card κ) with h2 | h2
  · -- `2 ≤ |κ| ≤ 12`: `√(log 12) / 4 ≤ 1 / √(2π)`, since `log 12 ≤ 5/2 ≤ 8/π`.
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h2
    refine le_trans ?_ (sqrt_two_div_pi_div_two_le hab)
    have hlog : Real.log (Fintype.card κ) ≤ 8 / π := by
      have h12 : (Fintype.card κ : ℝ) ≤ 12 := by exact_mod_cast (by omega : Fintype.card κ ≤ 12)
      have he : (2.7182818283 : ℝ) ^ 5 ≤ exp 1 ^ 5 :=
        pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5
      have h5 : (Fintype.card κ : ℝ) ≤ exp (5 / 2) := by
        refine h12.trans ?_
        rw [← pow_le_pow_iff_left₀ (by norm_num) (exp_pos _).le two_ne_zero, ← exp_natCast_mul]
        rw [← exp_natCast_mul] at he
        norm_num at he ⊢
        linarith
      refine ((Real.log_le_iff_le_exp (by positivity)).2 h5).trans ?_
      rw [le_div_iff₀ pi_pos]
      linarith [pi_lt_d2]
    calc √(Real.log (Fintype.card κ)) / 4 ≤ √(8 / π) / 4 := by gcongr
      _ = √(2 / π) / 2 := by
        rw [show 8 / π = 2 ^ 2 * (2 / π) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
        ring
  · -- `|κ| = 1`: both sides vanish.
    have h1 : Fintype.card κ = 1 := by
      have := Fintype.card_pos (α := κ)
      omega
    rw [h1, Nat.cast_one, Real.log_one, Real.sqrt_zero, zero_div]
    obtain ⟨a⟩ := ‹Nonempty κ›
    rw [← integral_eval_gaussianPi a]
    exact integral_mono (integrable_eval_gaussianPi a) integrable_sup'_id fun g ↦
      le_sup' g (mem_univ a)

end ProbabilityTheory
