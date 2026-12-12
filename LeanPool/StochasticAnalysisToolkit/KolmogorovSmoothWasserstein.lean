/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Kolmogorov distance versus smooth Wasserstein distances

`MeasureTheory.abs_measureReal_Iio_sub_le_sqrt` bounds the Kolmogorov distance to a target with
density bounded by `C` by `√(2 C d_W)`, where `d_W` is the supremum over `1`-Lipschitz test
functions. Here the test functions are the class `smoothClass k` of `C^k` functions whose
derivatives of order `0, …, k` are bounded by `1`, the class of the smooth Wasserstein distance
`d_{W_k}` used in Stein's method, and the bound becomes `(C + K_k) d_{W_k} ^ (1 / (k + 1))`.

## Main results

* `MeasureTheory.smoothClass k`: the `C^k` functions `h` with `|h^{(j)}| ≤ 1` for every `j ≤ k`.
* `MeasureTheory.smoothTransitionBound k`: a bound `≥ 1` on the first `k` derivatives of
  Mathlib's `Real.smoothTransition`.
* `MeasureTheory.abs_measureReal_Iio_sub_le_smooth`: if `μ` has a density bounded by `C` and
  `|∫ h dν - ∫ h dμ| ≤ δ` on `smoothClass k`, then for `0 < ε ≤ 1`,
  `|ν(-∞, t) - μ(-∞, t)| ≤ C ε + K_k δ / ε ^ k`.
* `MeasureTheory.abs_measureReal_Iio_sub_le_rpow`: optimising in `ε`, for `0 ≤ δ ≤ 1` the bound
  is `(C + K_k) δ ^ (1 / (k + 1))`.

The proof smooths the indicator of `(-∞, t)` by `x ↦ smoothTransition ((a - x) / ε)`, whose
`j`-th derivative is `ε ^ (-j)` times a derivative of `smoothTransition`.

Gaunt and Li prove the same exponent `1 / (k + 1)` with explicit constants, for a larger class of
test functions; here the constant `K_k` comes from `Real.smoothTransition` and is not explicit.

## References

* R. E. Gaunt and S. Li, *Bounding Kolmogorov distances through Wasserstein and related integral
  probability metrics*, J. Math. Anal. Appl. 522 (2023) 126985, doi:10.1016/j.jmaa.2022.126985,
  Proposition 2.1.
* N. Ross, *Fundamentals of Stein's method*, Probab. Surv. 8 (2011) 210–293,
  doi:10.1214/11-PS182.
-/
@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace MeasureTheory

/-- The test functions of the smooth Wasserstein distance `d_{W_k}`: `C^k` functions whose
derivatives of order `0, …, k` are bounded by `1`. -/
def smoothClass (k : ℕ) : Set (ℝ → ℝ) :=
  {h | ContDiff ℝ k h ∧ ∀ j ≤ k, ∀ x, |iteratedDeriv j h x| ≤ 1}

/-- Each derivative of `smoothTransition` is bounded: it vanishes off `[0, 1]`, except the
`0`-th one, which is `1` on `[1, ∞)`. -/
theorem exists_bound_iteratedDeriv_smoothTransition (j : ℕ) :
    ∃ B, ∀ y, |iteratedDeriv j smoothTransition y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := j)).continuous_iteratedDeriv' j).continuousOn
  refine ⟨max B 1, fun y => ?_⟩
  rcases lt_or_ge y 0 with hy | hy
  · have h0 : iteratedDeriv j smoothTransition y = iteratedDeriv j (fun _ => (0 : ℝ)) y :=
      Filter.EventuallyEq.iteratedDeriv_eq j (Filter.eventually_of_mem (Iio_mem_nhds hy)
        fun z hz => smoothTransition.zero_of_nonpos (le_of_lt hz))
    rw [h0, iteratedDeriv_const]
    split_ifs <;> simp
  rcases le_or_gt y 1 with hy1 | hy1
  · exact (hB y ⟨hy, hy1⟩).trans (le_max_left _ _)
  · have h1 : iteratedDeriv j smoothTransition y = iteratedDeriv j (fun _ => (1 : ℝ)) y :=
      Filter.EventuallyEq.iteratedDeriv_eq j (Filter.eventually_of_mem (Ioi_mem_nhds hy1)
        fun z hz => smoothTransition.one_of_one_le (le_of_lt hz))
    rw [h1, iteratedDeriv_const]
    split_ifs <;> simp

/-- A common bound `≥ 1` on the derivatives of order `≤ k` of `smoothTransition`. -/
theorem exists_bound_iteratedDeriv_smoothTransition_le (k : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ j ≤ k, ∀ y, |iteratedDeriv j smoothTransition y| ≤ B := by
  induction k with
  | zero =>
    obtain ⟨B, hB⟩ := exists_bound_iteratedDeriv_smoothTransition 0
    refine ⟨max B 1, le_max_right _ _, fun j hj y => ?_⟩
    obtain rfl := Nat.le_zero.1 hj
    exact (hB y).trans (le_max_left _ _)
  | succ k ih =>
    obtain ⟨B, hB1, hB⟩ := ih
    obtain ⟨B', hB'⟩ := exists_bound_iteratedDeriv_smoothTransition (k + 1)
    refine ⟨max B B', hB1.trans (le_max_left _ _), fun j hj y => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact (hB j (Nat.lt_succ_iff.1 hj) y).trans (le_max_left _ _)
    · exact (hB' y).trans (le_max_right _ _)

/-- The constant `K_k`: a bound `≥ 1` on the derivatives of order `≤ k` of `smoothTransition`. -/
def smoothTransitionBound (k : ℕ) : ℝ :=
  Classical.choose (exists_bound_iteratedDeriv_smoothTransition_le k)

theorem one_le_smoothTransitionBound (k : ℕ) : 1 ≤ smoothTransitionBound k :=
  (Classical.choose_spec (exists_bound_iteratedDeriv_smoothTransition_le k)).1

theorem abs_iteratedDeriv_smoothTransition_le {k j : ℕ} (hj : j ≤ k) (y : ℝ) :
    |iteratedDeriv j smoothTransition y| ≤ smoothTransitionBound k :=
  (Classical.choose_spec (exists_bound_iteratedDeriv_smoothTransition_le k)).2 j hj y

/-- The smoothed indicator of `(-∞, a)`: `1` on `(-∞, a - ε]`, `0` on `[a, ∞)`. -/
def smoothStep (a ε x : ℝ) : ℝ := smoothTransition ((a - x) / ε)

theorem smoothStep_eq_comp (a ε : ℝ) :
    smoothStep a ε = fun x => (fun y => smoothTransition (ε⁻¹ * a - y)) (ε⁻¹ * x) :=
  funext fun x => by
    simp only [smoothStep]
    congr 1
    ring

theorem contDiff_smoothStep (a ε : ℝ) (n : ℕ) : ContDiff ℝ n (smoothStep a ε) := by
  rw [smoothStep_eq_comp]
  exact (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).comp
    (contDiff_const.mul contDiff_id)

theorem abs_iteratedDeriv_smoothStep_le {k j : ℕ} (hj : j ≤ k) (a ε x : ℝ) :
    |iteratedDeriv j (smoothStep a ε) x| ≤ |ε⁻¹| ^ j * smoothTransitionBound k := by
  have hF : ContDiff ℝ j fun y => smoothTransition (ε⁻¹ * a - y) :=
    smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  rw [smoothStep_eq_comp, iteratedDeriv_comp_const_mul hF,
    iteratedDeriv_comp_const_sub j smoothTransition]
  simp only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_smoothTransition_le hj _) (by positivity)

theorem smoothStep_mem_Icc (a ε x : ℝ) : smoothStep a ε x ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem indicator_le_smoothStep {a ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (Iio (a - ε)).indicator 1 x ≤ smoothStep a ε x := by
  by_cases hx : x < a - ε
  · rw [indicator_of_mem hx, Pi.one_apply, smoothStep,
      smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))]
  · rw [indicator_of_notMem hx]
    exact smoothTransition.nonneg _

theorem smoothStep_le_indicator {a ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothStep a ε x ≤ (Iio a).indicator 1 x := by
  by_cases hx : x < a
  · rw [indicator_of_mem hx, Pi.one_apply]
    exact smoothTransition.le_one _
  · rw [indicator_of_notMem hx, smoothStep,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]

theorem integrable_smoothStep (μ : Measure ℝ) [IsFiniteMeasure μ] (a ε : ℝ) :
    Integrable (smoothStep a ε) μ :=
  (integrable_const (1 : ℝ)).mono' (contDiff_smoothStep a ε 0).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => by
      obtain ⟨h0, h1⟩ := smoothStep_mem_Icc a ε x
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)

/-- Test functions of `smoothClass k` give a bound on `smoothStep` with constant `K_k / ε ^ k`. -/
theorem abs_integral_smoothStep_sub_le {k : ℕ} (μ ν : Measure ℝ) {δ : ℝ}
    (hd : ∀ h ∈ smoothClass k, |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    |∫ x, smoothStep a ε x ∂ν - ∫ x, smoothStep a ε x ∂μ| ≤
      smoothTransitionBound k * δ / ε ^ k := by
  set M := smoothTransitionBound k * (ε⁻¹) ^ k with hM
  have hK := one_le_smoothTransitionBound k
  have hM0 : 0 < M := by positivity
  have hmem : (fun x => M⁻¹ * smoothStep a ε x) ∈ smoothClass k := by
    refine ⟨contDiff_const.mul (contDiff_smoothStep a ε k), fun j hj x => ?_⟩
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_inv, abs_of_pos hM0,
      inv_mul_le_iff₀ hM0, mul_one]
    refine (abs_iteratedDeriv_smoothStep_le hj a ε x).trans ?_
    rw [abs_of_pos (inv_pos.2 hε), hM, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_inv₀ hε |>.2 hε1) hj) (by positivity)
  have h := hd _ hmem
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_inv, abs_of_pos hM0,
    inv_mul_le_iff₀ hM0] at h
  refine h.trans_eq ?_
  rw [hM, inv_pow, div_eq_mul_inv]
  ring

/-- A measure with density bounded by `C` gives mass at most `C ε` to an interval of length `ε`. -/
theorem measureReal_Ico_le_mul {μ : Measure ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hμ : μ ≤ ENNReal.ofReal C • volume) (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real (Ico a (a + ε)) ≤ C * ε := by
  have h1 : μ (Ico a (a + ε)) ≤ ENNReal.ofReal (C * ε) :=
    calc μ (Ico a (a + ε)) ≤ (ENNReal.ofReal C • volume) (Ico a (a + ε)) :=
          Measure.le_iff'.1 hμ _
      _ = ENNReal.ofReal (C * ε) := by
          rw [smul_apply, Real.volume_Ico, add_sub_cancel_left, smul_eq_mul,
            ENNReal.ofReal_mul hC]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

/-- **Kolmogorov distance versus smooth Wasserstein distance.** Let `μ` be a probability measure
on `ℝ` with a density bounded by `C`, and `ν` a probability measure with
`|∫ h dν - ∫ h dμ| ≤ δ` for every `h ∈ smoothClass k`. Then for `0 < ε ≤ 1` and every `t`,
`|ν(-∞, t) - μ(-∞, t)| ≤ C ε + K_k δ / ε ^ k`. -/
theorem abs_measureReal_Iio_sub_le_smooth {k : ℕ} (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C δ : ℝ} (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • volume)
    (hd : ∀ h ∈ smoothClass k, |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    |ν.real (Iio t) - μ.real (Iio t)| ≤ C * ε + smoothTransitionBound k * δ / ε ^ k := by
  have hI : ∀ (m : Measure ℝ) [IsFiniteMeasure m] (b : ℝ),
      ∫ x, (Iio b).indicator (1 : ℝ → ℝ) x ∂m = m.real (Iio b) := fun m _ b =>
    integral_indicator_one measurableSet_Iio
  have hIi : ∀ (m : Measure ℝ) [IsFiniteMeasure m] (b : ℝ),
      Integrable ((Iio b).indicator (1 : ℝ → ℝ)) m := fun m _ b =>
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hsplit : ∀ b, μ.real (Iio (b + ε)) ≤ μ.real (Iio b) + C * ε := fun b => by
    rw [← Iio_union_Ico_eq_Iio (by linarith : b ≤ b + ε)]
    exact (measureReal_union_le _ _).trans (by linarith [measureReal_Ico_le_mul hC hμ b hε.le])
  rw [abs_le]
  constructor
  · -- lower bound: `μ(-∞, t) ≤ ν(-∞, t) + …`
    have h1 := hsplit (t - ε)
    rw [sub_add_cancel] at h1
    have h2 : μ.real (Iio (t - ε)) ≤ ∫ x, smoothStep t ε x ∂μ := by
      rw [← hI μ]
      exact integral_mono (hIi μ _) (integrable_smoothStep μ t ε) (indicator_le_smoothStep hε)
    have h3 : ∫ x, smoothStep t ε x ∂ν ≤ ν.real (Iio t) := by
      rw [← hI ν]
      exact integral_mono (integrable_smoothStep ν t ε) (hIi ν _) (smoothStep_le_indicator hε)
    have h4 := (abs_le.1 (abs_integral_smoothStep_sub_le μ ν hd t hε hε1)).1
    linarith
  · -- upper bound: `ν(-∞, t) ≤ μ(-∞, t) + …`
    have h1 := hsplit t
    have h2 : ν.real (Iio t) ≤ ∫ x, smoothStep (t + ε) ε x ∂ν := by
      rw [← hI ν]
      refine integral_mono (hIi ν _) (integrable_smoothStep ν _ ε) fun x => ?_
      have := indicator_le_smoothStep (a := t + ε) hε x
      rwa [add_sub_cancel_right] at this
    have h3 : ∫ x, smoothStep (t + ε) ε x ∂μ ≤ μ.real (Iio (t + ε)) := by
      rw [← hI μ]
      exact integral_mono (integrable_smoothStep μ _ ε) (hIi μ _) (smoothStep_le_indicator hε)
    have h4 := (abs_le.1 (abs_integral_smoothStep_sub_le μ ν hd (t + ε) hε hε1)).2
    linarith

/-- **Optimised bound.** Under the hypotheses of `abs_measureReal_Iio_sub_le_smooth`, for
`0 ≤ δ ≤ 1`, `|ν(-∞, t) - μ(-∞, t)| ≤ (C + K_k) δ ^ (1 / (k + 1))`. -/
theorem abs_measureReal_Iio_sub_le_rpow {k : ℕ} (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C δ : ℝ} (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • volume)
    (hd : ∀ h ∈ smoothClass k, |∫ x, h x ∂ν - ∫ x, h x ∂μ| ≤ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (t : ℝ) :
    |ν.real (Iio t) - μ.real (Iio t)| ≤
      (C + smoothTransitionBound k) * δ ^ (1 / ((k : ℝ) + 1)) := by
  rcases hδ0.eq_or_lt with rfl | hδ
  · -- `δ = 0`: the bound `C ε` holds for every small `ε`
    rw [Real.zero_rpow (by positivity), mul_zero]
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε := min 1 (η / (C + 1)) with hεdef
    have hε : 0 < ε := lt_min one_pos (by positivity)
    have h := abs_measureReal_Iio_sub_le_smooth μ ν hC hμ hd t hε (min_le_left _ _)
    rw [mul_zero, zero_div, add_zero] at h
    have hCε : C * ε ≤ η := by
      calc C * ε ≤ (C + 1) * (η / (C + 1)) :=
            mul_le_mul (by linarith) (min_le_right _ _) hε.le (by linarith)
        _ = η := by field_simp
    linarith
  · set ε := δ ^ (1 / ((k : ℝ) + 1)) with hεdef
    have hε : 0 < ε := Real.rpow_pos_of_pos hδ _
    have hε1 : ε ≤ 1 := Real.rpow_le_one hδ0 hδ1 (by positivity)
    have hεk : ε ^ (k + 1) = δ := by
      rw [hεdef, ← Real.rpow_natCast, ← Real.rpow_mul hδ0, Nat.cast_add, Nat.cast_one,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    have h := abs_measureReal_Iio_sub_le_smooth μ ν hC hμ hd t hε hε1
    rw [← hεk, mul_div_assoc, pow_succ, mul_div_cancel_left₀ _ (by positivity)] at h
    linarith

end MeasureTheory
