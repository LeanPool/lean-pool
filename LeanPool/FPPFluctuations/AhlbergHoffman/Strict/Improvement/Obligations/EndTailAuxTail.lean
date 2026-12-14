/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Helpers for `endTail`: the tail of the minimum of two independent nonnegative variables

Source: Part V, Section 9.2. Let `A, B ≥ 0` be independent and measurable with `E A ≤ C`, `E B ≤ C`,
and
`K = min A B`.

* `tail_gt`: `P(K > x) = P(A > x) P(B > x) ≤ min 1 (C² / x²)` (Markov, independence).
* `tail_integral`: `E[K 1{K > M}] ≤ C² / M` (hence `≤ 2 C² / M`). The paper's tail integral
  `E[K 1{K>M}] = M P(K>M) + ∫_M^∞ P(K>x) dx` gives `2 C² / M`; here the bound `K ≤ √A √B` and
  independence give the
  sharper `C² / M` directly: `E[√A 1{A > M}] ≤ E A / √M ≤ C / √M`, and the two factors are
  independent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AhlbergHoffman.Strict.Improvement.EndTailAux

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Markov's inequality in the form used for `K_{h₀}`: `P(A > x) ≤ C / x`. -/
theorem markov_gt {A : Ω → ℝ} (hA : Measurable A) {C : ℝ}
    (hAC : ∫⁻ ω, ENNReal.ofReal (A ω) ∂μ ≤ ENNReal.ofReal C) {x : ℝ} (hx : 0 < x) :
    μ {ω | x < A ω} ≤ ENNReal.ofReal (C / x) := by
  have hsub : {ω | x < A ω} ⊆ {ω | ENNReal.ofReal x ≤ ENNReal.ofReal (A ω)} :=
    fun ω hω => ENNReal.ofReal_le_ofReal (le_of_lt hω)
  have h1 := meas_ge_le_lintegral_div (μ := μ) (f := fun ω => ENNReal.ofReal (A ω))
    hA.ennreal_ofReal.aemeasurable (ε := ENNReal.ofReal x) (by simpa using hx) ENNReal.ofReal_ne_top
  calc μ {ω | x < A ω} ≤ μ {ω | ENNReal.ofReal x ≤ ENNReal.ofReal (A ω)} := measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (A ω) ∂μ) / ENNReal.ofReal x := h1
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal x := by gcongr
    _ = ENNReal.ofReal (C / x) := (ENNReal.ofReal_div_of_pos hx).symm

/-- The tail of the minimum of two independent variables: `P(min A B > x) ≤ min 1 (C² / x²)`. -/
theorem tail_gt [IsProbabilityMeasure μ] {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hind : IndepFun A B μ) {C : ℝ} (hC : 0 ≤ C)
    (hAC : ∫⁻ ω, ENNReal.ofReal (A ω) ∂μ ≤ ENNReal.ofReal C)
    (hBC : ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ ≤ ENNReal.ofReal C) {x : ℝ} (hx : 0 < x) :
    μ {ω | x < min (A ω) (B ω)} ≤ ENNReal.ofReal (min 1 (C ^ 2 / x ^ 2)) := by
  have hset : {ω | x < min (A ω) (B ω)} = A ⁻¹' Set.Ioi x ∩ B ⁻¹' Set.Ioi x := by
    ext ω
    simp [lt_min_iff]
  have hprod : μ {ω | x < min (A ω) (B ω)} = μ {ω | x < A ω} * μ {ω | x < B ω} := by
    rw [hset]
    exact hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  refine le_min ?_ ?_
  · exact prob_le_one
  · rw [hprod]
    have hCx : 0 ≤ C / x := div_nonneg hC hx.le
    calc μ {ω | x < A ω} * μ {ω | x < B ω}
        ≤ ENNReal.ofReal (C / x) * ENNReal.ofReal (C / x) :=
          mul_le_mul' (markov_gt hA hAC hx) (markov_gt hB hBC hx)
      _ = ENNReal.ofReal (C ^ 2 / x ^ 2) := by
          rw [← ENNReal.ofReal_mul hCx]
          congr 1
          ring

/-- For `a, b ≥ 0`, `min a b ≤ √a √b`. -/
theorem min_le_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : min a b ≤ Real.sqrt a * Real.sqrt b
  := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha).symm
      _ ≤ Real.sqrt a * Real.sqrt b :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
  · rw [min_eq_right h]
    calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
      _ ≤ Real.sqrt a * Real.sqrt b :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)

/-- The truncated square root `√t 1{t > M}` with values in `[0, ∞]`. -/
noncomputable def truncSqrt (M : ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if M < t then Real.sqrt t else 0)

theorem measurable_truncSqrt (M : ℝ) : Measurable (truncSqrt M) :=
  ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      Real.continuous_sqrt.measurable
      measurable_const)

/-- `√t 1{t > M} ≤ t / √M` for `t ≥ 0`, `M > 0`. -/
theorem truncSqrt_le {M : ℝ} (hM : 0 < M) {t : ℝ} (ht : 0 ≤ t) :
    truncSqrt M t ≤ ENNReal.ofReal t * ENNReal.ofReal (Real.sqrt M)⁻¹ := by
  rw [← ENNReal.ofReal_mul ht]
  unfold truncSqrt
  apply ENNReal.ofReal_le_ofReal
  split_ifs with h
  · have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
    have hst : Real.sqrt M ≤ Real.sqrt t := Real.sqrt_le_sqrt h.le
    rw [← div_eq_mul_inv, le_div_iff₀ hsM]
    calc Real.sqrt t * Real.sqrt M ≤ Real.sqrt t * Real.sqrt t :=
          mul_le_mul_of_nonneg_left hst (Real.sqrt_nonneg _)
      _ = t := Real.mul_self_sqrt ht
  · positivity

/-- The mean of the truncated square root of a variable of mean at most `C`: `E[√A 1{A > M}] ≤ C /
√M`.
-/
theorem lintegral_truncSqrt_le {A : Ω → ℝ} (hA0 : ∀ ω, 0 ≤ A ω) {C : ℝ} (hC : 0 ≤ C)
    (hAC : ∫⁻ ω, ENNReal.ofReal (A ω) ∂μ ≤ ENNReal.ofReal C) {M : ℝ} (hM : 0 < M) :
    ∫⁻ ω, truncSqrt M (A ω) ∂μ ≤ ENNReal.ofReal (C * (Real.sqrt M)⁻¹) := by
  calc ∫⁻ ω, truncSqrt M (A ω) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (A ω) * ENNReal.ofReal (Real.sqrt M)⁻¹ ∂μ :=
        lintegral_mono fun ω => truncSqrt_le hM (hA0 ω)
    _ = (∫⁻ ω, ENNReal.ofReal (A ω) ∂μ) * ENNReal.ofReal (Real.sqrt M)⁻¹ :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt M)⁻¹ := by gcongr
    _ = ENNReal.ofReal (C * (Real.sqrt M)⁻¹) :=
        (ENNReal.ofReal_mul hC).symm

/-- The truncated mean of the minimum of two independent variables: `E[K 1{K > M}] ≤ C² / M`. -/
theorem tail_integral {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) (hind : IndepFun A B μ) {C : ℝ} (hC : 0 ≤ C)
    (hAC : ∫⁻ ω, ENNReal.ofReal (A ω) ∂μ ≤ ENNReal.ofReal C)
    (hBC : ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ ≤ ENNReal.ofReal C) {M : ℝ} (hM : 0 < M) :
    ∫⁻ ω, ENNReal.ofReal (if M < min (A ω) (B ω) then min (A ω) (B ω) else 0) ∂μ ≤
      ENNReal.ofReal (C ^ 2 / M) := by
  have hpt : ∀ ω, ENNReal.ofReal (if M < min (A ω) (B ω) then min (A ω) (B ω) else 0) ≤
      truncSqrt M (A ω) * truncSqrt M (B ω) := by
    intro ω
    by_cases h : M < min (A ω) (B ω)
    · simp only [h, ↓reduceIte]
      have ha : M < A ω := lt_of_lt_of_le h (min_le_left _ _)
      have hb : M < B ω := lt_of_lt_of_le h (min_le_right _ _)
      unfold truncSqrt
      simp only [ha, hb, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (min_le_sqrt_mul (hA0 ω) (hB0 ω))
    · simp only [h, ↓reduceIte]
      simp
  have hindφ : IndepFun (truncSqrt M ∘ A) (truncSqrt M ∘ B) μ :=
    hind.comp (measurable_truncSqrt M) (measurable_truncSqrt M)
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    ((measurable_truncSqrt M).comp hA) ((measurable_truncSqrt M).comp hB) hindφ
  have h1 := lintegral_truncSqrt_le hA0 hC hAC hM
  have h2 := lintegral_truncSqrt_le hB0 hC hBC hM
  have hCr : 0 ≤ C * (Real.sqrt M)⁻¹ := mul_nonneg hC (inv_nonneg.2 (Real.sqrt_nonneg _))
  calc ∫⁻ ω, ENNReal.ofReal (if M < min (A ω) (B ω) then min (A ω) (B ω) else 0) ∂μ
      ≤ ∫⁻ ω, truncSqrt M (A ω) * truncSqrt M (B ω) ∂μ := lintegral_mono hpt
    _ = (∫⁻ ω, truncSqrt M (A ω) ∂μ) * ∫⁻ ω, truncSqrt M (B ω) ∂μ := hprod
    _ ≤ ENNReal.ofReal (C * (Real.sqrt M)⁻¹) * ENNReal.ofReal (C * (Real.sqrt M)⁻¹) :=
        mul_le_mul' h1 h2
    _ = ENNReal.ofReal (C ^ 2 / M) := by
        rw [← ENNReal.ofReal_mul hCr]
        congr 1
        have hs : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
        have hs0 : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM).ne'
        field_simp
        rw [hs]

/-- The two tail bounds of `endTail`, for the minimum of two independent nonnegative variables with
means at most `C`.
-/
theorem tail_main [IsProbabilityMeasure μ] {A B : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) (hind : IndepFun A B μ) {C : ℝ} (hC : 0 ≤ C)
    (hAC : ∫⁻ ω, ENNReal.ofReal (A ω) ∂μ ≤ ENNReal.ofReal C)
    (hBC : ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ ≤ ENNReal.ofReal C) :
    (∀ x : ℝ, 0 < x →
      μ {ω | x < (if A ω ≤ B ω then A ω else B ω)} ≤ ENNReal.ofReal (min 1 (C ^ 2 / x ^ 2))) ∧
    (∀ M : ℝ, 0 < M →
      ∫⁻ ω, ENNReal.ofReal (if M < (if A ω ≤ B ω then A ω else B ω) then
          (if A ω ≤ B ω then A ω else B ω) else 0) ∂μ ≤ ENNReal.ofReal (2 * C ^ 2 / M)) := by
  simp only [← min_def]
  refine ⟨fun x hx => tail_gt hA hB hind hC hAC hBC hx, fun M hM => ?_⟩
  refine (tail_integral hA hB hA0 hB0 hind hC hAC hBC hM).trans (ENNReal.ofReal_le_ofReal ?_)
  have : 0 ≤ C ^ 2 / M := by positivity
  rw [mul_div_assoc]
  linarith

end AhlbergHoffman.Strict.Improvement.EndTailAux
