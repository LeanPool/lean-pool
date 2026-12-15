/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Physical.Tail

/-!
# Product-measure slices

Product-measure slice identities for a linear lower-tail material.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace C185Physical

theorem real_prod_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure ν]
    (E : Set (α × β)) (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ x, ν.real (Prod.mk x ⁻¹' E) ∂μ := by
  simp only [measureReal_def, Measure.prod_apply hE]
  symm
  apply integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
  exact Eventually.of_forall fun _ => measure_lt_top ..

/-- Fubini for a strict threshold in the first coordinate, retaining all dependencies
    of the residual physical cylinder in the other coordinates. -/
theorem threshold_slice {β : Type*} [MeasurableSpace β] (μ : Measure ℝ) (ν : Measure β)
    [IsFiniteMeasure ν] (a : ℝ)
    (E : Set (ℝ × β)) (hE : MeasurableSet E) :
    (μ.prod ν).real {p | p.1 < a ∧ p ∈ E} =
      ∫ x in Iio a, ν.real (Prod.mk x ⁻¹' E) ∂μ := by
  erw [real_prod_apply μ ν {p | p.1 < a ∧ p ∈ E} ((measurableSet_lt measurable_fst
      measurable_const).inter hE),
    ← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x < a
    · simp [preimage, hx]
    · simp [preimage, hx]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}

/-- Conditional mass of the two positive arrows into a common low coordinate z,
    at a fixed intermediate height h in the tail: z<s h and z<s w. -/
theorem slack_pair (H : LinearTail μ c r) {s h : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hh : 0 ≤ h) (hhr : h ≤ r) :
    (μ.prod μ).real {p | p.1 < s*h ∧ p.1 < s*p.2} = c*s*h - c^2*s*h^2/2 := by
  have ht : 0 ≤ s*h := mul_nonneg hs.le hh
  have htr : s*h ≤ r := (mul_le_of_le_one_left hh hs1).trans hhr
  erw [threshold_slice μ μ (s*h) {p | p.1 < s*p.2}
    (measurableSet_lt measurable_fst (measurable_const.mul measurable_snd))]
  calc
    _ = ∫ z in Iio (s*h), (1 - (c/s)*z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Iio,
        ae_restrict_of_ae H.supported] with z hz hz'
      have hbound : z/s ≤ r := ((div_lt_iff₀ hs).2 (by simpa [mul_comm] using hz)).le.trans hhr
      have hz0 : 0 ≤ z/s := div_nonneg hz'.1.le hs.le
      have hset : Prod.mk z ⁻¹' {p : ℝ × ℝ | p.1 < s*p.2} = (Iic (z/s))ᶜ := by
        ext w
        change (z < s*w) ↔ ¬ w ≤ z/s
        rw [not_le, div_lt_iff₀ hs, mul_comm]
      rw [hset, measureReal_compl measurableSet_Iic, probReal_univ, measureReal_def,
        H.cdf hz0 hbound, ENNReal.toReal_ofReal (mul_nonneg H.slope.le hz0)]
      ring
    _ = _ := by
      have hi : Integrable (fun z : ℝ => z) μ := by simpa using moment_integrable H 1
      have h1 := lower_moment H ht htr 1
      simp only [pow_one] at h1
      rw [integral_sub (integrable_const _) ((hi.const_mul _).restrict),
        setIntegral_const, smul_eq_mul, mul_one, strict_cdf H ht htr, integral_const_mul, h1]
      push_cast
      field_simp
      ring
end C185Physical
