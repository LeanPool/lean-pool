/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Physical.Slices

/-!
# Four-site peak events

Exact peak event probabilities from product slices and lower-tail moments.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace C185Physical
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}

/-- The three non-peak heights in a four-site peak configuration. -/
abbrev Triple := ℝ × ℝ × ℝ
/-- A distinguished peak height paired with the other three heights. -/
abbrev Quad := ℝ × Triple
/-- The product law of the three non-peak heights, each drawn from `μ`. -/
abbrev tripleLaw (μ : Measure ℝ) := μ.prod (μ.prod μ)
/-- The product law of the peak and all three other heights, each drawn from `μ`. -/
abbrev quadLaw (μ : Measure ℝ) := μ.prod (tripleLaw μ)

/-- At peak `y`, the first height is below `s*y` and the second below `s` times each of the
first and third. -/
def slackSection (s y : ℝ) : Set Triple :=
  {p | p.1 < s*y ∧ p.2.1 < s*p.1 ∧ p.2.1 < s*p.2.2}
/-- At peak `y`, the first and third heights are below `s*y` and the second is below `s` times
the first. -/
def criticalSection (s y : ℝ) : Set Triple :=
  {p | p.1 < s*y ∧ p.2.1 < s*p.1 ∧ p.2.2 < s*y}

theorem slack_peak (H : LinearTail μ c r) {s y : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsr : s ≤ r) (hy : y ∈ Ioc (0 : ℝ) 1) :
    (tripleLaw μ).real (slackSection s y) =
      (c^2*s^3/2)*y^2 - (c^3*s^4/6)*y^3 := by
  have ht := mul_nonneg hs.le hy.1.le
  have htr := (mul_le_of_le_one_right hs.le hy.2).trans hsr
  unfold slackSection
  erw [threshold_slice μ (μ.prod μ) (s*y) {p | p.2.1 < s*p.1 ∧ p.2.1 < s*p.2.2}
    (MeasurableSet.inter (measurableSet_lt (f := fun p : Triple => p.2.1) (g := fun p : Triple
      => s*p.1) (by fun_prop) (by fun_prop))
      (measurableSet_lt (f := fun p : Triple => p.2.1) (g := fun p : Triple => s*p.2.2) (by
        fun_prop) (by fun_prop)))]
  calc
    _ = ∫ h in Iio (s*y), ((c*s)*h - (c^2*s/2)*h^2) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Iio, ae_restrict_of_ae H.supported]
        with h hh hp
      change (μ.prod μ).real {p | p.1 < s*h ∧ p.1 < s*p.2} = _
      rw [slack_pair H hs hs1 hp.1.le (hh.le.trans htr)]
      ring
    _ = _ := by
      have hi : Integrable (fun h : ℝ => h) μ := by simpa using moment_integrable H 1
      have hm := lower_moment H ht htr 1
      simp only [pow_one] at hm
      rw [integral_sub ((hi.const_mul _).restrict) (((moment_integrable H 2).const_mul _).restrict),
        integral_const_mul, integral_const_mul, hm, lower_moment H ht htr 2]
      push_cast
      ring

theorem critical_peak (H : LinearTail μ c r) {s y : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hsr : s ≤ r) (hy : y ∈ Ioc (0 : ℝ) 1) :
    (tripleLaw μ).real (criticalSection s y) = (c^3*s^4/2)*y^3 := by
  have ht := mul_nonneg hs.le hy.1.le
  have htr := (mul_le_of_le_one_right hs.le hy.2).trans hsr
  unfold criticalSection
  erw [threshold_slice μ (μ.prod μ) (s*y) {p | p.2.1 < s*p.1 ∧ p.2.2 < s*y}
    (MeasurableSet.inter (measurableSet_lt (f := fun p : Triple => p.2.1) (g := fun p : Triple
      => s*p.1) (by fun_prop) (by fun_prop))
      (measurableSet_lt (f := fun p : Triple => p.2.2) (g := fun _ : Triple => s*y) (by
        fun_prop) (by fun_prop)))]
  calc
    _ = ∫ h in Iio (s*y), (c^2*s^2*y)*h ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Iio, ae_restrict_of_ae H.supported]
        with h hh hp
      change (μ.prod μ).real (Iio (s*h) ×ˢ Iio (s*y)) = _
      rw [measureReal_prod_prod, strict_cdf H (mul_nonneg hs.le hp.1.le)
        ((mul_le_of_le_one_left hp.1.le hs1).trans (hh.le.trans htr)), strict_cdf H ht htr]
      ring
    _ = _ := by
      have hm := lower_moment H ht htr 1
      simp only [pow_one] at hm
      rw [integral_const_mul, hm]
      push_cast
      ring

/-- The four-height slack event formed by taking the slack section at the observed peak. -/
def slackEvent (s : ℝ) : Set Quad := {p | p.2 ∈ slackSection s p.1}
/-- The four-height critical event formed by taking the critical section at the observed peak. -/
def criticalEvent (s : ℝ) : Set Quad := {p | p.2 ∈ criticalSection s p.1}

theorem measurable_slack (s : ℝ) : MeasurableSet (slackEvent s) := by
  unfold slackEvent slackSection
  exact (measurableSet_lt (f := fun p : Quad => p.2.1) (g := fun p : Quad => s*p.1) (by
    fun_prop) (by fun_prop)).inter <|
    (measurableSet_lt (f := fun p : Quad => p.2.2.1) (g := fun p : Quad => s*p.2.1) (by
      fun_prop) (by fun_prop)).inter (measurableSet_lt (f := fun p : Quad => p.2.2.1) (g :=
      fun p : Quad => s*p.2.2.2) (by fun_prop) (by fun_prop))

theorem measurable_critical (s : ℝ) : MeasurableSet (criticalEvent s) := by
  unfold criticalEvent criticalSection
  exact (measurableSet_lt (f := fun p : Quad => p.2.1) (g := fun p : Quad => s*p.1) (by
    fun_prop) (by fun_prop)).inter <|
    (measurableSet_lt (f := fun p : Quad => p.2.2.1) (g := fun p : Quad => s*p.2.1) (by
      fun_prop) (by fun_prop)).inter (measurableSet_lt (f := fun p : Quad => p.2.2.2) (g :=
      fun p : Quad => s*p.1) (by fun_prop) (by fun_prop))

/-- Both raw four-site event probabilities, integrated over the unconstrained peak. -/
theorem product_cylinders (H : LinearTail μ c r) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hsr : s ≤ r) :
    (quadLaw μ).real (slackEvent s) =
      (c^2*s^3/2)*(∫ y, y^2 ∂μ) - (c^3*s^4/6)*(∫ y, y^3 ∂μ) ∧
    (quadLaw μ).real (criticalEvent s) = (c^3*s^4/2)*(∫ y, y^3 ∂μ) := by
  constructor
  · rw [real_prod_apply _ _ _ (measurable_slack s)]
    calc
      _ = ∫ y, ((c^2*s^3/2)*y^2 - (c^3*s^4/6)*y^3) ∂μ := by
        apply integral_congr_ae
        filter_upwards [H.supported] with y hy using slack_peak H hs hs1 hsr hy
      _ = _ := by rw [integral_sub ((moment_integrable H 2).const_mul _)
        ((moment_integrable H 3).const_mul _), integral_const_mul, integral_const_mul]
  · rw [real_prod_apply _ _ _ (measurable_critical s)]
    calc
      _ = ∫ y, (c^3*s^4/2)*y^3 ∂μ := by
        apply integral_congr_ae
        filter_upwards [H.supported] with y hy using critical_peak H hs hs1 hsr hy
      _ = _ := integral_const_mul _ _
end C185Physical
