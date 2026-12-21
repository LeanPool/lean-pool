/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.Holder

/-! # Conditional covariance of increments of a compensated product martingale -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal MeasureTheory

namespace C201.AppendixB.Path

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- Centering is on the original filtration at the increment's left endpoint. -/
theorem native_martingale_increment_condExp_zero {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f F P)
    {s t : ℝ≥0} (hst : s ≤ t) : P[f t - f s | F s] =ᵐ[P] 0 := by
  have hs :=
    condExp_of_stronglyMeasurable (F.le s) (hf.stronglyMeasurable s) (hf.integrable s)
  exact
    (condExp_sub (hf.integrable t) (hf.integrable s) (F s)).trans
      (by
        rw [hs]
        simpa only [sub_self] using
          (hf.condExp_ae_eq hst).sub (EventuallyEq.refl (ae P) (f s)))

omit [IsFiniteMeasure P] in
private theorem integrable_product_L2 {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (f * g) P := by exact hf.integrable_mul hg

omit [IsFiniteMeasure P] in
/-- The diagonal compensator and its integrability give L² at each date. -/
theorem native_martingale_memLp_two_of_square_compensator {f B : ℝ≥0 → Ω → ℝ}
    (hf : Martingale f F P) (hQ : Martingale (fun t ω => (f t ω) ^ 2 - B t ω) F P)
    (hB : ∀ t, Integrable (B t) P) (t : ℝ≥0) : MemLp (f t) 2 P := by
  refine
    (memLp_two_iff_integrable_sq
          (((hf.stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable)).2
      ?_
  have eq : (fun ω => (f t ω) ^ 2) = (fun ω => (f t ω) ^ 2 - B t ω) + B t := by
    funext ω
    exact (sub_add_cancel _ _).symm
  rw [eq]
  exact (hQ.integrable t).add (hB t)

/-- The actual increment product minus the compensator increment has conditional
expectation zero. The two mixed terms are pulled out using the actual past
values of the coordinate martingales. -/
theorem native_martingale_increment_product_sub_compensator_condExp_zero {f g B : ℝ≥0 → Ω → ℝ}
    (hf : Martingale f F P) (hg : Martingale g F P) (hf2 : ∀ t, MemLp (f t) 2 P)
    (hg2 : ∀ t, MemLp (g t) 2 P) (hQ : Martingale (fun t ω => f t ω * g t ω - B t ω) F P)
    {s t : ℝ≥0} (hst : s ≤ t) : P[(f t - f s) * (g t - g s) - (B t - B s) | F s] =ᵐ[P] 0 := by
  let Q (r : ℝ≥0) (ω : Ω) := f r ω * g r ω - B r ω
  let U := f s * (g t - g s)
  let V := g s * (f t - f s)
  have UI : Integrable U P := integrable_product_L2 (hf2 s) ((hg2 t).sub (hg2 s))
  have VI : Integrable V P := integrable_product_L2 (hg2 s) ((hf2 t).sub (hf2 s))
  have QI : Integrable (Q t - Q s) P := (hQ.integrable t).sub (hQ.integrable s)
  have Uzero : P[U | F s] =ᵐ[P] 0 := by
    have e :=
      condExp_mul_of_stronglyMeasurable_left (hf.stronglyMeasurable s) UI
        ((hg.integrable t).sub (hg.integrable s))
    filter_upwards [e, native_martingale_increment_condExp_zero hg hst] with ω h₁ h₂
    change P[U | F s] ω = 0
    rw [h₁]
    change f s ω * P[g t - g s | F s] ω = 0
    simp only [h₂, Pi.zero_apply, mul_zero]
  have Vzero : P[V | F s] =ᵐ[P] 0 := by
    have e :=
      condExp_mul_of_stronglyMeasurable_left (hg.stronglyMeasurable s) VI
        ((hf.integrable t).sub (hf.integrable s))
    filter_upwards [e, native_martingale_increment_condExp_zero hf hst] with ω h₁ h₂
    change P[V | F s] ω = 0
    rw [h₁]
    change g s ω * P[f t - f s | F s] ω = 0
    simp only [h₂, Pi.zero_apply, mul_zero]
  have e : (f t - f s) * (g t - g s) - (B t - B s) = Q t - Q s - U - V := by
    funext ω
    simp only [Pi.sub_apply, Pi.mul_apply, Q, U, V]
    ring
  rw [e]
  have Qzero : P[Q t - Q s | F s] =ᵐ[P] 0 := native_martingale_increment_condExp_zero hQ hst
  filter_upwards [condExp_sub (QI.sub UI) VI (F s), condExp_sub QI UI (F s), Qzero, Uzero,
    Vzero] with ω h₁ h₂ h₃ h₄ h₅
  simp only [Pi.sub_apply, Pi.zero_apply, h₁, h₂, h₃, h₄, h₅, sub_zero]

/-- The conditional covariance is the conditional expectation of the actual
compensator increment. There is no conditional variance hypothesis. -/
theorem native_martingale_increment_product_condExp {f g B : ℝ≥0 → Ω → ℝ}
    (hf : Martingale f F P) (hg : Martingale g F P) (hf2 : ∀ t, MemLp (f t) 2 P)
    (hg2 : ∀ t, MemLp (g t) 2 P) (hQ : Martingale (fun t ω => f t ω * g t ω - B t ω) F P)
    (hB : ∀ t, Integrable (B t) P) {s t : ℝ≥0} (hst : s ≤ t) :
    P[(f t - f s) * (g t - g s) | F s] =ᵐ[P] P[B t - B s | F s] := by
  have prodI := integrable_product_L2 ((hf2 t).sub (hf2 s)) ((hg2 t).sub (hg2 s))
  have brI := (hB t).sub (hB s)
  filter_upwards [native_martingale_increment_product_sub_compensator_condExp_zero hf hg hf2
      hg2 hQ hst,
    condExp_sub prodI brI (F s)] with ω h₁ h₂
  exact sub_eq_zero.mp (h₂.symm.trans h₁)

/-- Testing a centered conditional expectation against an integrable product
with a strongly measurable past test. -/
theorem native_martingale_test_condExp_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f z : Ω → ℝ} (hf : Integrable f P) (hz : StronglyMeasurable[m] z)
    (hprod : Integrable (z * f) P) (hzero : P[f | m] =ᵐ[P] 0) : (∫ ω, z ω * f ω ∂P) = 0 := by
  have pull := condExp_mul_of_stronglyMeasurable_left hz hprod hf
  have zprod : P[z * f | m] =ᵐ[P] 0 := by
    filter_upwards [pull, hzero] with ω h₁ h₂
    simp only [Pi.mul_apply, h₂, Pi.zero_apply, mul_zero] at h₁
    exact h₁
  calc
    _ = ∫ ω, P[z * f | m] ω ∂P := (integral_condExp hm).symm
    _ = 0 := by rw [integral_congr_ae zprod]; simp only [Pi.zero_apply, integral_zero]

end C201.AppendixB.Path
