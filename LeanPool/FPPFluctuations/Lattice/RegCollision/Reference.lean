/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.RegCollision.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The finite reference measure for the collision test

Counting on a finite type of column-height pairs gives the height sums. A
factor equal to the reciprocal number of columns gives the column average.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCollision_integrable_count_prod {ι Ω : Type*} [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {f : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun z : ι × Ω => f z.1 z.2) (Measure.count.prod P) := by
  apply (integrable_prod_iff
    (measurable_from_prod_countable_right hm).aestronglyMeasurable).2
  exact ⟨ae_of_all _ hf, Integrable.of_finite⟩

private theorem regCollision_reference_integral {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {d : ℝ} (hd : 0 < d) {f : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) P) :
    (∫ z : ι × Ω, f z.1 z.2 ∂((ENNReal.ofReal d)⁻¹ • Measure.count.prod P)) =
      (∑ i, ∫ ω, f i ω ∂P) / d := by
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hd.le,
    integral_prod _ (regCollision_integrable_count_prod P hm hf), integral_count, smul_eq_mul,
    div_eq_inv_mul]

/-- Apply the exponential inequality to a finite family, with all four
integrals normalized by the number of columns. -/
theorem regCollision_sum_exponential_inequality {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d lam : ℝ} (hd : 0 < d) {p H : ι → Ω → ℝ}
    (hp : ∀ i, Measurable (p i)) (hb : ∀ i, ∀ᵐ ω ∂P, 0 ≤ p i ω ∧ p i ω ≤ 1)
    (hH : ∀ i, Measurable (H i)) (hi : ∀ i, Integrable (H i) P)
    (he : ∀ i, Integrable (fun ω => Real.exp (-lam * H i ω)) P)
    (ha : 0 < (∑ i, ∫ ω, p i ω ∂P) / d) :
    ((∑ i, ∫ ω, p i ω ∂P) / d) ^ 2 *
        Real.exp (-lam * ((∑ i, ∫ ω, p i ω * H i ω ∂P) / d) /
          ((∑ i, ∫ ω, p i ω ∂P) / d)) ≤
      ((∑ i, ∫ ω, p i ω ^ 2 ∂P) / d) *
        ((∑ i, ∫ ω, Real.exp (-lam * H i ω) ∂P) / d) := by
  let inst : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let ν : Measure (ι × Ω) := (ENNReal.ofReal d)⁻¹ • Measure.count.prod P
  have hdtop : (ENNReal.ofReal d)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hd))
  let : IsFiniteMeasure ν :=
    ⟨by
      change ((ENNReal.ofReal d)⁻¹ • (Measure.count : Measure ι).prod P) univ < ∞
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hdtop.lt_top (measure_lt_top _ _)⟩
  have hm (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) :
      Measurable (fun z : ι × Ω => f z.1 z.2) := measurable_from_prod_countable_right hf
  have hb' : ∀ᵐ z : ι × Ω ∂ν, 0 ≤ p z.1 z.2 ∧ p z.1 z.2 ≤ 1 := by
    apply Measure.ae_smul_measure
    exact (Measure.ae_prod_iff_ae_ae
      ((measurableSet_le measurable_const (hm p hp)).inter
        (measurableSet_le (hm p hp) measurable_const))).2 (ae_of_all _ hb)
  have hInt (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i) P) :
      Integrable (fun z : ι × Ω => f z.1 z.2) ν :=
    (regCollision_integrable_count_prod P hf hfi).smul_measure hdtop
  have hbInt (i : ι) (f : Ω → ℝ) (hf : Integrable f P) :
      Integrable (fun ω => p i ω * f ω) P := by
    apply hf.mono ((hp i).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    filter_upwards [hb i] with ω hω
    change ‖p i ω * f ω‖ ≤ ‖f ω‖
    rw [norm_mul, Real.norm_of_nonneg hω.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hω.2
  have hpInt (i : ι) : Integrable (p i) P := by
    simpa only [mul_one] using hbInt i (fun _ => 1) (integrable_const 1)
  have hpSq (i : ι) : Integrable (fun ω => p i ω ^ 2) P := by
    simpa only [pow_two] using hbInt i (p i) (hpInt i)
  have hExpM (i : ι) : Measurable (fun ω => Real.exp (-lam * H i ω)) :=
    Real.measurable_exp.comp (measurable_const.mul (hH i))
  have hEq (f : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i) P) :
      (∫ z : ι × Ω, f z.1 z.2 ∂ν) = (∑ i, ∫ ω, f i ω ∂P) / d :=
    regCollision_reference_integral P hd hf hfi
  have ha' : 0 < ∫ z : ι × Ω, p z.1 z.2 ∂ν := by rwa [hEq p hp hpInt]
  have h := regCollision_exponential_inequality (lam := lam) (hm p hp) hb'
    (hInt H hH hi) (hInt _ hExpM he) ha'
  rw [hEq p hp hpInt, hEq (fun i ω => p i ω * H i ω) (fun i => (hp i).mul (hH i))
    (fun i => hbInt i (H i) (hi i)), hEq (fun i ω => p i ω ^ 2) (fun i => (hp i).pow_const _) hpSq,
    hEq (fun i ω => Real.exp (-lam * H i ω)) hExpM he] at h
  exact h

end FPPLattice
