/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Product densities and an event bound

Independence gives the integral of a product of coordinate densities on a finite
product. Testing on measurable rectangles identifies the resulting measure, and
Hölder's inequality at exponent two gives the bound on measurable events.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace FPPLattice

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

private theorem pow_lintegral_pi_prod {g : ∀ i, X i → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) :
    (∫⁻ x, ∏ i, g i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ y, g i y ∂μ i := by
  calc
    (∫⁻ x, ∏ i, g i (x i) ∂Measure.pi μ) =
        ∏ i, ∫⁻ x, g i (x i) ∂Measure.pi μ :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
        (fun i (x : ∀ i, X i) => g i (x i))
        (iIndepFun_pi (fun i => (hg i).aemeasurable))
        (fun i => (hg i).comp (measurable_pi_apply i))
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      let h := measurePreserving_eval μ i
      simpa only [Function.eval] using
        (lintegral_map (hg i) h.measurable).symm.trans
          (congrArg (fun ν => ∫⁻ y, g i y ∂ν) h.map_eq)

/-- The density of a finite product of tilted laws is the product of their densities. -/
theorem pow_pi_withDensity {g : ∀ i, X i → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    [∀ i, IsProbabilityMeasure ((μ i).withDensity (g i))] :
    Measure.pi (fun i => (μ i).withDensity (g i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, g i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hrect : (pi univ s).indicator (fun x => ∏ i, g i (x i)) =
      fun x => ∏ i, (s i).indicator (g i) (x i) := by
    funext x
    by_cases hx : x ∈ pi univ s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (mem_univ_pi.mp hx i) _).symm
    · obtain ⟨i, hi⟩ := not_forall.mp (mt mem_univ_pi.mpr hx)
      rw [indicator_of_notMem hx]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs), hrect,
    pow_lintegral_pi_prod (fun i => (hg i).indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ => by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- The second moment of the product density is the product of the coordinate moments. -/
theorem pow_lintegral_pi_prod_sq {g : ∀ i, X i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    (∫⁻ x, (∏ i, g i (x i)) ^ 2 ∂Measure.pi μ) = ∏ i, ∫⁻ y, g i y ^ 2 ∂μ i := by
  simp_rw [← Finset.prod_pow]
  exact pow_lintegral_pi_prod (fun i => (hg i).pow_const 2)

/-- Cauchy–Schwarz bounds the tilted mass of an event by its original mass and the density
second moment. -/
theorem pow_withDensity_apply_le {Y : Type*} [MeasurableSpace Y]
    (P : Measure Y) {g : Y → ℝ≥0∞} (hg : Measurable g)
    {E : Set Y} (hE : MeasurableSet E) :
    P.withDensity g E ≤
      (∫⁻ y, g y ^ 2 ∂P) ^ (1 / (2 : ℝ)) * (P E) ^ (1 / (2 : ℝ)) := by
  let I : Y → ℝ≥0∞ := E.indicator 1
  have hI : Measurable I := measurable_const.indicator hE
  have hprod : g * I = E.indicator g := by
    funext y
    by_cases hy : y ∈ E
    · simp [I, hy]
    · simp [I, hy]
  have hsq : (fun y => I y ^ (2 : ℕ)) = I := by
    funext y
    by_cases hy : y ∈ E
    · simp [I, hy]
    · simp [I, hy]
  have hI_int : (∫⁻ y, I y ∂P) = P E := lintegral_indicator_one hE
  have h₂ : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  simpa only [hprod, ENNReal.rpow_two, hsq, hI_int, lintegral_indicator hE,
    withDensity_apply _ hE] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq P h₂ hg.aemeasurable hI.aemeasurable

end FPPLattice
