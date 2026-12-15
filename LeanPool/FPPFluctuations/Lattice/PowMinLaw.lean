/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowMinLaw.Single
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.PowMinLaw.Product
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.Config
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Change of measure for the minimum perturbation

The exponent in the change-of-measure bound counts the perturbed coordinates.
The finite product estimate applies directly to the minimum perturbations in
`power.tex:702–709` and `corridors.tex:214–220`. For an arbitrary product, a
cylinder sees only the perturbations in its finite set of coordinates.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem pow_measure_le_of_coordinate_minMix {ι : Type*} [Fintype ι]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (a : ι → ℝ≥0) (ha : ∀ i, a i ≤ 1) (E : Set (ι → ℝ≥0)) (hE : MeasurableSet E) :
    (Measure.pi (fun i => powMinMix F (a i))) E ≤
      ENNReal.ofReal (Real.exp ((∑ i, (a i : ℝ) ^ 2) / 2)) *
        ENNReal.ofReal (Real.sqrt ((Measure.pi (fun _ : ι => F)).real E)) := by
  choose g hg hμ hmoment using fun i => powMinMix_exists_density F (a i) (ha i)
  let P := Measure.pi (fun _ : ι => F)
  let G : (ι → ℝ≥0) → ℝ≥0∞ := fun x => ∏ i, g i (x i)
  have hG : Measurable G :=
    Finset.univ.measurable_prod fun i _ => (hg i).comp (measurable_pi_apply i)
  have (i : ι) : IsProbabilityMeasure (F.withDensity (g i)) :=
    hμ i ▸ powMinMix_isProbabilityMeasure F (a i) (ha i)
  have hpi : (Measure.pi (fun i => powMinMix F (a i))) = P.withDensity G := by
    simp_rw [hμ]
    exact pow_pi_withDensity hg
  have hG_moment :
      (∫⁻ x, G x ^ 2 ∂P) ≤ ENNReal.ofReal (Real.exp (∑ i, (a i : ℝ) ^ 2)) := by
    calc
      (∫⁻ x, G x ^ 2 ∂P) = ∏ i, ∫⁻ y, g i y ^ 2 ∂F := pow_lintegral_pi_prod_sq hg
      _ ≤ ∏ i, ENNReal.ofReal (1 + (a i : ℝ) ^ 2) :=
        Finset.prod_le_prod fun i _ => hmoment i
      _ = ENNReal.ofReal (∏ i, (1 + (a i : ℝ) ^ 2)) :=
        (ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity).symm
      _ ≤ ENNReal.ofReal (Real.exp (∑ i, (a i : ℝ) ^ 2)) :=
        ENNReal.ofReal_le_ofReal (Real.prod_one_add_le_exp_sum _ fun _ => sq_nonneg _)
  have hroot :
      (P E) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (Real.sqrt (P.real E)) := by
    rw [measureReal_def, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
      ENNReal.toReal_nonneg (by norm_num : 0 ≤ (1 / (2 : ℝ))),
      ENNReal.ofReal_toReal (measure_ne_top P E)]
  have hexp : (ENNReal.ofReal (Real.exp (∑ i, (a i : ℝ) ^ 2))) ^ (1 / (2 : ℝ)) =
      ENNReal.ofReal (Real.exp ((∑ i, (a i : ℝ) ^ 2) / 2)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _)
      (by norm_num : 0 ≤ (1 / (2 : ℝ))), ← Real.exp_mul]
    simp only [div_eq_mul_inv, one_mul]
  rw [hpi]
  calc
    P.withDensity G E ≤
        (∫⁻ x, G x ^ 2 ∂P) ^ (1 / (2 : ℝ)) * (P E) ^ (1 / (2 : ℝ)) :=
      pow_withDensity_apply_le P hG hE
    _ ≤ (ENNReal.ofReal (Real.exp (∑ i, (a i : ℝ) ^ 2))) ^ (1 / (2 : ℝ)) *
        (P E) ^ (1 / (2 : ℝ)) := by
      gcongr
    _ = _ := by rw [hexp, hroot]

/-- Comparison with the ordinary finite product when each coordinate is min-resampled. -/
theorem pow_measure_le_of_minMix {ι : Type} [Fintype ι]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (α : ℝ≥0) (hα : α ≤ 1) (E : Set (ι → ℝ≥0)) (hE : MeasurableSet E) :
    (Measure.pi (fun _ : ι => powMinMix F α)) E ≤
      ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) * (α : ℝ) ^ 2 / 2)) *
        ENNReal.ofReal (Real.sqrt ((Measure.pi (fun _ : ι => F)).real E)) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    pow_measure_le_of_coordinate_minMix F (fun _ : ι => α) (fun _ => hα) E hE

/-- A zero mixing weight leaves the original law unchanged. -/
@[simp] theorem powMinMix_zero (F : Measure ℝ≥0) : powMinMix F 0 = F := by
  simp [powMinMix]

/-- On a product cylinder over `T`, only coordinates in `T` that also belong to the
resampling set `S` contribute to the exponent. -/
theorem pow_measure_cylinder_le_of_minMix {ι : Type*} [DecidableEq ι]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (α : ℝ≥0) (hα : α ≤ 1)
    (S T : Finset ι) (E : Set (T → ℝ≥0)) (hE : MeasurableSet E) :
    (Measure.infinitePi (fun i : ι => if i ∈ S then powMinMix F α else F))
        (cylinder T E) ≤
      ENNReal.ofReal
        (Real.exp (((T.filter fun i => i ∈ S).card : ℝ) * (α : ℝ) ^ 2 / 2)) *
        ENNReal.ofReal
          (Real.sqrt ((Measure.infinitePi (fun _ : ι => F)).real (cylinder T E))) := by
  let a (i : T) : ℝ≥0 := if (i : ι) ∈ S then α else 0
  have ha (i : T) : a i ≤ 1 := by
    dsimp only [a]
    split_ifs
    · exact hα
    · exact zero_le_one
  have (i : ι) : IsProbabilityMeasure (if i ∈ S then powMinMix F α else F) := by
    split_ifs
    · exact powMinMix_isProbabilityMeasure F α hα
    · infer_instance
  have htilt (i : T) : (if (i : ι) ∈ S then powMinMix F α else F) = powMinMix F (a i) := by
    by_cases hi : (i : ι) ∈ S <;> simp [a, hi]
  have hsum : (∑ i : T, (a i : ℝ) ^ 2) =
      ((T.filter fun i => i ∈ S).card : ℝ) * (α : ℝ) ^ 2 := by
    calc
      (∑ i : T, (a i : ℝ) ^ 2) =
          ∑ i ∈ T.attach, if (i : ι) ∈ S then (α : ℝ) ^ 2 else 0 := by
        rw [Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : (i : ι) ∈ S <;> simp [a, hi]
      _ = ∑ i ∈ T, if i ∈ S then (α : ℝ) ^ 2 else 0 :=
        Finset.sum_attach T (fun i => if i ∈ S then (α : ℝ) ^ 2 else 0)
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Measure.infinitePi_cylinder _ hE, measureReal_def, Measure.infinitePi_cylinder _ hE,
    ← measureReal_def, ← hsum]
  simp_rw [htilt]
  exact pow_measure_le_of_coordinate_minMix F a ha E hE

end FPPLattice
