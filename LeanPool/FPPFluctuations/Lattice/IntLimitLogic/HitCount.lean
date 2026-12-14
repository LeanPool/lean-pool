/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

/-! # A second moment bound for hit counts -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace FPPLattice

/-- The expected number of pairwise independent hits is bounded in terms of any
positive-probability event on which all the hits fail. -/
theorem int_lintegral_hit_count_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hind : Pairwise fun i j => P (A i ∩ A j) = P (A i) * P (A j))
    (M : Set Ω) (hM : 0 < P M) (hmiss : ∀ i, M ⊆ (A i)ᶜ) :
    (∫⁻ ω, ENNReal.ofReal (∑ i, (A i).indicator (fun _ => (1 : ℝ)) ω) ∂P) ≤
      ENNReal.ofReal (1 / (P M).toReal) := by
  classical
  let X (i : ι) : Ω → ℝ := (A i).indicator (fun _ => 1)
  let N : Ω → ℝ := ∑ i, X i
  have hX (i : ι) : MemLp (X i) 2 P := (memLp_const (1 : ℝ)).indicator (hA i).nullMeasurableSet
  have hN_apply (ω : Ω) : N ω = ∑ i, X i ω := Finset.sum_apply _ _ _
  have hN : MemLp N 2 P := by
    rw [funext hN_apply]
    exact memLp_finsetSum Finset.univ (fun i _ => hX i)
  have hx_nonneg (i : ι) (ω : Ω) : 0 ≤ X i ω :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have hn_nonneg (ω : Ω) : 0 ≤ N ω := by
    rw [hN_apply]
    exact Finset.sum_nonneg fun i _ => hx_nonneg i ω
  have hXvar (i : ι) : variance (X i) P ≤ ∫ ω, X i ω ∂P := by
    have hsq : X i ^ 2 = X i := by
      ext ω
      by_cases h : ω ∈ A i <;> simp [X, h]
    simpa only [hsq] using variance_le_expectation_sq (hX i).aestronglyMeasurable
  have hi (i j : ι) (hij : i ≠ j) : IndepFun (X i) (X j) P := by
    have h : IndepSet (A i) (A j) P :=
      (indepSet_iff_measure_inter_eq_mul (hA i) (hA j) P).2 (hind hij)
    exact indep_of_indep_of_le h
      (MeasurableSpace.comap_indicator_const_le_generateFrom_singleton (A i) (1 : ℝ))
      (MeasurableSpace.comap_indicator_const_le_generateFrom_singleton (A j) (1 : ℝ))
  have hvar : variance N P ≤ ∫ ω, N ω ∂P := by
    have hv : variance N P = ∑ i, variance (X i) P :=
      IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hi i j hij)
    rw [hv]
    simp_rw [hN_apply]
    rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    exact Finset.sum_le_sum fun i _ => hXvar i
  let m := ∫ ω, N ω ∂P
  have hm : 0 ≤ m := integral_nonneg hn_nonneg
  have hMreal : 0 < (P M).toReal := ENNReal.toReal_pos hM.ne' (measure_ne_top P M)
  have hmean : m ≤ 1 / (P M).toReal := by
    rcases hm.eq_or_lt with heq | hmpos
    · rw [← heq]
      positivity
    have hsubset : M ⊆ {ω | m ≤ |N ω - m|} := by
      intro ω hω
      have hzero : N ω = 0 := by
        rw [hN_apply]
        exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (hmiss i hω) _
      simp only [mem_ofPred_eq, hzero, zero_sub, abs_neg, abs_of_nonneg hm, le_refl]
    have hcheb := (measure_mono hsubset).trans (meas_ge_le_variance_div_sq hN hmpos)
    have hratio : (P M).toReal ≤ m / m ^ 2 := by
      calc
        _ ≤ (ENNReal.ofReal (variance N P / m ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        _ = variance N P / m ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
        _ ≤ m / m ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    have hcancel : m / m ^ 2 = 1 / m := by field_simp [hmpos.ne']
    rw [hcancel] at hratio
    exact (le_div_iff₀ hMreal).2 (by simpa only [mul_comm] using (le_div_iff₀ hmpos).1 hratio)
  change (∫⁻ ω, ENNReal.ofReal (∑ i, X i ω) ∂P) ≤ _
  simp_rw [← hN_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (hN.integrable (by norm_num))
    (Filter.Eventually.of_forall hn_nonneg)]
  exact ENNReal.ofReal_le_ofReal hmean

end FPPLattice

end
