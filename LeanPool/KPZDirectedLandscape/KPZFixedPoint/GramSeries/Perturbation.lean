/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.RankOneFamily
public import LeanPool.KPZDirectedLandscape.Fredholm.Core.Defs
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.Coefficients
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.IntegralBinet
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.SumFamilies
import LeanPool.KPZDirectedLandscape.Fredholm.Core.Series
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The contribution of nonempty perturbation selections to the Fredholm determinant. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem rankOne_term_difference_le {X Θ Ψ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Ψ]
    (μ : Measure X) [SigmaFinite μ] (f : RankOneFamily X Θ) (d : RankOneFamily X Ψ)
    (hf : RankOneIntegrable μ f) (hd : RankOneIntegrable μ d)
    (L K : Fredholm.Kernel ℝ μ) (hL : L.val = rankOneKernel f)
    (hK : K.val = rankOneKernel f + rankOneKernel d) (k : ℕ) :
    ‖Fredholm.term K k - Fredholm.term L k‖ ≤
      (rankOneMass μ f + rankOneMass μ d) ^ k / (k.factorial : ℝ) -
        rankOneMass μ f ^ k / (k.factorial : ℝ) := by
  by_cases hk : k = 0
  · subst k
    simp only [Fredholm.term_zero, sub_self, norm_zero, pow_zero, le_rfl]
  let s := rankOneSumFamily f d
  let l := rankOneLeftFamily f d
  have hs := rankOneSumFamily_integrable hf hd
  have hl := rankOneLeftFamily_integrable hf hd
  let := hs.sigmaFinite_law
  let ν := Fredholm.tupleMeasure s.law k
  let : SigmaFinite ν := by
    dsimp only [ν, Fredholm.tupleMeasure]
    infer_instance
  let S := rankOneLeftTuples Θ Ψ k
  let ν' := ν.restrict Sᶜ
  let : SigmaFinite ν' := by
    change SigmaFinite (ν.restrict Sᶜ)
    infer_instance
  let ρ := Fredholm.tupleMeasure μ k
  let c : ℝ := k.factorial
  have hc : 0 < c := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have he (z : Fin k → X) :
      (∫ t, rankOneEvalProduct s t z ∂ν') =
        c * (Fredholm.minor K.val z - Fredholm.minor L.val z) := by
    have hfull := rankOne_parameter_binet hs z
    have hbase := rankOne_parameter_binet hl z
    have hset : MeasurableSet S := rankOneLeftTuples_measurable k
    have hsplit := setIntegral_compl hset hfull.1
    change (∫ t, rankOneEvalProduct s t z ∂ν') =
      (∫ t, rankOneEvalProduct s t z ∂ν) - (∫ t, rankOneEvalProduct s t z ∂ν.restrict S) at hsplit
    have hr : ν.restrict S = Fredholm.tupleMeasure l.law k :=
      rankOneLeftTuples_restrict f d hf hd
    rw [hsplit, hr]
    change (∫ t, rankOneEvalProduct s t z ∂Fredholm.tupleMeasure s.law k) -
      (∫ t, rankOneEvalProduct l t z ∂Fredholm.tupleMeasure l.law k) = _
    rw [hfull.2, hbase.2, rankOneSumFamily_kernel hf hd, rankOneLeftFamily_kernel, hK, hL, mul_sub]
  have hw : (∫ t, (∏ i, rankOneWeight μ s (t i)) ∂ν') =
      (rankOneMass μ f + rankOneMass μ d) ^ k - rankOneMass μ f ^ k :=
    (rankOne_mixed_mass hf hd k).trans (rankOne_mixed_powers _ _ k)
  have hmaj := (rankOne_iterated_integral_abs_le μ s hs ν' Measure.restrict_le_self).2
  simp_rw [he, norm_mul, Real.norm_of_nonneg hc.le, integral_const_mul, hw] at hmaj
  have habs : (∫ z, ‖Fredholm.minor K.val z - Fredholm.minor L.val z‖ ∂ρ) ≤
      (rankOneMass μ f + rankOneMass μ d) ^ k - rankOneMass μ f ^ k :=
    le_of_mul_le_mul_left hmaj hc
  change ‖((-1 : ℝ) ^ k / c) * (∫ z, Fredholm.minor K.val z ∂ρ) -
    ((-1 : ℝ) ^ k / c) * (∫ z, Fredholm.minor L.val z ∂ρ)‖ ≤ _
  rw [← mul_sub, ← integral_sub (K.property.integrable_minor k) (L.property.integrable_minor k)]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg hc.le,
    one_div_mul_eq_div, ← sub_div]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans habs) hc.le

theorem detOneSub_rankOne_difference_le {X Θ Ψ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Ψ]
    (μ : Measure X) [SigmaFinite μ] (f : RankOneFamily X Θ) (d : RankOneFamily X Ψ)
    (hf : RankOneIntegrable μ f) (hd : RankOneIntegrable μ d)
    (L K : Fredholm.Kernel ℝ μ) (hL : L.val = rankOneKernel f)
    (hK : K.val = rankOneKernel f + rankOneKernel d) :
    |Fredholm.detOneSub K - Fredholm.detOneSub L| ≤
      Real.exp (rankOneMass μ f) * (Real.exp (rankOneMass μ d) - 1) := by
  let a := rankOneMass μ f
  let b := rankOneMass μ d
  let p (k : ℕ) := (a + b) ^ k / (k.factorial : ℝ)
  let q (k : ℕ) := a ^ k / (k.factorial : ℝ)
  have hp : Summable p := NormedSpace.expSeries_div_summable _
  have hq : Summable q := NormedSpace.expSeries_div_summable _
  have h (k : ℕ) : ‖Fredholm.term K k - Fredholm.term L k‖ ≤ p k - q k :=
    rankOne_term_difference_le μ f d hf hd L K hL hK k
  have hn := Summable.of_nonneg_of_le (fun k => norm_nonneg (Fredholm.term K k - Fredholm.term L k))
    h (hp.sub hq)
  rw [← Real.norm_eq_abs, Fredholm.detOneSub, Fredholm.detOneSub, ←
    (Fredholm.summable_norm_term K).of_norm.tsum_sub (Fredholm.summable_norm_term L).of_norm]
  calc
    _ ≤ ∑' k, ‖Fredholm.term K k - Fredholm.term L k‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k, (p k - q k) := hn.tsum_le_tsum h (hp.sub hq)
    _ = Real.exp (a + b) - Real.exp a := by
      rw [hp.tsum_sub hq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ = _ := by rw [Real.exp_add, mul_sub, mul_one]

end KPZDirectedLandscape.KPZFixedPoint
