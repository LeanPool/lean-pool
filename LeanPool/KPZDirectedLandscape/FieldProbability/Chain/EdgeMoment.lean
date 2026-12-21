/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Moments of maxima over finite sets of edges, including the empty edge set. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open MeasureTheory
open scoped BigOperators ENNReal NNReal

/-- The greatest increment over the chosen edges at a given sample. -/
@[expose] noncomputable def fieldEdgeMax {S Ω : Type*} (E : Finset (S × S))
    (U : S → Ω → ℝ) (ω : Ω) : ℝ≥0 :=
  E.sup (fun e => nndist (U e.1 ω) (U e.2 ω))

theorem measurable_fieldEdgeMax {S Ω : Type*} [MeasurableSpace Ω]
    (E : Finset (S × S)) {U : S → Ω → ℝ} (hU : ∀ x, Measurable (U x)) :
    Measurable (fieldEdgeMax E U) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact measurable_const
  | @insert e E he ih =>
      convert (Measurable.nndist (hU e.1) (hU e.2)).sup ih using 1
      funext ω
      exact Finset.sup_insert

theorem measurable_fieldMomentPower {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ≥0} (hf : Measurable f) {p : ℝ} (hp : 0 ≤ p) :
    Measurable (fun ω => (↑(f ω ^ p) : ℝ≥0∞)) :=
  ((NNReal.continuous_rpow_const hp).measurable.comp hf).coe_nnreal_ennreal

theorem fieldMomentPower_sup_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0)
    {p : ℝ} (hp : 0 < p) : (s.sup f) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NNReal.zero_rpow hp.ne']
  | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      rcases le_total (f i) (s.sup f) with h | h
      · rw [max_eq_right h]
        exact ih.trans (le_add_of_nonneg_left (zero_le))
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (zero_le)

/-- The edge cardinality enters the upper bound once. -/
theorem lintegral_fieldEdgeMax_pow_le {S Ω : Type*} [MetricSpace S] [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Finset (S × S)) (U : S → Ω → ℝ) (hU : ∀ x, Measurable (U x))
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (A r : ℝ≥0)
    (hA : ∀ x y, ∫⁻ ω, (↑(nndist (U x ω) (U y ω) ^ p) : ℝ≥0∞) ∂μ ≤
      (↑(A * nndist x y ^ q) : ℝ≥0∞))
    (hr : ∀ e ∈ E, nndist e.1 e.2 ≤ r) :
    ∫⁻ ω, (↑(fieldEdgeMax E U ω ^ p) : ℝ≥0∞) ∂μ ≤
      (↑((E.card : ℝ≥0) * (A * r ^ q)) : ℝ≥0∞) := by
  calc
    _ ≤ ∫⁻ ω, ∑ e ∈ E, (↑(nndist (U e.1 ω) (U e.2 ω) ^ p) : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe]
      exact fieldMomentPower_sup_le_sum E _ hp
    _ = ∑ e ∈ E, ∫⁻ ω, (↑(nndist (U e.1 ω) (U e.2 ω) ^ p) : ℝ≥0∞) ∂μ := by
      exact lintegral_finsetSum E fun e _ =>
        measurable_fieldMomentPower ((hU e.1).nndist (hU e.2)) hp.le
    _ ≤ ∑ _e ∈ E, (↑(A * r ^ q) : ℝ≥0∞) := by
      refine Finset.sum_le_sum fun e he => (hA e.1 e.2).trans ?_
      exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow (hr e he) hq)
        zero_le)
    _ = _ := by
      rw [← ENNReal.ofNNReal_finsetSum, Finset.sum_const, nsmul_eq_mul]

end KPZDirectedLandscape.FieldProbability
