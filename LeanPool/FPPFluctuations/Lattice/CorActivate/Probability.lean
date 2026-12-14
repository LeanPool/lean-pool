/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorFill.Independence
import LeanPool.FPPFluctuations.Lattice.CorFill.Refill
import LeanPool.FPPFluctuations.Lattice.CorChart.Tube
import LeanPool.FPPFluctuations.Lattice.CorChart.Refill
import LeanPool.FPPFluctuations.Lattice.FKG
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Real

/-! Conditional probability of a fast crossing together with the fine tests
and the exclusion of two cheap disjoint paths. -/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

private theorem corActivate_exp_gap {q : ℝ} (hq : 10 ≤ q) :
    Real.exp (-(6 / 5 * q)) + Real.exp (-(17 / 10 * q)) ≤
      (98 / 100) * Real.exp (-(11 / 10 * q)) := by
  have h₁ := Real.add_one_le_exp (q / 10)
  have h₂ := Real.add_one_le_exp (3 * q / 5)
  have h₃ : Real.exp (-(q / 10)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff_of_pos_left one_pos (Real.exp_pos _)
      (by norm_num)]
    linarith only [h₁, hq]
  have h₄ : Real.exp (-(3 * q / 5)) ≤ 1 / 7 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff_of_pos_left one_pos (Real.exp_pos _)
      (by norm_num)]
    linarith only [h₂, hq]
  rw [show -(6 / 5 * q) = -(11 / 10 * q) + -(q / 10) by ring,
    show -(17 / 10 * q) = -(11 / 10 * q) + -(3 * q / 5) by ring,
    Real.exp_add, Real.exp_add, ← mul_add, mul_comm (98 / 100)]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₃, h₄]) (Real.exp_nonneg _)

/-- Subtract failed avoidance and disjoint crossings after applying Harris to
the fast and upper events. Independence is needed only for fast and avoidance. -/
theorem corActivate_measure_inter_tests {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {q : ℝ} (hq : 10 ≤ q) {E V W Q : Set (Config 1)}
    (hE : MeasurableSet E) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hQ : MeasurableSet Q) (hEd : IsLowerSet E) (hVd : IsLowerSet V)
    (hWE : IndepSet W E P)
    (he : ENNReal.ofReal (Real.exp (-(11 / 10 * q))) ≤ P E)
    (hv : (99 / 100 : ℝ≥0∞) ≤ P V) (hw : (99 / 100 : ℝ≥0∞) ≤ P W)
    (hb : P Q ≤ ENNReal.ofReal (Real.exp (-(17 / 10 * q)))) :
    ENNReal.ofReal (Real.exp (-(6 / 5 * q))) ≤ P (((E ∩ V) ∩ W) \ Q) := by
  have he' : Real.exp (-(11 / 10 * q)) ≤ P.real E := by
    simpa only [Measure.real, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono (measure_ne_top P E) he
  have hv' : (99 / 100 : ℝ) ≤ P.real V := by
    simpa only [Measure.real, ENNReal.toReal_div, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (measure_ne_top P V) hv
  have hw' : (99 / 100 : ℝ) ≤ P.real W := by
    simpa only [Measure.real, ENNReal.toReal_div, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (measure_ne_top P W) hw
  have hb' : P.real Q ≤ Real.exp (-(17 / 10 * q)) := by
    simpa only [Measure.real, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hH : P.real E * P.real V ≤ P.real (E ∩ V) := by
    simpa only [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono
      (measure_ne_top P _) (measure_mul_measure_le_measure_inter_of_isLowerSet hP hEd hVd hE hV)
  have hi : P.real (E ∩ W) = P.real E * P.real W := by
    simpa only [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal
      ((indepSet_iff_measure_inter_eq_mul hE hW P).mp hWE.symm)
  have hd : P.real (E \ W) = P.real E - P.real E * P.real W := by
    have hs := measureReal_inter_add_sdiff (μ := P) (s := E) hW
    rw [hi] at hs
    linarith only [hs]
  have hlose : P.real ((E ∩ V) \ W) ≤ P.real (E \ W) :=
    measureReal_mono (sdiff_subset_sdiff inter_subset_left subset_rfl)
  have hsplit := measureReal_inter_add_sdiff (μ := P) (s := E ∩ V) hW
  have hsplitQ := measureReal_inter_add_sdiff (μ := P) (s := (E ∩ V) ∩ W) hQ
  have hQ' : P.real (((E ∩ V) ∩ W) ∩ Q) ≤ P.real Q := measureReal_mono inter_subset_right
  have hl : Real.exp (-(6 / 5 * q)) ≤ P.real (((E ∩ V) ∩ W) \ Q) := by
    linarith only [corActivate_exp_gap hq, hb', hH, hd, hlose, hsplit, hsplitQ, hQ',
      mul_le_mul_of_nonneg_left hv' (measureReal_nonneg (μ := P) (s := E)),
      mul_le_mul_of_nonneg_left hw' (measureReal_nonneg (μ := P) (s := E)),
      mul_le_mul_of_nonneg_left he' (by norm_num : 0 ≤ (98 / 100 : ℝ))]
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)] using
    ENNReal.ofReal_le_ofReal hl

theorem corActivate_measure_refill_tests {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {μ : PtNorm 1} {k N : ℤ} {x : Vertex 1} {r s : ℕ} {h u q : ℝ} {ω : Config 1}
    (hω : corGood P μ k N x r s h u ω) (hq : 10 ≤ q)
    {A : Set (Edge 1)} {v w : Vertex 1} {budget : ℝ}
    {Q : Set (Config 1)} (hmQ : MeasurableSet Q)
    (he : ENNReal.ofReal (Real.exp (-(11 / 10 * q))) ≤ P (corCheapPath A v w budget))
    (hv : (99 / 100 : ℝ≥0∞) ≤ P {ξ | corFineUpper μ k N x r u ξ})
    (hb : P Q ≤ ENNReal.ofReal (Real.exp (-(17 / 10 * q)))) :
    ENNReal.ofReal (Real.exp (-(6 / 5 * q))) ≤
      P (((corCheapPath A v w budget ∩ {ξ | corFineUpper μ k N x r u ξ}) ∩
        {ξ | corFineLower μ k N x r s h A (corRefill (corFillEdges k N x r) ω ξ)}) \ Q) := by
  have hW : MeasurableSet
      {ξ | corFineLower μ k N x r s h A (corRefill (corFillEdges k N x r) ω ξ)} :=
    (measurableSet_corFineLower ..).preimage
      ((measurable_corRefill _).comp (measurable_const.prodMk measurable_id))
  refine corActivate_measure_inter_tests hP hq (measurableSet_corCheapPath ..)
    (measurableSet_corFineUpper ..) hW hmQ
    (fun _ _ hle => mem_corCheapPath_of_le (fun e _ => hle e)) ?_ ?_ he hv
    (corGood_measure_avoidance_ge hω) hb
  · intro ξ ζ hle hζ v hvbox w hwbox hvs hws
    exact mem_corCheapPath_of_le (fun e _ => hle e) (hζ v hvbox w hwbox hvs hws)
  · refine corFill_indepSet_avoidance F P hP μ k N x r s h ω A
      (measurableSet_corCheapPath ..) ?_
    intro ξ ζ heq
    exact ⟨mem_corCheapPath_of_le (fun e hm => (heq e hm).ge),
      mem_corCheapPath_of_le (fun e hm => (heq e hm).le)⟩

end FPPLattice
