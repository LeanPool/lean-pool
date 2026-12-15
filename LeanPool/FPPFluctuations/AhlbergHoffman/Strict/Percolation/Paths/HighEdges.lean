/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SuccPred.Int
public import Mathlib.LinearAlgebra.Matrix.Rank
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Percolation.Weights.Indicators
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Percolation.Weights.Levels
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.CriticalLowerBound
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.LatticeBridge

/-! # Long self-avoiding paths have a positive density of high edges -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Percolation

/-- Harris's lower bound in the extended nonnegative reals. -/
theorem half_le_ofReal_bondCriticalProb :
    (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) := by
  have hh : (1 / 2 : ℝ) ≤ CurvatureVariance.bondCriticalProb 1 := by
    rw [bondCriticalProb_eq_criticalProb]
    exact half_le_criticalProb_Z2_holds
  simpa using ENNReal.ofReal_le_ofReal hh

/-- High-edge density, uniformly over all lengths and finite starting sets. -/
theorem measure_longPaths_fewHigh_le
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    ∃ bHi : ℝ≥0, weightEssInf F < bHi ∧ F (Iic bHi) < (1 / 2 : ℝ≥0∞) ∧
      ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧
        ∀ (P : Measure Config) [IsProbabilityMeasure P], IsIIDWeights P F →
          ∀ (V : Finset (ℤ × ℤ)) (m : ℕ), 1 ≤ m →
            P {ω | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
              γ.IsPath ∧ m ≤ γ.length ∧
              ((γ.darts.filter fun d => bHi < ω ⟨d.edge, d.edge_mem⟩).length : ℝ)
                < θ * γ.length} ≤
              ENNReal.ofReal (C * V.card * Real.exp (-c * m)) := by
  obtain ⟨b, hb, hFb⟩ := exists_high_level F hAtom
  have h0 : (F.map (highWeight b)) {0} <
      ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) := by
    rw [map_highWeight_zero]
    exact hFb.trans_le half_le_ofReal_bondCriticalProb
  obtain ⟨θ, c, C, hθ, hc, hC, hbound⟩ := measure_longPaths_cost_lt_le (F.map (highWeight b)) h0
  refine ⟨b, hb, hFb, θ, c, C, hθ, hc, hC, fun P _ hP V m hm => ?_⟩
  let T : Config → Config := fun ω e => highWeight b (ω e)
  have hT : Measurable T := measurable_pi_iff.2 fun e =>
    (measurable_highWeight b).comp (measurable_pi_apply e)
  have hsub : {ω : Config | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
      γ.IsPath ∧ m ≤ γ.length ∧
      ((γ.darts.filter fun d => b < ω ⟨d.edge, d.edge_mem⟩).length : ℝ) < θ * γ.length} ⊆
      T ⁻¹' {ω : Config | ∃ x ∈ V, ∃ y : ℤ × ℤ, ∃ γ : grid.Walk x y,
        γ.IsPath ∧ m ≤ γ.length ∧ (walkCost ω γ : ℝ) < θ * γ.length} := by
    rintro ω ⟨x, hx, y, γ, hγ, hlen, hcount⟩
    refine ⟨x, hx, y, γ, hγ, hlen, ?_⟩
    change (walkCost (fun e => highWeight b (ω e)) γ : ℝ) < θ * γ.length
    rw [walkCost_highWeight]
    exact_mod_cast hcount
  calc P _ ≤ P (T ⁻¹' _) := measure_mono hsub
    _ ≤ (P.map T) _ := Measure.le_map_apply hT.aemeasurable _
    _ ≤ _ := hbound (P.map T) (isIIDWeights_map_coordinates P F hP _ (measurable_highWeight b)) V m
      hm

end AhlbergHoffman.Strict.Percolation
