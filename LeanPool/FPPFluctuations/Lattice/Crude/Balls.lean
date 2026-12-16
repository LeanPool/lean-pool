/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.MinWeight
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Balls
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.MeasureExistsIsPathWalkCostLtLe
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ThmD
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Bounded strip balls are finite by comparison with the ambient passage time. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

/-- Bounded strip balls are finite, simultaneously for every strip. -/
theorem ae_finite_stripBall (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) :
    ∀ᵐ ω ∂P, ∀ (a b : ℤ) (x : Vertex 1) (r : ℝ≥0∞), r < ⊤ →
      {y | stripTime a b ω x y ≤ r}.Finite := by
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨s, C, hs, hC, hK⟩ := measure_exists_isPath_walkCost_lt_le (m := 1) le_rfl F hW.2
  filter_upwards [Infra.Geodesics.ae_eventually_le_walkCost_of_kesten hC hK P hP] with ω hω
  intro a b x r hr
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hω x)
  obtain ⟨m, hm⟩ := exists_nat_gt (r.toReal / s)
  let n := max n₀ m
  have hn : r.toReal < s * (n : ℝ) :=
    (by linarith only [(div_lt_iff₀ hs).mp hm] : r.toReal < s * (m : ℝ)).trans_le
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right n₀ m) hs.le)
  refine (Infra.Percolation.finite_setOf_dist_le (Infra.Percolation.latticeGraph_connected 1) x
    n).subset
    fun y hy => ?_
  obtain ⟨γ, hg, he⟩ := Infra.Geodesics.exists_isPath_walkCost_eq_passageTime hs (hω x) y
  have hc := ENNReal.toReal_mono hr.ne ((passageTime_le_stripTime a b ω x y).trans hy)
  rw [ENNReal.coe_toReal, ← he] at hc
  refine (SimpleGraph.dist_le γ).trans (le_of_not_gt (fun h => ?_))
  exact hn.not_ge ((hn₀ n (le_max_left _ _) y γ hg h.le).trans hc)

end FPPLattice
