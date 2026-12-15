/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.MeasureExistsIsPathWalkCostLtLe

/-!
Almost-sure attainment of strip passage times. Kesten's estimate bounds long cheap paths in the
ambient lattice. Within the strip, loop erasure reduces the minimization to finitely many paths.
The finite minimization argument is adapted to the strip from the ambient-lattice proof.
Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Geodesics/Basic.lean
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem exists_isStripWalk_isPath_walkCost_eq_stripTime {ω : Config 1}
    {s : ℝ} (hs : 0 < s) {a b : ℤ} {u v : Vertex 1}
    (hω : ∀ᶠ n in atTop, ∀ (z : Vertex 1) (p : (latticeGraph 1).Walk u z),
      p.IsPath → n ≤ p.length → s * n ≤ walkCost ω p)
    (q : (latticeGraph 1).Walk u v) (hq : IsStripWalk a b q) :
    ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
      (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v := by
  classical
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω
  let n : ℕ := max n₀ (⌈(walkCost ω q : ℝ) / s⌉₊ + 1)
  have hqn : (walkCost ω q : ℝ) < s * n := by
    have hdiv : (walkCost ω q : ℝ) / s < n :=
      calc
        (walkCost ω q : ℝ) / s ≤ ⌈(walkCost ω q : ℝ) / s⌉₊ := Nat.le_ceil _
        _ < ⌈(walkCost ω q : ℝ) / s⌉₊ + 1 := lt_add_one _
        _ ≤ n := by exact_mod_cast le_max_right _ _
    rwa [div_lt_iff₀ hs, mul_comm] at hdiv
  have hlong := hn₀ n (le_max_left _ _) v
  let candidates := ((latticeGraph 1).finsetWalkLengthLT n u v).filter
    (fun p => IsStripWalk a b p ∧ p.IsPath)
  have hreduce (r : (latticeGraph 1).Walk u v) (hr : IsStripWalk a b r) :
      r.bypass ∈ candidates ∨ (walkCost ω q : ℝ) < walkCost ω r := by
    by_cases hlen : r.bypass.length < n
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨mem_finsetWalkLengthLT_iff.mpr hlen, hr.bypass, r.bypass_isPath⟩)
    · refine Or.inr (hqn.trans_le ((hlong _ r.bypass_isPath (not_lt.mp hlen)).trans ?_))
      exact_mod_cast walkCost_bypass_le ω r
  have hqMem : q.bypass ∈ candidates := (hreduce q hq).resolve_right (lt_irrefl _)
  obtain ⟨p, hpMem, hmin⟩ := candidates.exists_min_image (walkCost ω) ⟨_, hqMem⟩
  have hp := (Finset.mem_filter.mp hpMem).2
  refine ⟨p, hp.1, hp.2, le_antisymm (le_iInf₂ fun r hr => ?_)
    (stripTime_le_walkCost a b ω p hp.1)⟩
  apply ENNReal.coe_le_coe.mpr
  rcases hreduce r hr with hmem | hcost
  · exact (hmin _ hmem).trans (walkCost_bypass_le ω r)
  · refine ((hmin _ hqMem).trans (walkCost_bypass_le ω q)).trans ?_
    exact_mod_cast hcost.le

/-- Geodesics exist in the strip (lattice.tex l.134), almost surely simultaneously for all strips
and all pairs of strip vertices. -/
theorem ae_exists_isStripWalk_isPath_walkCost_eq_stripTime (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (h0 : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) :
    ∀ᵐ ω ∂P, ∀ a b : ℤ, a + 2 ≤ b → ∀ u v : Vertex 1, InStrip a b u → InStrip a b v →
      ∃ p : (latticeGraph 1).Walk u v, IsStripWalk a b p ∧ p.IsPath ∧
        (walkCost ω p : ℝ≥0∞) = stripTime a b ω u v := by
  obtain ⟨s, C, hs, hC, hK⟩ := measure_exists_isPath_walkCost_lt_le (m := 1) le_rfl F h0
  filter_upwards [Infra.Geodesics.ae_eventually_le_walkCost_of_kesten hC hK P hP]
    with ω hω a b hab u v hu hv
  obtain ⟨q, hq, _, _⟩ := exists_isStripWalk_isPath_length_le hab hu hv
  exact exists_isStripWalk_isPath_walkCost_eq_stripTime hs (hω u) q hq

end FPPLattice
