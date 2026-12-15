/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Balls
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.MeasureExistsIsPathWalkCostLtLe

/-! Almost-sure finite cost balls and attainment for every restriction of the edge set.
The finite minimization argument is adapted from the ambient-lattice proof.
Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Geodesics/Basic.lean
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem cor_exists_length_cutoff {ω : Config 1} {a : ℝ} (ha : 0 < a) {u : Vertex 1}
    (hω : ∀ᶠ n : ℕ in atTop, ∀ (v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      p.IsPath → n ≤ p.length → a * n ≤ walkCost ω p) (s : ℝ) :
    ∃ n : ℕ, ∀ (v : Vertex 1) (p : (latticeGraph 1).Walk u v),
      p.IsPath → (walkCost ω p : ℝ) ≤ s → p.length < n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω
  let n : ℕ := max n₀ (⌈s / a⌉₊ + 1)
  have hn : s / a < n := calc
    s / a ≤ ⌈s / a⌉₊ := Nat.le_ceil _
    _ < ⌈s / a⌉₊ + 1 := lt_add_one _
    _ ≤ n := by exact_mod_cast le_max_right n₀ (⌈s / a⌉₊ + 1)
  rw [div_lt_iff₀ ha, mul_comm] at hn
  exact ⟨n, fun v p hp hc => lt_of_not_ge fun hl =>
    (hn.not_ge (le_trans (hn₀ n (le_max_left _ _) v p hp hl) hc))⟩

private theorem cor_exists_restricted_geodesic {ω : Config 1} {a : ℝ} (ha : 0 < a)
    {A : Set (Edge 1)} {u v : Vertex 1}
    (hω : ∀ᶠ n : ℕ in atTop, ∀ (z : Vertex 1) (p : (latticeGraph 1).Walk u z),
      p.IsPath → n ≤ p.length → a * n ≤ walkCost ω p)
    (q : (latticeGraph 1).Walk u v) (hq : corWalkIn A q) :
    ∃ p : (latticeGraph 1).Walk u v, p.IsPath ∧ corWalkIn A p ∧
      (walkCost ω p : ℝ≥0∞) = corTimeIn A ω u v := by
  classical
  obtain ⟨n, hn⟩ := cor_exists_length_cutoff ha hω (walkCost ω q)
  let candidates := ((latticeGraph 1).finsetWalkLengthLT n u v).filter
    (fun p => corWalkIn A p ∧ p.IsPath)
  have hreduce (r : (latticeGraph 1).Walk u v) (hr : corWalkIn A r)
      (hc : walkCost ω r ≤ walkCost ω q) : r.bypass ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨mem_finsetWalkLengthLT_iff.mpr ?_, hr.bypass, r.bypass_isPath⟩
    exact hn v r.bypass r.bypass_isPath (by exact_mod_cast (walkCost_bypass_le ω r).trans hc)
  have hqMem := hreduce q hq le_rfl
  obtain ⟨p, hpMem, hmin⟩ := candidates.exists_min_image (walkCost ω) ⟨_, hqMem⟩
  have hp := (Finset.mem_filter.mp hpMem).2
  refine ⟨p, hp.2, hp.1, le_antisymm (le_iInf₂ fun r hr => ?_)
    (corTimeIn_le_walkCost ω hp.1)⟩
  apply ENNReal.coe_le_coe.mpr
  by_cases hc : walkCost ω r ≤ walkCost ω q
  · exact (hmin _ (hreduce r hr hc)).trans (walkCost_bypass_le ω r)
  · exact ((hmin _ hqMem).trans (walkCost_bypass_le ω q)).trans (le_of_not_ge hc)

theorem ae_cor_cost_ball_finite_and_timeIn_attained
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (h0 : F {0} < ENNReal.ofReal (bondCriticalProb 1))
    (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) :
    ∀ᵐ ω ∂P,
      (∀ (u : Vertex 1) (s : ℝ), {v | (passageTime ω u v : ℝ) ≤ s}.Finite) ∧
      ∀ (A : Set (Edge 1)) (u v : Vertex 1), corTimeIn A ω u v < ⊤ →
        ∃ γ : (latticeGraph 1).Walk u v,
          γ.IsPath ∧ corWalkIn A γ ∧ (walkCost ω γ : ℝ≥0∞) = corTimeIn A ω u v := by
  obtain ⟨a, C, ha, hC, hK⟩ := measure_exists_isPath_walkCost_lt_le (m := 1) le_rfl F h0
  filter_upwards [Infra.Geodesics.ae_eventually_le_walkCost_of_kesten hC hK P hP] with ω hω
  constructor
  · intro u s
    obtain ⟨n, hn⟩ := cor_exists_length_cutoff ha (hω u) s
    refine (Infra.Percolation.finite_setOf_dist_le (Infra.Percolation.latticeGraph_connected 1) u
      n).subset
      fun v hv => ?_
    change (passageTime ω u v : ℝ) ≤ s at hv
    obtain ⟨p, hp, heq⟩ := Infra.Geodesics.exists_isPath_walkCost_eq_passageTime ha (hω u) v
    exact (SimpleGraph.dist_le p).trans (hn v p hp (by simpa only [heq] using hv)).le
  · intro A u v ht
    obtain ⟨q, hq⟩ := iInf_lt_iff.mp ht
    obtain ⟨hq, _⟩ := iInf_lt_iff.mp hq
    exact cor_exists_restricted_geodesic ha (hω u) q hq

end FPPLattice
