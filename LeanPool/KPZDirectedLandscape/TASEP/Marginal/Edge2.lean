/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints
public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Marginal.Edge
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.Exhaustion
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.LowerSupport
import LeanPool.KPZDirectedLandscape.TASEP.Schutz.Transition

/-! The fixed-edge BFPS sum is the Schütz singleton probability. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem bfps_edge_singleton {N : ℕ} (t : ℝ≥0) (y x : Config N) :
    (∑' A : ParticleArray N, if arrayInterlaces A ∧ arrayEdge A = x.val then
      arrayTerminalWeight (bfpsTerminal t y) A else 0) = (law t y).real {x} := by
  obtain ⟨L₀, hL₀⟩ := exists_bfps_common_floor y
  obtain ⟨L₁, hL₁⟩ := (Set.finite_range x.val).bddBelow
  let L := min L₀ L₁
  have hy : ∀ j : Fin N, L ≤ y.val j - (N : ℤ) := fun j => (min_le_left _ _).trans (hL₀ j)
  have hx : ∀ j : Fin N, L ≤ x.val j :=
    fun j => (min_le_right _ _).trans (hL₁ (Set.mem_range_self j))
  have hi := tendsto_bfps_rectangle_sum t y L (fun A => arrayEdge A = x.val) hy
  have hr := tendsto_bfps_relaxed_rectangle_sum t y x L hx
  have he (U : ℤ) :
      (∑ A ∈ rectangleArrays N L U with arrayEdge A = x.val ∧ arrayRelaxed A,
        arrayTerminalWeight (bfpsTerminal t y) A) =
      ∑ A ∈ rectangleArrays N L U with arrayInterlaces A ∧ arrayEdge A = x.val,
        arrayTerminalWeight (bfpsTerminal t y) A := by
    rw [← bfps_sum_interlacing_eq_sum_relaxed t y x L U]
    simp only [and_comm]
  have hm : _ = schutzDet t y x.val := tendsto_nhds_unique hi (hr.congr (fun U => by
    convert he U using 3))
  calc
    _ = _ := (tsum_congr fun A => by
      by_cases h : arrayInterlaces A ∧ arrayEdge A = x.val
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]).trans hm
    _ = _ := (schutz_transition t y x).symm

end KPZDirectedLandscape.TASEP
