/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Contact.Defs.Basic
import LeanPool.FPPFluctuations.Curvature.Contact.Defs.API
import LeanPool.FPPFluctuations.Curvature.Contact.Monge.Crossing
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.Planar.StripCrossing
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Monge and finiteness for the strip costs of planar.tex, lines 291–309. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph
open scoped NNReal ENNReal

private theorem corTimeIn_add_corTimeIn_le_of_mem_support {A : Set (Edge 1)} (ω : Config 1)
    {u u' v v' z : Vertex 1} (p : (latticeGraph 1).Walk u v')
    (q : (latticeGraph 1).Walk u' v) (hp : corWalkIn A p) (hq : corWalkIn A q)
    (hzp : z ∈ p.support) (hzq : z ∈ q.support) :
    corTimeIn A ω u v + corTimeIn A ω u' v' ≤
      (walkCost ω p : ℝ≥0∞) + (walkCost ω q : ℝ≥0∞) := by
  classical
  have htakep : corWalkIn A (p.takeUntil z hzp) :=
    fun d hd => hp d (p.darts_takeUntil_subset_darts hzp hd)
  have hdropp : corWalkIn A (p.dropUntil z hzp) :=
    fun d hd => hp d (p.darts_dropUntil_subset_darts hzp hd)
  have htakeq : corWalkIn A (q.takeUntil z hzq) :=
    fun d hd => hq d (q.darts_takeUntil_subset_darts hzq hd)
  have hdropq : corWalkIn A (q.dropUntil z hzq) :=
    fun d hd => hq d (q.darts_dropUntil_subset_darts hzq hd)
  calc
    _ ≤ (walkCost ω ((p.takeUntil z hzp).append (q.dropUntil z hzq)) : ℝ≥0∞) +
        (walkCost ω ((q.takeUntil z hzq).append (p.dropUntil z hzp)) : ℝ≥0∞) :=
      add_le_add (corTimeIn_le_walkCost ω (htakep.append hdropq))
        (corTimeIn_le_walkCost ω (htakeq.append hdropp))
    _ = _ := by
      conv_rhs => rw [← p.take_spec hzp, ← q.take_spec hzq]
      simp only [walkCost_append, ENNReal.coe_add]
      ac_rfl

/-- `b:monge` (pl:305–309), in every chart: crossings in opposite orders meet. -/
theorem stripCost_add_stripCost_le_of_lt {k N : ℤ} (hk : |k| ≤ 1) (hN : 1 ≤ N) (ω : Config 1)
    {i i' j j' : ℤ} (hi : i < i') (hj : j < j') :
    stripCost k N ω i j + stripCost k N ω i' j' ≤ stripCost k N ω i j' + stripCost k N ω i' j := by
  by_cases hzero : k = 0
  · subst k
    simp only [stripCost_zero_chart]
    exact stripTime_add_stripTime_le_of_lt 0 N ω hi hj
  · unfold stripCost corTime
    refine ENNReal.le_iInf₂_add_iInf₂ fun p hp q hq => ?_
    obtain ⟨z, hzp, hzq⟩ := exists_mem_support_of_corStrip hk hN hi hj p q hp hq
    exact corTimeIn_add_corTimeIn_le_of_mem_support ω p q hp hq hzp hzq

/-- `b:strips` (pl:294): strip costs are finite in every chart. -/
theorem stripCost_lt_top {k N : ℤ} (hk : |k| ≤ 1) (hN : 2 ≤ N) (ω : Config 1) (i j : ℤ) :
    stripCost k N ω i j < ⊤ := by
  have hnonneg : 0 ≤ N := by omega
  have hl : corInStrip k 0 N (corVtx k 0 i) := by
    unfold corInStrip
    rw [corColumn_corVtx]
    exact ⟨le_rfl, hnonneg⟩
  have hr : corInStrip k 0 N (corVtx k N j) := by
    unfold corInStrip
    rw [corColumn_corVtx]
    exact ⟨hnonneg, le_rfl⟩
  exact corTime_lt_top hk (by simpa only [zero_add] using hN) ω hl hr

end FPPCurvature
