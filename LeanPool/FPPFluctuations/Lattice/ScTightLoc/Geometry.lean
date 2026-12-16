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
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import LeanPool.FPPFluctuations.Lattice.RegFlat.Geometry
import Mathlib.Tactic.Linarith

/-! Coordinates and the cost comparison at a cut of a lattice walk. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal

theorem sc_tight_loc_split (c : ScStripFrame) (μ : PtNorm 1) (ω : Config 1)
    {u q v : Vertex 1} (γ : (latticeGraph 1).Walk u v) (hq : q ∈ γ.support) :
    c.reduced μ u q (passageTime ω u q : ℝ) +
      c.reduced μ q v (passageTime ω q v : ℝ) ≤
        c.reduced μ u v (walkCost ω γ : ℝ) := by
  classical
  have he : walkCost ω (γ.takeUntil q hq) + walkCost ω (γ.dropUntil q hq) = walkCost ω γ := by
    rw [← walkCost_append, γ.take_spec hq]
  have hsum : (passageTime ω u q : ℝ) + (passageTime ω q v : ℝ) ≤ walkCost ω γ := by
    exact_mod_cast he ▸ add_le_add (passageTime_le_walkCost ω (γ.takeUntil q hq))
      (passageTime_le_walkCost ω (γ.dropUntil q hq))
  simp only [ScStripFrame.reduced, ← add_div, scCell_linear_sub]
  exact div_le_div_of_nonneg_right (by linarith only [hsum]) c.hQ.le

theorem sc_tight_loc_point_coords (z : Vertex 1) :
    point z = pt2 (z.1 : ℝ) (z.2 0 : ℝ) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i
    rfl

theorem sc_tight_loc_norm_le (z : Vertex 1) :
    ‖point z‖ ≤ |(z.1 : ℝ)| + |(z.2 0 : ℝ)| := by
  have hz : vtx z.1 (z.2 0) = z := scCell_vtx_self z
  have h := reg_vtx_norm_sub_le 0 z.1 0 (z.2 0)
  rwa [hz, show vtx 0 0 = (0 : Vertex 1) from rfl, point_zero, sub_zero, Int.cast_zero,
    sub_zero, sub_zero] at h

end FPPLattice
