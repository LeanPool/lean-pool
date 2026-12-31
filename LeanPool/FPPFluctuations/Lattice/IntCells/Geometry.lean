/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Convex.Reduced
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Geometry
import Mathlib.Tactic.Linarith

/-! Shape coercivity and the reduced cost inequality at cuts in a walk. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP
open scoped NNReal

theorem intCell_reduced_norm_lower (μ : PtNorm 1) {n q w t : ℝ} (hn : 0 < n)
    (hq : 0 < q) (hw : 0 < w) (heq : n * secondDiff μ t (w / n) = q)
    (d : Vertex 1) (hd : 0 < d.1) :
    |scCoordY t w d| - 2 * scCoordR n d ≤
      (μ.val (point d) - scLinear μ t (symmSecant μ t (w / n)) d) / q := by
  let r := scCoordR n d
  let X := scCoordY t w d
  have hd' : 0 < (d.1 : ℝ) := by exact_mod_cast hd
  have hr : 0 < r := div_pos hd' hn
  have hnr : n * r = d.1 := mul_div_cancel₀ _ hn.ne'
  have hwX : w * X = (d.2 0 : ℝ) - t * d.1 := mul_div_cancel₀ _ hw.ne'
  have hpoint : pt2 (n * r) (t * (n * r) + w * X) = point d := by
    rw [sc_tight_loc_point_coords, hnr, hwX, add_sub_cancel]
  have hlin : n * r * slopeCost μ t + symmSecant μ t (w / n) * (w * X) =
      scLinear μ t (symmSecant μ t (w / n)) d := by
    rw [hnr, hwX, scLinear]
  have hshape := int_reduced_norm μ hn hq hw hr t X heq
  rw [hpoint, hlin] at hshape
  have hsec : 0 < secondDiff μ t (w / n) := by
    rw [← mul_pos_iff_of_pos_left hn, heq]
    exact hq
  have hh := mul_le_mul_of_nonneg_left
    ((reducedSlopeCost_bounds μ (div_pos hw hn) hsec).2.2.2.2.2 (X / r)) hr.le
  rw [abs_div, abs_of_pos hr, mul_sub, mul_div_cancel₀ _ hr.ne'] at hh
  rw [hshape]
  simpa only [X, r, mul_comm r 2] using hh

theorem intCell_freeCost_triangle (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (ω : Config 1) (x y z : Vertex 1) :
    intFreeCost μ t b q hq ω x z ≤
      intFreeCost μ t b q hq ω x y + intFreeCost μ t b q hq ω y z := by
  have htri : (passageTime ω x z : ℝ) ≤
      (passageTime ω x y : ℝ) + (passageTime ω y z : ℝ) := by
    exact_mod_cast passageTime_triangle ω x y z
  simp only [intFreeCost, scCell_linear_sub, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [htri]) hq.le

theorem intCell_freeCost_le_at_walk_cut (μ : PtNorm 1) (t b q : ℝ) (hq : 0 < q)
    (ω : Config 1) {x z y : Vertex 1} (γ : (latticeGraph 1).Walk x y) (hz : z ∈ γ.support) :
    intFreeCost μ t b q hq ω x z + intFreeCost μ t b q hq ω z y ≤
      ((walkCost ω γ : ℝ) - scLinear μ t b (y - x)) / q := by
  classical
  have he : walkCost ω (γ.takeUntil z hz) + walkCost ω (γ.dropUntil z hz) = walkCost ω γ := by
    rw [← walkCost_append, γ.take_spec hz]
  have hsum : (passageTime ω x z : ℝ) + (passageTime ω z y : ℝ) ≤ walkCost ω γ := by
    exact_mod_cast he ▸ add_le_add (passageTime_le_walkCost ω (γ.takeUntil z hz))
      (passageTime_le_walkCost ω (γ.dropUntil z hz))
  simp only [intFreeCost, scCell_linear_sub, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hsum]) hq.le

/-- Two free lower bounds at a visited vertex bound its transverse excursion. -/
theorem intCell_excursion_le_of_freeCost_bounds (μ : PtNorm 1) (t b q w c : ℝ) (hq : 0 < q)
    (hc : 0 < c) (ω : Config 1) {x z y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    (hz : z ∈ γ.support) (Dx Dy D : ℝ)
    (hx : c * |scCoordY t w z - scCoordY t w x| - Dx ≤ intFreeCost μ t b q hq ω x z)
    (hy : c * |scCoordY t w y - scCoordY t w z| - Dy ≤ intFreeCost μ t b q hq ω z y)
    (hcost : ((walkCost ω γ : ℝ) - scLinear μ t b (y - x)) / q ≤ D) :
    |scCoordY t w z| ≤ (D + Dx + Dy) / (2 * c) +
      (|scCoordY t w x| + |scCoordY t w y|) / 2 := by
  have hcut := (intCell_freeCost_le_at_walk_cut μ t b q hq ω γ hz).trans hcost
  have ht₁ := mul_le_mul_of_nonneg_left
    (by simpa only [sub_add_cancel] using
      (abs_add_le (scCoordY t w z - scCoordY t w x) (scCoordY t w x))) hc.le
  have ht₂ := mul_le_mul_of_nonneg_left
    (by simpa only [sub_add_cancel, abs_sub_comm (scCoordY t w z) (scCoordY t w y)] using
      (abs_add_le (scCoordY t w z - scCoordY t w y) (scCoordY t w y))) hc.le
  have hden : 0 < 2 * c := by positivity
  have hbound : |scCoordY t w z| * (2 * c) ≤ D + Dx + Dy +
      (|scCoordY t w x| + |scCoordY t w y|) / 2 * (2 * c) := by
    linarith only [hcut, hx, hy, ht₁, ht₂]
  rw [← sub_le_iff_le_add] at hbound
  have hsub : (|scCoordY t w z| - (|scCoordY t w x| + |scCoordY t w y|) / 2) *
      (2 * c) ≤ D + Dx + Dy := by rwa [sub_mul]
  exact sub_le_iff_le_add.mp ((le_div_iff₀ hden).2 hsub)

end FPPLattice
