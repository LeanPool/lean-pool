/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import LeanPool.FPPFluctuations.Lattice.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Convex.Deriv

/-! # Supporting functionals of a planar norm -/

public section

open Set Filter
open scoped Topology

namespace FPPLattice

open CurvatureVariance

private theorem fderiv_apply_sub_le_norm_sub (μ : PtNorm 1) {x : Pt 1}
    (hd : DifferentiableAt ℝ (fun y => μ.val y) x) (y : Pt 1) :
    fderiv ℝ (fun z => μ.val z) x (y - x) ≤ μ.val y - μ.val x := by
  let l : ℝ →ᵃ[ℝ] Pt 1 := AffineMap.lineMap x y
  have hl₀ : l 0 = x := AffineMap.lineMap_apply_zero x y
  have hl₁ : l 1 = y := AffineMap.lineMap_apply_one x y
  have hc : ConvexOn ℝ univ (fun t => μ.val (l t)) := by
    simpa only [preimage_univ, Function.comp_def] using μ.val.convexOn.comp_affineMap l
  have hd' : HasDerivAt (fun t => μ.val (l t))
      (fderiv ℝ (fun z => μ.val z) x (y - x)) 0 := by
    have h := hd.hasFDerivAt
    rw [← hl₀] at h
    simpa only [hl₀, Function.comp_def] using h.comp_hasDerivAt (0 : ℝ)
      (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := 0))
  simpa only [slope_def_field, sub_zero, div_one, hl₀, hl₁] using
    hc.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one hd'

/-- The derivative of a norm at `x ≠ 0` is a supporting functional: `Dμ(x)·y ≤ μ(y)`. -/
theorem fderiv_apply_le_norm (μ : PtNorm 1) {x : Pt 1} (_hx : x ≠ 0)
    (hd : DifferentiableAt ℝ (fun y => μ.val y) x) (y : Pt 1) :
    fderiv ℝ (fun z => μ.val z) x y ≤ μ.val y := by
  have h := fderiv_apply_sub_le_norm_sub μ hd (x + y)
  rw [add_sub_cancel_left] at h
  exact h.trans (sub_le_iff_le_add.mpr ((map_add_le_add μ.val x y).trans_eq (add_comm _ _)))

/-- Euler's identity `Dμ(x)·x = μ(x)`. -/
theorem fderiv_apply_self (μ : PtNorm 1) {x : Pt 1} (hx : x ≠ 0)
    (hd : DifferentiableAt ℝ (fun y => μ.val y) x) :
    fderiv ℝ (fun z => μ.val z) x x = μ.val x := by
  refine le_antisymm (fderiv_apply_le_norm μ hx hd x) ?_
  have h := fderiv_apply_sub_le_norm_sub μ hd 0
  simpa only [zero_sub, map_neg, map_zero, neg_le_neg_iff] using h

/-- The derivative of a norm is homogeneous of degree zero. -/
theorem fderiv_smul_eq (μ : PtNorm 1) {x : Pt 1} {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fun z => μ.val z) (r • x) = fderiv ℝ (fun z => μ.val z) x := by
  have hf : (fun z => μ.val (r • z)) = r • (fun z => μ.val z) := by
    funext z
    simp only [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hr, Pi.smul_apply, smul_eq_mul]
  have h := fderiv_comp_smul (f := fun z => μ.val z) (x := x) r
  rw [hf, fderiv_const_smul_field] at h
  exact (smul_right_injective _ hr.ne' h).symm

end FPPLattice

end
