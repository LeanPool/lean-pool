/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Dual.Support
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The terminal penalty gap and a linear support adapted to its slope. -/

public section

namespace FPPLattice

open CurvatureVariance

private theorem powPatch_pt2_add (a b c d : ℝ) :
    pt2 a b + pt2 c d = pt2 (a + c) (b + d) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro j
    rfl

private theorem powPatch_slope_vector_ne_zero (t : ℝ) : pt2 1 t ≠ 0 := by
  intro h
  have he := congrArg (fun w : Pt 1 => w.fst) h
  change (1 : ℝ) = 0 at he
  exact one_ne_zero he

/-- The vertical component of the supporting linear functional is the slope cost derivative. -/
theorem powPatch_support_vertical (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) (t : ℝ) :
    fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 0 1) = deriv (slopeCost μ) t := by
  have hlin : HasDerivAt (fun s : ℝ => pt2 1 s) (pt2 0 1) t := by
    have h := ((hasDerivAt_id' t).smul_const (pt2 0 1)).const_add (pt2 1 0)
    simpa only [one_smul, id_eq, apGeom_pt2_smul, mul_zero, mul_one,
      powPatch_pt2_add, add_zero, zero_add] using h
  exact (((hC1.1 _ (powPatch_slope_vector_ne_zero t)).hasFDerivAt).comp_hasDerivAt t
    hlin).deriv.symm

/-- The tangent deficit of a nonnegative slope displacement with a vertical rounding error
is at most twice the norm of the rounding error. -/
theorem powPatch_support_gap_of_rounding (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) (t d e : ℝ) (hd : 0 ≤ d) :
    μ.val (pt2 d (d * t + e)) - fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 d (d * t + e)) ≤
      2 * μ.val (pt2 0 1) * |e| := by
  let L := fderiv ℝ (fun z => μ.val z) (pt2 1 t)
  have ht := powPatch_slope_vector_ne_zero t
  have hself : L (pt2 1 t) = μ.val (pt2 1 t) := fderiv_apply_self μ ht (hC1.1 _ ht)
  have he : pt2 d (d * t + e) = d • pt2 1 t + e • pt2 0 1 := by
    rw [apGeom_pt2_smul, apGeom_pt2_smul, powPatch_pt2_add, mul_one, mul_zero, add_zero, mul_one]
  have hs : L (-(e • pt2 0 1)) ≤ μ.val (-(e • pt2 0 1)) :=
    fderiv_apply_le_norm μ ht (hC1.1 _ ht) _
  have hu := map_add_le_add μ.val (d • pt2 1 t) (e • pt2 0 1)
  have hv : μ.val (e • pt2 0 1) = |e| * μ.val (pt2 0 1) := by
    rw [map_smul_eq_mul, Real.norm_eq_abs]
  rw [map_neg, map_neg_eq_map, hv] at hs
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd] at hu
  have hL : L (d • pt2 1 t + e • pt2 0 1) = d * μ.val (pt2 1 t) + L (e • pt2 0 1) := by
    rw [map_add, map_smul, smul_eq_mul, hself]
  change μ.val _ - L _ ≤ _
  rw [he, hL]
  linarith only [hs, hu]

/-- Moving in the terminal face contributes only the vertical tangent coefficient. -/
theorem powPatch_support_vert_displacement (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) (t g y b : ℝ) :
    fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 g y) -
      fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 g b) = deriv (slopeCost μ) t * (y - b) := by
  let L := fderiv ℝ (fun z => μ.val z) (pt2 1 t)
  have he : pt2 g y = pt2 g b + (y - b) • pt2 0 1 := by
    rw [apGeom_pt2_smul, powPatch_pt2_add, mul_zero, mul_one, add_zero, add_sub_cancel]
  change L (pt2 g y) - L (pt2 g b) = _
  rw [he, map_add, map_smul, smul_eq_mul,
    show L (pt2 0 1) = deriv (slopeCost μ) t from powPatch_support_vertical μ hC1 t]
  ring

private theorem powPatch_deriv_support (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) (t s : ℝ) :
    slopeCost μ t + deriv (slopeCost μ) t * (s - t) ≤ slopeCost μ s := by
  let D := fderiv ℝ (fun z => μ.val z) (pt2 1 t)
  have ht := powPatch_slope_vector_ne_zero t
  have h := fderiv_apply_le_norm μ ht (hC1.1 _ ht) (pt2 1 s)
  have hself : D (pt2 1 t) = slopeCost μ t := fderiv_apply_self μ ht (hC1.1 _ ht)
  have hvert : D (pt2 0 1) = deriv (slopeCost μ) t := powPatch_support_vertical μ hC1 t
  change D (pt2 1 s) ≤ slopeCost μ s at h
  have he : pt2 1 s = pt2 1 t + (s - t) • pt2 0 1 := by
    rw [apGeom_pt2_smul, powPatch_pt2_add, mul_zero, mul_one, add_zero, add_sub_cancel]
  rw [he, map_add, hself, map_smul, smul_eq_mul, hvert, mul_comm (s - t)] at h
  exact h

/-- In the bounded slope chart, terminal penalties close to the tangent have a uniform
coercivity gap against vertical passage, and their tangent-adjusted increments are small. -/
theorem powPatch_exists_penalty_gap (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ (1 / 4)) :
    ∃ k : ℝ, 0 < k ∧ ∀ (t p η : ℝ) (ψ : ℤ → ℝ), |t| ≤ 3 / 2 → η ≤ k / 2 →
      |p - deriv (slopeCost μ) t| ≤ η →
      (∀ a b : ℤ, |ψ a - ψ b| ≤ η * |(a : ℝ) - b|) →
      let f := fun y : ℤ => -p * y + ψ y
      ∀ a b : ℤ, |f a - f b| ≤ (μ.val (pt2 0 1) - k) * |(a : ℝ) - b| ∧
        |f a - f b + deriv (slopeCost μ) t * ((a : ℝ) - b)| ≤ 2 * η * |(a : ℝ) - b| := by
  obtain ⟨k, hk, hbound⟩ := exists_abs_subgradient_le_of_strictConvex μ hS (3 / 2)
  refine ⟨k / 2, by positivity, ?_⟩
  intro t p η ψ ht hη hp hψ f a b
  let d := deriv (slopeCost μ) t
  let Δ := (a : ℝ) - b
  have hd := hbound t ht d (powPatch_deriv_support μ hC1 t)
  have he : f a - f b + d * Δ = (d - p) * Δ + (ψ a - ψ b) := by dsimp [f, Δ]; ring
  have he' : f a - f b = (f a - f b + d * Δ) - d * Δ := by ring
  have hsmall : |f a - f b + d * Δ| ≤ 2 * η * |Δ| := by
    rw [he]
    have h := (abs_add_le ((d - p) * Δ) (ψ a - ψ b)).trans
      (add_le_add (show |(d - p) * Δ| ≤ η * |Δ| by
        rw [abs_mul, abs_sub_comm d p]
        exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)) (hψ a b))
    linarith only [h]
  refine ⟨?_, hsmall⟩
  rw [he']
  have h := abs_sub (f a - f b + d * Δ) (d * Δ)
  rw [abs_mul] at h
  refine h.trans ((add_le_add hsmall (mul_le_mul_of_nonneg_right hd (abs_nonneg _))).trans ?_)
  have hkη := mul_le_mul_of_nonneg_right hη (abs_nonneg Δ)
  nlinarith only [hkη]

end FPPLattice
