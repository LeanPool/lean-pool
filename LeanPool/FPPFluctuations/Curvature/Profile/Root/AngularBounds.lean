/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Lattice
public import LeanPool.FPPFluctuations.Curvature.Profile.Root.Minimizers
import LeanPool.FPPFluctuations.Curvature.Profile.Root.Central
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Dirs.Terminal
import LeanPool.FPPFluctuations.Lattice.Dirs.Geometry
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing

/-! Conversion between charges, offsets and directions in the planar slope chart. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal

theorem profileRoot_point_origin : point (vtx 0 0) = (0 : Pt 1) := by
  change point (0 : Vertex 1) = _
  exact point_zero

theorem profileRoot_abs_slopeCost_le (μ : PtNorm 1) (t : ℝ) (ht : |t| ≤ 5 / 4) :
    |slopeCost μ t| ≤ |slopeCost μ 0| + (5 / 4) * μ.val (pt2 0 1) := by
  have h := abs_add_le (slopeCost μ t - slopeCost μ 0) (slopeCost μ 0)
  rw [sub_add_cancel] at h
  have hs := abs_slopeCost_sub_le μ t 0
  rw [sub_zero] at hs
  have ht' := mul_le_mul_of_nonneg_left ht (apply_nonneg μ.val (pt2 0 1))
  linarith only [h, hs, ht']

theorem profileRoot_walkCost_le_of_reduced (μ : PtNorm 1) (t : ℝ) (ht : |t| ≤ 5 / 4)
    (N : ℕ) {j : ℤ} (ω : Config 1)
    (π : (latticeGraph 1).Walk (vtx 0 0) (vtx N j)) :
    (walkCost ω π : ℝ) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π +
      (|slopeCost μ 0| + (5 / 4) * μ.val (pt2 0 1)) * N +
      μ.val (pt2 0 1) * |lineOffset t 0 (vtx N j)| := by
  have ht' := profileRoot_abs_slopeCost_le μ t ht
  have hp := profileRoot_abs_deriv_le μ t
  have hp' := mul_le_mul_of_nonneg_right hp (abs_nonneg (lineOffset t 0 (vtx N j)))
  have hs := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ht') (Nat.cast_nonneg N : (0 : ℝ) ≤
    N)
  have he := le_abs_self (deriv (slopeCost μ) t * lineOffset t 0 (vtx N j))
  rw [abs_mul] at he
  rw [reducedCost, show vtx N j - vtx 0 0 = vtx N j by
    change vtx N j - (0 : Vertex 1) = vtx N j
    rw [sub_zero]]
  have hid : tangentLine μ t (deriv (slopeCost μ) t) (vtx N j) =
      slopeCost μ t * N + deriv (slopeCost μ) t * lineOffset t 0 (vtx N j) := by
    simp only [tangentLine, lineOffset, vtx, sub_zero, Int.cast_natCast]
  rw [hid]
  linarith only [hp', hs, he]

theorem profileRoot_norm_le_of_offset (t : ℝ) (ht : |t| ≤ 5 / 4)
    (z : Vertex 1) (hz : 0 ≤ z.1) :
    ‖point z‖ ≤ (9 / 4) * (z.1 : ℝ) + |lineOffset t 0 z| := by
  have hx : (0 : ℝ) ≤ z.1 := by exact_mod_cast hz
  have h := dirs_point_sub_pt2 (vtx 0 0) z
  rw [profileRoot_point_origin, sub_zero] at h
  simp only [vtx, Int.cast_zero, sub_zero] at h
  rw [h]
  have hnorm := dirs_norm_pt2_le (z.1 : ℝ) (z.2 0 : ℝ)
  rw [abs_of_nonneg hx] at hnorm
  have hsum : (z.2 0 : ℝ) = lineOffset t 0 z + t * (z.1 : ℝ) := by simp [lineOffset]
  have htrans := abs_add_le (lineOffset t 0 z) (t * (z.1 : ℝ))
  rw [← hsum, abs_mul, abs_of_nonneg hx] at htrans
  linarith only [hnorm, htrans, mul_le_mul_of_nonneg_right ht hx]

theorem profileRoot_abs_offset_le_of_normalized (t : ℝ) (ht : |t| ≤ 5 / 4)
    (x y : Vertex 1) (hx : 0 < ‖point x‖) (hy : 0 < ‖point y‖) {ε : ℝ}
    (h : ‖(‖point x‖ : ℝ)⁻¹ • point x - (‖point y‖ : ℝ)⁻¹ • point y‖ ≤ ε) :
    |lineOffset t 0 x| / ‖point x‖ ≤ |lineOffset t 0 y| / ‖point y‖ + 3 * ε := by
  let v : Pt 1 := (‖point x‖ : ℝ)⁻¹ • point x - (‖point y‖ : ℝ)⁻¹ • point y
  have h₁ := (stripCompare_abs_fst_le_norm v).trans h
  have h₂ := (stripCompare_abs_snd_le_norm v).trans h
  have hε : 0 ≤ ε := (norm_nonneg v).trans h
  have he : lineOffset t 0 x / ‖point x‖ - lineOffset t 0 y / ‖point y‖ = v.snd 0 - t * v.fst := by
    simp only [lineOffset, sub_zero]
    change _ = (‖point x‖ : ℝ)⁻¹ * (x.2 0 : ℝ) - (‖point y‖ : ℝ)⁻¹ * (y.2 0 : ℝ) -
      t * ((‖point x‖ : ℝ)⁻¹ * (x.1 : ℝ) - (‖point y‖ : ℝ)⁻¹ * (y.1 : ℝ))
    ring
  have hh := abs_sub (v.snd 0) (t * v.fst)
  rw [abs_mul] at hh
  have hl := abs_sub_abs_le_abs_sub (lineOffset t 0 x / ‖point x‖)
    (lineOffset t 0 y / ‖point y‖)
  rw [he, abs_div, abs_div, abs_of_pos hx, abs_of_pos hy] at hl
  linarith only [h₁, h₂, hh, hl, hε, mul_le_mul ht h₁ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤
    5 / 4)]

end FPPCurvature
