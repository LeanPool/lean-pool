/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Basis indices in separable Hilbert spaces -/

public section

open scoped InnerProductSpace

namespace C181Broader

/-- Every Hilbert basis of a separable complex inner product space is countable. -/
theorem eq14_orthonormal_basis_countable {J Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [TopologicalSpace.SeparableSpace Y]
    (c : HilbertBasis J ℂ Y) : Countable J := by
  classical
  let B (j : J) := Metric.ball (c j) (1 / 2 : ℝ)
  refine Pairwise.countable_of_isOpen_disjoint (s := B) ?_
    (fun _ => Metric.isOpen_ball) (fun j => ⟨c j, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  change Disjoint (B i) (B j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi : dist x (c i) < (1 / 2 : ℝ) := hxi
  have hj : dist x (c j) < (1 / 2 : ℝ) := hxj
  have hc := (orthonormal_iff_ite.mp c.orthonormal) i j
  rw [ite_eq_right hij] at hc
  have hSq : dist (c i) (c j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hc, c.orthonormal.norm_eq_one i,
      c.orthonormal.norm_eq_one j]
    norm_num
  have hDist : dist (c i) (c j) < 1 := calc
    _ ≤ dist (c i) x + dist x (c j) := dist_triangle _ _ _
    _ < (1 / 2 : ℝ) + (1 / 2 : ℝ) := add_lt_add (by simpa only [dist_comm] using hi) hj
    _ = 1 := by norm_num
  have hLe := pow_le_pow_left₀ dist_nonneg hDist.le 2
  nlinarith only [hSq, hLe]

end C181Broader
