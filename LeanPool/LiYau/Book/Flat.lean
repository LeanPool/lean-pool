/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Kernel

/-! # Euclidean reflection across the spine hyperplane -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
/-- A page with its Euclidean product norm, including both signs of the normal coordinate. -/
abbrev Flat (d : ℕ) := WithLp 2 (Page d)
variable {u v w : Flat d}

/-- Reflection of a flat page across the hyperplane where the normal coordinate vanishes. -/
def mirror (u : Flat d) : Flat d := toLp 2 (u.fst,-u.snd)

@[simp] theorem mirror_fst (u : Flat d) : (mirror u).fst = u.fst := rfl
@[simp] theorem mirror_snd (u : Flat d) : (mirror u).snd = -u.snd := rfl

@[simp] theorem mirror_mirror (u : Flat d) : mirror (mirror u) = u := by
  apply WithLp.ofLp_injective
  exact Prod.ext rfl (show - -u.snd = u.snd from neg_neg _)

theorem mirror_fixed (h : u.snd = 0) : mirror u = u := by
  apply WithLp.ofLp_injective
  exact Prod.ext rfl (show -u.snd = u.snd by rw [h,neg_zero])

theorem mirror_isometry : Isometry (mirror (d := d)) := by
  refine Isometry.of_dist_eq fun a b => ?_
  simp [prod_dist_eq_of_L2]

theorem mirror_gap (a : 0 ≤ u.snd) (b : 0 ≤ v.snd) :
    dist u v ≤ dist u (mirror v) := by
  simp only [prod_dist_eq_of_L2,mirror_fst,mirror_snd,Real.dist_eq,sq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg a b])

theorem mirror_swap (u v : Flat d) : dist (mirror u) v = dist u (mirror v) := by
  simpa only [mirror_mirror] using mirror_isometry.dist_eq u (mirror v)

theorem flat_sq (u v : Flat d) :
    dist u v ^ 2 = ‖u.fst - v.fst‖ ^ 2 + (u.snd - v.snd)^2 := by
  rw [prod_dist_eq_of_L2,Real.sq_sqrt (by positivity),dist_eq_norm,Real.dist_eq,sq_abs]

theorem snd_lip : LipschitzWith 1 (fun u : Flat d => u.snd) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one,one_mul]
  apply le_of_sq_le_sq _ dist_nonneg
  rw [flat_sq,Real.dist_eq,sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The open half-space of a flat page with strictly positive normal coordinate. -/
def upper (d : ℕ) := {u : Flat d | 0 < u.snd}

theorem upper_open (d : ℕ) : IsOpen (upper d) := isOpen_lt continuous_const snd_lip.continuous

end
end LiYau.Book
