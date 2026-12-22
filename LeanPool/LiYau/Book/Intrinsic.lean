/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Affine.Convex
public import LeanPool.LiYau.Book.Unit

/-! # The closed form recovers the glued length metric -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff
open FormData.IsDirichlet
variable [NeZero N]

omit [NeZero N] in
theorem convex_upper (d : ℕ) : Convex ℝ (upper d) :=
  convex_halfSpace_gt (sndL 2 ℝ (Base d) ℝ).toLinearMap.isLinear 0

omit [NeZero N] in
theorem closure_upper (a : 0 ≤ u.snd) : u ∈ closure (upper d) := by
  apply Metric.mem_closure_iff.mpr
  intro ε p
  let z : Flat d := toLp 2 (u.fst,u.snd+ε/2)
  refine ⟨z,show 0 < u.snd+ε/2 by linarith,?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 p.le
  rw [flat_sq]
  change ‖u.fst-u.fst‖ ^ 2 + (u.snd-(u.snd+ε/2))^2 < ε^2
  rw [sub_self,norm_zero]
  nlinarith

theorem page_lip (h : (dirichlet N d).Admissible (dominant N d) f) (i : Fin N)
    (a : 0 ≤ u.snd) (b : 0 ≤ v.snd) :
    dist (f (put i u a)) (f (put i v b)) ≤ dist u v := by
  have c := h.1.comp (fold_cont i)
  have l := (page_unit h i).lipschitz c (upper_open d) (convex_upper d)
  have t := (l.closure c.continuousOn).dist_le_mul _ (closure_upper a) _ (closure_upper b)
  simpa only [Function.comp_apply,fold,pair_pos i i a,pair_pos i i b,
    NNReal.coe_one,one_mul] using t

omit [NeZero N] in
theorem crossing (a : 0 ≤ u.snd) (b : 0 ≤ v.snd) :
    ∃ z : Flat d, z.snd = 0 ∧ dist u z + dist z v = dist u (mirror v) := by
  have h := (convex_segment u (mirror v) (𝕜 := ℝ)).isPreconnected.intermediate_value
    (right_mem_segment ℝ u (mirror v)) (left_mem_segment ℝ u (mirror v))
    snd_lip.continuous.continuousOn
  obtain ⟨z,i,e⟩ := h (show (0:ℝ) ∈ Icc (mirror v).snd u.snd from
    ⟨by rw [mirror_snd];exact neg_nonpos.mpr b,a⟩)
  refine ⟨z,e,?_⟩
  have t := (mem_segment_iff_wbtw.mp i).dist_add_dist
  rwa [← mirror_swap z v,mirror_fixed e] at t

theorem admissible_dist (h : (dirichlet N d).Admissible (dominant N d) f)
    (x y : Point N d) : dist (f x) (f y) ≤ dist x y := by
  rw [distance,view]
  split
  · rename_i e
    have t := page_lip h x.idx x.nonneg y.nonneg
    rwa [put_self,← e,put_self] at t
  obtain ⟨z,a,b⟩ := crossing x.nonneg y.nonneg
  have t : put x.idx z a.ge = put y.idx z a.ge := by simp [put,a]
  have p := page_lip h x.idx x.nonneg a.ge
  have q := page_lip h y.idx a.ge y.nonneg
  rw [put_self,t] at p
  rw [put_self] at q
  exact (dist_triangle _ _ _).trans ((add_le_add p q).trans_eq b)

theorem intrinsic (N d : ℕ) [NeZero N] : (dirichlet N d).Intrinsic (dominant N d) := by
  intro x y
  constructor
  · rintro _ ⟨f,h,rfl⟩
    exact (le_abs_self _).trans ((Real.dist_eq _ _).symm.le.trans (admissible_dist h x y))
  intro B b
  have l := LipschitzWith.dist_left y
  refine b ⟨_,⟨l.continuous,lip_domain l.locallyLipschitz,?_⟩,by simp⟩
  filter_upwards [lip_gamma l.locallyLipschitz] with z hz
  rw [hz]
  exact pow_le_one₀ (norm_nonneg _) (grad_bound l z)

end
end LiYau.Book
