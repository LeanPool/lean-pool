/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Dirichlet
public import LeanPool.LiYau.Form.MeasureQuad

/-! # The gradient product rule on the compact Lipschitz core -/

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
theorem lip_mul_any {X : Type*} [MetricSpace X] {f g : X → ℝ} (l : LipschitzWith K f)
  (k : HasCompactSupport f)
    (m : LipschitzWith L g) (p : HasCompactSupport g) : ∃ C, LipschitzWith C (f*g) := by
  obtain ⟨A,a⟩ := k.exists_bound_of_continuous l.continuous
  obtain ⟨B,b⟩ := p.exists_bound_of_continuous m.continuous
  refine ⟨⟨|A| * L + |B| * K, by positivity⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm,Pi.mul_apply,Pi.mul_apply,
    show f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,← dist_eq_norm,← dist_eq_norm ]
  change _ ≤ (|A| * L + |B| * K) * dist x y
  rw [add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul ((a x).trans (le_abs_self _)) (m.dist_le_mul x y)
      dist_nonneg (abs_nonneg _))
    (mul_le_mul ((b y).trans (le_abs_self _)) (l.dist_le_mul x y) dist_nonneg (abs_nonneg _))

omit [NeZero N] in
theorem lip_mul (l : LipschitzWith K f) (k : HasCompactSupport f)
    (m : LipschitzWith L g) (p : HasCompactSupport g) : ∃ C, LipschitzWith C (f*g) :=
  lip_mul_any l k m p

omit [NeZero N] in
theorem grad_mul (l : LipschitzWith K f) (k : LipschitzWith L g) :
    ∀ᵐ x ∂μ N d, grad (f*g) x = f x • grad g x + g x • grad f x := by
  refine pages_ae.mpr fun i => ?_
  filter_upwards [ae_restrict_mem (upper_open d).measurableSet,
    ae_restrict_of_ae (l.comp (pair_lip i i)).ae_differentiableAt,
    ae_restrict_of_ae (k.comp (pair_lip i i)).ae_differentiableAt] with u hu a b
  rw [grad_fold _ i hu,grad_fold _ i hu,grad_fold _ i hu]
  change gradient ((f ∘ fold i) * (g ∘ fold i)) u = _
  simp only [gradient,fderiv_mul a b,map_add,map_smulₛₗ,starRingEnd_apply,star_trivial,
    Function.comp_apply]

theorem core_grad (u : (form N d).coreSpace) (l : LipschitzWith K u.val) :
    ⇑(slopeL N d ((dirichlet N d).coreLift u)) =ᵐ[μ N d] grad u.val := by
  obtain ⟨a,e,q⟩ := lip_mem l u.val.hasCompactSupport
  rwa [(dirichlet N d).rep_unique ((dirichlet N d).coreLift_ae u) e]

theorem core_product (u v : (form N d).coreSpace)
    (l : LipschitzWith K u.val) (m : LipschitzWith L v.val) :
    let h := dirichlet N d
    let w (a : (form N d).coreSpace) := slopeL N d (h.coreLift a)
    ∀ᵐ x ∂μ N d, w (h.coreProd u v) x = u.val x • w v x + v.val x • w u x := by
  obtain ⟨C,c⟩ := lip_mul l u.val.hasCompactSupport m v.val.hasCompactSupport
  filter_upwards [core_grad u l,core_grad v m,
    core_grad ((dirichlet N d).coreProd u v) c,grad_mul l m] with x a b e r
  exact e.trans (r.trans (by rw [a,b]))

end
end LiYau.Book
