/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.EuclidHeat
public import LeanPool.LiYau.Book.RowDomain

/-! # Lifting tests to two pages and reflecting their gradients -/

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

theorem pair_compact (i j : Fin N) (k : HasCompactSupport f) :
    HasCompactSupport (f ∘ pair i j) := by
  obtain ⟨r,h⟩ := (k.isCompact.image flat_lip.continuous).isBounded.subset_ball 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Flat d) r)
  intro v hv
  have b := h (mem_image_of_mem Point.flat (subset_tsupport f
    (show pair i j v ∈ Function.support f from hv)))
  rw [mem_ball,dist_zero_right] at b
  rw [mem_closedBall,dist_zero_right]
  unfold pair at b
  split at b
  · exact b.le
  exact ((reflection d).norm_map v).ge.trans b.le

theorem pair_germ (f : Point N d → ℝ) (i j : Fin N) (a : v ∈ upper d) :
    f ∘ pair i j =ᶠ[𝓝 v] f ∘ fold i := by
  filter_upwards [(upper_open d).mem_nhds a] with w hw
  have z := (show 0 < w.snd from hw).le
  rw [Function.comp_apply,Function.comp_apply,fold,pair_pos i j z,pair_pos i i z]

theorem pair_gradient (f : Point N d → ℝ) (i j : Fin N) (a : v ∈ upper d) :
    gradient (f ∘ pair i j) v = grad f (fold i v) := by
  rw [(pair_germ f i j a).gradient_eq,grad_fold f i a]

theorem isometry_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} (L : E ≃ₗᵢ[ℝ] E) {v : E}
    (c : DifferentiableAt ℝ F (L v)) :
    L (gradient (F ∘ L) v) = gradient F (L v) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨z,rfl⟩ := L.surjective w
  have b := c.hasFDerivAt.comp v L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [L.inner_map_map,grad_line b.differentiableAt,grad_line c,
    b.differentiableAt.lineDeriv_eq_fderiv,c.lineDeriv_eq_fderiv,b.fderiv]
  rfl

theorem mirror_inner {F G : Flat d → ℝ} (a : DifferentiableAt ℝ F (mirror v))
    (b : DifferentiableAt ℝ G (mirror v)) :
    inner ℝ (gradient F (mirror v)) (gradient G (mirror v)) =
      inner ℝ (gradient (F ∘ mirror) v) (gradient (G ∘ mirror) v) := by
  have p := isometry_grad (F := F) (reflection d) (v := v) a
  have q := isometry_grad (F := G) (reflection d) (v := v) b
  exact (congrArg₂ (inner ℝ) p q).symm.trans ((reflection d).inner_map_map _ _)

end
end LiYau.Book
