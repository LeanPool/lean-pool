/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.BellGradient
public import LeanPool.LiYau.Book.Parts

/-! # The full Euclidean heat equation in an orthonormal basis -/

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

/-- The directional derivative of the Euclidean Gaussian in the specified direction. -/
def flux (t : ℝ) (u w v : Flat d) := inner ℝ (gradient (bell t u) v) w

theorem flux_eq (t : ℝ) (u w : Flat d) :
    flux t u w = fun v => (-1/(2*t)) * bell t u v * inner ℝ w (v-u) := by
  funext v
  rw [flux,bell_gradient,real_inner_smul_left,real_inner_comm w]
  ring

theorem flux_smooth (t : ℝ) (u w : Flat d) : ContDiff ℝ 1 (flux t u w) := by
  rw [flux_eq]
  exact (contDiff_const.mul ((bell_smooth t u).of_le (by simp))).mul
    (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))

private theorem flux_rule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} (t : ℝ) (u w v : E) (p : ‖w‖ = 1) (a : DifferentiableAt ℝ F v)
    (q : fderiv ℝ F v w = -F v / (2 * t) * inner ℝ (v - u) w) :
    lineDeriv ℝ (fun y => (-1/(2*t)) * F y * inner ℝ w (y-u)) v w =
      F v * (inner ℝ (v-u) w * inner ℝ w (v-u) / (4*t^2) - 1/(2*t)) := by
  have b := ((innerSL ℝ w).hasFDerivAt (x := v-u)).comp v
    ((hasFDerivAt_id (𝕜 := ℝ) v).sub_const u)
  have e := (((a.hasFDerivAt.const_mul (-1/(2*t))).mul b).hasLineDerivAt w).lineDeriv
  refine Eq.trans e ?_
  simp [q,p]
  ring

theorem flux_diff (t : ℝ) (u w v : Flat d) (p : ‖w‖ = 1) :
    lineDeriv ℝ (flux t u w) v w = bell t u v *
      (inner ℝ (v-u) w * inner ℝ w (v-u) / (4*t^2) - 1/(2*t)) := by
  have a := (bell_smooth t u).differentiable (by simp) v
  rw [flux_eq]
  apply flux_rule t u w v p a
  rw [← a.lineDeriv_eq_fderiv,← grad_line a,bell_gradient,real_inner_smul_left]

/-- The standard orthonormal coordinate system on the Euclidean page. -/
abbrev axes (d : ℕ) := stdOrthonormalBasis ℝ (Flat d)

theorem laplace (t : ℝ) (u v : Flat d) :
    ∑ i, lineDeriv ℝ (flux t u (axes d i)) v (axes d i) = rate d t (dist v u ^ 2) := by
  simp_rw [fun i => flux_diff t u (axes d i) v ((axes d).norm_eq_one i)]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div,
    (axes d).sum_inner_mul_inner,real_inner_self_eq_norm_sq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rank,rate,dim,bell,dist_eq_norm]
  push_cast
  ring

end
end LiYau.Book
