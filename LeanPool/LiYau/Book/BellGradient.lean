/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Radial

/-! # Euclidean derivatives and square integrability of Gaussian gradients -/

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

private theorem radial_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (d : ℕ) (t : ℝ) (u v : E) :
    HasGradientAt (fun z => gaussian d t (dist z u ^ 2))
      ((-gaussian d t (dist v u ^ 2)/(2*t)) • (v-u)) v := by
  simp only [gaussian,dist_eq_norm,div_eq_mul_inv]
  have h := (((hasFDerivAt_id (𝕜 := ℝ) v).sub_const u).norm_sq.neg.mul_const
    ((4*t)⁻¹)).exp.const_mul ((4*π*t)^(-dim d * 2⁻¹))
  convert h.hasGradientAt using 1
  · rfl
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro w
  simp
  ring

theorem bell_gradient (t : ℝ) (u v : Flat d) :
    gradient (bell t u) v = (-bell t u v / (2*t)) • (v-u) :=
  (radial_diff d t u v).gradient

private theorem grad_c {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (h : ContDiff ℝ ⊤ f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (h.continuous_fderiv (by simp))

theorem bell_gradient_mem (h : 0 < t) (u : Flat d) :
    MemLp (gradient (bell t u)) 2 := by
  have b := ((bell_mem (by positivity : 0 < 2*t) u).const_mul
    (8*t*scaleCost d 2)).add (bell_mem h u)
  have c : Continuous (gradient (bell t u)) := grad_c (bell_smooth t u)
  apply (b.mul_const (2*t)⁻¹).mono' c.aestronglyMeasurable
  filter_upwards with v
  rw [bell_gradient,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_pos (bell_pos h u v),abs_of_pos (by positivity : 0 < 2*t),← dist_eq_norm,Pi.add_apply]
  have q := linear_moment d h (dist v u)
  rw [abs_of_nonneg dist_nonneg] at q
  rw [div_mul_eq_mul_div,mul_comm (bell t u v),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right q (by positivity)

end
end LiYau.Book
