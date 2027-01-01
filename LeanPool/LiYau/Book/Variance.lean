/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Time

/-! # An L² estimate from symmetry and unit mass -/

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

/-- The action of a book heat row on integrable form data. -/
def applyRow (t : ℝ) (f : H N d) (x : Point N d) := ∫ y, heat t x y * f y ∂μ N d

theorem applyRow_meas (t : ℝ) (f : H N d) : StronglyMeasurable (applyRow t f) :=
  StronglyMeasurable.integral_prod_right (f := fun x y => heat t x y * f y)
    ((heat_cont t).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable f).comp_measurable measurable_snd))

theorem square_int (p : 2 ≤ N) (h : 0 < t) (f : H N d) :
    Integrable (fun z : Point N d × Point N d => heat t z.1 z.2 * (f z.2)^2)
      ((μ N d).prod (μ N d)) := by
  apply (integrable_prod_iff' ((heat_cont t).stronglyMeasurable.mul
    (((Lp.stronglyMeasurable f).comp_measurable measurable_snd).pow 2)).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with y
    exact ((row_int h y).mul_const ((f y)^2)).congr
      (ae_of_all _ fun x => congrArg (· * (f y)^2) (heat_symm (t := t) y x))
  apply (Lp.memLp f).integrable_sq.congr
  filter_upwards with y
  have e : (fun x => ‖heat t x y * f y ^ 2‖) = fun x => heat t y x * f y ^ 2 := by
    funext x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (heat_pos p h x y).le (sq_nonneg _)),heat_symm]
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply]
  rw [e,integral_mul_const,row_mass h,one_mul]

theorem variance (p : 2 ≤ N) (h : 0 < t) (f : H N d) :
    ∀ᵐ x ∂μ N d, (applyRow t f x)^2 ≤ ∫ y, heat t x y * (f y)^2 ∂μ N d := by
  filter_upwards [(square_int p h f).prod_right_ae] with x hx
  let a := applyRow t f x
  have i : Integrable (fun y => 2*a*(heat t x y * f y)) (μ N d) := ((row_mem h x).integrable_mul
    (Lp.memLp f)).const_mul (2*a)
  have j := (row_int h x).mul_const (a^2)
  have q : (∫ y, 2*a*(heat t x y * f y) - heat t x y * a^2 ∂μ N d) ≤
      ∫ y, heat t x y * (f y)^2 ∂μ N d := by
    refine integral_mono (i.sub j) hx (fun y => ?_)
    nlinarith [mul_nonneg (heat_pos p h x y).le (sq_nonneg (f y-a))]
  rw [integral_sub i j,integral_const_mul,integral_mul_const,row_mass h] at q
  change 2*a*a - 1*a^2 ≤ _ at q
  exact le_trans (show a^2 ≤ 2*a*a-1*a^2 by nlinarith) q


theorem applyRow_bound (p : 2 ≤ N) (h : 0 < t) (f : H N d) :
    eLpNorm (applyRow t f) 2 (μ N d) ≤ ‖f‖ₑ := by
  have b := square_int p h f
  have l := b.integral_prod_left
  have v := variance p h f
  have a : AEStronglyMeasurable (applyRow t f) (μ N d) := (applyRow_meas t f).aestronglyMeasurable
  have i : Integrable (fun x => applyRow t f x ^ 2) (μ N d) :=
    l.mono' (a.pow 2) (by
      filter_upwards [v] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hx)
  have m := (memLp_two_iff_integrable_sq a).mpr i
  rw [← Lp.eNorm_toLp m,eNorm_le_iff_norm_le]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  apply le_trans _ ((integral_mono_ae i l v).trans _)
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with x hx
    rw [hx,Real.inner_apply,pow_two]
  rw [← integral_prod _ b,integral_prod_symm _ b]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with y
  have e : (fun x => heat t x y * f y ^ 2) = fun x => heat t y x * f y ^ 2 := by
    funext x;rw [heat_symm]
  rw [e,integral_mul_const,row_mass h,one_mul,Real.inner_apply,pow_two]

end
end LiYau.Book
