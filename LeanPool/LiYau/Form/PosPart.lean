/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Variation
public import LeanPool.LiYau.Form.EntropyTaylor

/-! # The squared norm of the positive part is differentiable on real L² -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem posPart_scalar_error (a b : ℝ) :
    |max b 0 ^ 2 - max a 0 ^ 2 - 2 * (b-a) * max a 0| ≤ (b-a)^2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha,max_eq_right hb]
    simp [sq_nonneg]
  · rw [max_eq_right ha,max_eq_left hb]
    exact abs_le.mpr ⟨by nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hb],
      by nlinarith [mul_nonpos_of_nonpos_of_nonneg ha hb]⟩
  · rw [max_eq_left ha,max_eq_right hb]
    exact abs_le.mpr ⟨by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hb],
      by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hb]⟩
  rw [max_eq_left ha,max_eq_left hb]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (b-a)],by nlinarith⟩

theorem posPart_error (u v : Lp ℝ 2 μ) :
    |‖Lp.posPart v‖^2 - ‖Lp.posPart u‖^2 - 2 * inner ℝ (Lp.posPart u) (v-u)| ≤ ‖v-u‖^2 := by
  obtain ⟨i,a⟩ := sq_L2 _ (Lp.coeFn_posPart u)
  obtain ⟨j,b⟩ := sq_L2 _ (Lp.coeFn_posPart v)
  obtain ⟨k,c⟩ := sq_diff_L2 (a := v) (b := u) EventuallyEq.rfl EventuallyEq.rfl
  obtain ⟨l,d⟩ := integral_pair_L2 (Lp.coeFn_sub v u) (Lp.coeFn_posPart u)
  rw [← a,← b,← d,← c,← integral_const_mul,← integral_sub j i]
  erw [← integral_sub (j.sub i) (l.const_mul 2)]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono ((j.sub i).sub (l.const_mul 2)).abs k
  intro x
  simpa only [Pi.sub_apply,mul_assoc] using posPart_scalar_error (u x) (v x)

theorem posPart_deriv {v : ℝ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ} {s : ℝ} (l : HasDerivAt v w s) :
    HasDerivAt (fun t => ‖Lp.posPart (v t)‖^2) (2 * inner ℝ (Lp.posPart (v s)) w) s := by
  have a := ((hasDerivAt_const s (Lp.posPart (v s))).inner ℝ l).const_mul 2
  rw [inner_zero_left,add_zero] at a
  refine quadratic_deriv l l a (C := 1) zero_le_one ?_
  filter_upwards with t
  rw [← mul_sub,← inner_sub_right,one_mul]
  exact (posPart_error _ _).trans (le_add_of_nonneg_right (sq_nonneg _))

end
end LiYau.FormData.IsDirichlet
