/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelTime

/-! # Second time derivatives controlled by earlier diagonal values -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet}

namespace Kernel
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p)

theorem rowD_one_bound {t s : ℝ} (ht : 0 < t) (j : 2 * t ≤ s) (x : X) :
    t * ‖K.rowD 1 s x‖ ≤ ‖K.row t x‖ := by
  obtain ⟨v,_,d,b⟩ := h.heat_equation (by linarith : 0 < s-t) (K.row t x)
  rw [K.rowD_shift 1 ht (by linarith : t < s),h.jet_one,d.deriv,norm_neg]
  exact (mul_le_mul_of_nonneg_right (by linarith : t ≤ s-t) (norm_nonneg v)).trans b

include K in
theorem second_diagonal {t s : ℝ} (ht : 0 < t) (j : t / 2 ≤ s) (x y : X) :
    |iteratedDeriv 2 (fun r => p r x y) s| ≤
      64 / t^2 * (p (t/4) x x + p (t/4) y y) := by
  let a := t/8
  let b := s/2
  have i : 0 < a := by unfold a; positivity
  have l : 0 < b := by unfold b; linarith
  have v : 2*a ≤ b := by unfold a b; linarith
  have f := h.operator_symm (K.rowD_operator 1 l x) (K.rowD_operator 0 l y)
  rw [rowD_zero,inner_neg_left,inner_neg_right,neg_inj] at f
  rw [K.point_formula 2 l (by unfold b; linarith : b < s),
    show s-b=b from sub_half s,f]
  have e (w) : ‖K.row a w‖^2 = p (t/4) w w := by
    rw [← real_inner_self_eq_norm_sq,K.row_inner i i,show a+a=t/4 by unfold a;ring]
  apply le_trans (abs_real_inner_le_norm _ _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos i)
  have z := mul_le_mul (K.rowD_one_bound i v x) (K.rowD_one_bound i v y)
    (mul_nonneg i.le (norm_nonneg _)) (norm_nonneg _)
  rw [mul_mul_mul_comm,← sq] at z
  apply z.trans
  rw [← mul_assoc,show a^2*(64/t^2)=1 by unfold a;field_simp;ring,
    one_mul,← e,← e]
  nlinarith [sq_nonneg (‖K.row a x‖ - ‖K.row a y‖)]

end Kernel
end
end LiYau.FormData.IsDirichlet
