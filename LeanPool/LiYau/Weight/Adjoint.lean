/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import LeanPool.LiYau.Weight.Measure

/-! # Adjoint of the identity map between the two L² spaces -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable (w : Weight μ)
open ContinuousLinearMap


theorem adjoint_forward (g : Lp ℝ 2 w.vol) :
    ⇑(adjoint w.forward g) =ᵐ[μ] fun x => w.h x ^ 2 * g x := by
  have p := (Lp.memLp (w.backward g)).ae_eq (w.backward_ae g)
  have m : MemLp (fun x => w.h x ^ 2 * g x) 2 μ := by
    refine (p.const_mul (w.b^2)).of_le
      ((w.measurable.pow_const 2).aestronglyMeasurable.mul p.aestronglyMeasurable) ?_
    filter_upwards [w.bounds] with x hx
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_ : ℝ))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w.pos.le.trans hx.1) hx.2 _) (abs_nonneg _)
  have e : adjoint w.forward g = m.toLp _ := by
    apply ext_inner_right ℝ
    intro f
    rw [adjoint_inner_left,L2.inner_def,L2.inner_def,w.integral]
    apply integral_congr_ae
    filter_upwards [w.forward_ae f,m.coeFn_toLp] with x h k
    simp only [h,k,RCLike.inner_apply,conj_trivial]
    ring
  rw [e]
  exact m.coeFn_toLp

theorem cancel (g : Lp ℝ 2 μ) :
    adjoint w.forward (adjoint w.backward g) = g := by
  apply ext_inner_right ℝ
  intro f
  rw [adjoint_inner_left,adjoint_inner_left]
  exact congrArg (inner ℝ g) (w.transport.symm_apply_apply f)

theorem adjoint_backward (g : Lp ℝ 2 μ) :
    ⇑(adjoint w.backward g) =ᵐ[μ] fun x => g x / w.h x ^ 2 := by
  have e := w.adjoint_forward (adjoint w.backward g)
  rw [w.cancel] at e
  filter_upwards [e,w.bounds] with x hx l
  exact (eq_div_iff (pow_pos (w.pos.trans_le l.1) 2).ne').mpr ((mul_comm _ _).trans hx.symm)

end Weight
end
end LiYau
