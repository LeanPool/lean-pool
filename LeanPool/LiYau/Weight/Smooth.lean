/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.OperatorGraph
public import LeanPool.LiYau.Form.Smoothing
public import LeanPool.LiYau.Form.Markov

/-! # A smoothing estimate comparing the two heat flows -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] {s t : ℝ}
open ContinuousLinearMap


/-- The weighted heat evolution applied after the adjoint change of measure. -/
def smooth (t : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 w.vol :=
  ((w.dirichlet H).heatMap t).comp (adjoint w.backward)

theorem heat_compare (ht : 0 ≤ t) (u : Lp ℝ 2 μ) (p : ∀ᵐ x ∂μ, 0 ≤ u x) :
    ‖(w.dirichlet H).heatMap t (w.forward u)‖ ≤ w.b^2 * ‖w.smooth H t u‖ := by
  let J := w.dirichlet H
  let f := w.forward u
  let g := w.b^2 • adjoint w.backward u
  have a : ∀ᵐ x ∂w.vol, 0 ≤ f x := by
    rw [w.ae]
    filter_upwards [p,w.forward_ae u] with x hx h
    exact hx.trans_eq h.symm
  have c : ∀ᵐ x ∂w.vol, 0 ≤ (g - f) x := by
    filter_upwards [Lp.coeFn_sub g f,Lp.coeFn_smul (w.b^2) (adjoint w.backward u),
      w.ac.ae_eq (w.adjoint_backward u),w.ac.ae_eq (w.forward_ae u),
      w.ac.ae_le w.bounds,w.ac.ae_le p] with x z b e l m h
    unfold f g at *
    rw [z,Pi.sub_apply,b,Pi.smul_apply,smul_eq_mul,e,l,sub_nonneg,← mul_div_assoc,
      le_div_iff₀ (pow_pos (w.pos.trans_le m.1) _),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w.pos.le.trans m.1) m.2 _) h
  have y : ∀ᵐ x ∂w.vol, 0 ≤ J.heatMap t (g-f) x := J.heat_nonneg ht _ c
  rw [map_sub] at y
  have l : ‖J.heatMap t f‖ ≤ ‖J.heatMap t g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [J.heat_nonneg ht f a,y,Lp.coeFn_sub (J.heatMap t g) (J.heatMap t f)]
      with x hx hy he
    rw [he,Pi.sub_apply,sub_nonneg] at hy
    change 0 ≤ J.heatMap t f x at hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx,Real.norm_eq_abs,abs_of_nonneg (hx.trans hy)]
    exact hy
  unfold g at l
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at l
  exact l

theorem smooth_bound (ht : 0 < t) {u v : Lp ℝ 2 μ} (p : ∀ᵐ x ∂μ, 0 ≤ u x)
    (e : D.HasOperator u v) :
    ‖w.smooth H t v‖ ≤ (w.b^2 / (t/2)) * ‖w.smooth H (t/2) u‖ := by
  let J := w.dirichlet H
  have q := half_pos ht
  have m := (w.operator_transfer H u v).mpr e
  have a := J.heat_hasOperator m q.le
  have b := J.heat_hasOperator a q.le
  obtain ⟨g,i,l⟩ := J.heat_operator_estimate q (J.heat (t/2) (w.forward u))
  rw [J.operator_unique i b,← J.heat_add q.le q.le,add_halves] at l
  rw [div_mul_eq_mul_div,le_div_iff₀' q]
  exact l.trans (w.heat_compare H q.le u p)

end Weight
end
end LiYau
