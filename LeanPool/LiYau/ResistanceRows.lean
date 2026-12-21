/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Resistance
public import LeanPool.LiYau.Form.SlopeHeat
public import LeanPool.LiYau.EvaluationPositive

/-! # Continuous Hilbert-space rows from resistance and smoothing -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : FormData μ F} {s t : ℝ}
namespace Resistance
variable [CompleteSpace F] [μ.IsOpenPosMeasure] (h : D.IsDirichlet) (P : D.Resistance)
open IsDirichlet


include h in
theorem evaluation_continuous : Continuous P.evaluation := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε^2,by positivity,fun y hy => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg (dist y x)) ?_)
    ((Real.sqrt_lt dist_nonneg hε.le).mpr hy)
  intro a
  change ‖P.rep a y - P.rep a x‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt dist_nonneg]
  exact (P.bound a y x).trans (mul_le_mul_of_nonneg_left (by
    linarith [h.graph a,sq_nonneg ‖D.j a‖]) dist_nonneg)

omit [μ.IsOpenPosMeasure] in
/-- The continuous map lifting the heat of square-integrable data into the form domain. -/
def lift (ht : 0 < t) : Lp ℝ 2 μ →L[ℝ] F where
  toFun f := h.heatLift f t
  map_add' f g := by
    apply h.injective
    rw [map_add,h.j_heatLift _ ht,h.j_heatLift _ ht,h.j_heatLift _ ht]
    exact map_add (h.heatMap _) _ _
  map_smul' c f := by
    apply h.injective
    rw [map_smul,h.j_heatLift _ ht,h.j_heatLift _ ht]
    exact map_smul (h.heatMap _) _ _
  cont := h.heatLift_continuous ht

/-- The Riesz representative of evaluation after applying the positive-time heat operator. -/
def row (t : ℝ) (x : X) : Lp ℝ 2 μ :=
  if ht : 0 < t then (InnerProductSpace.toDual ℝ _).symm
    ((P.evaluation x).comp (lift h ht)) else 0

theorem row_eval (ht : 0 < t) (v : Lp ℝ 2 μ) (x : X) :
    inner ℝ v (row h P t x) = P.rep (h.heatLift v t) x := by
  rw [row,dite_eq_left ht,real_inner_comm,InnerProductSpace.toDual_symm_apply]
  rfl

/-- The continuous evaluation rows for the resistance form heat operator. -/
def rows : EvaluationRows h where
  row := row h P
  continuous t ht := by
    change Continuous (fun x => row h P t x)
    simp only [row,dite_eq_left ht]
    have := P.evaluation_continuous h
    fun_prop
  rep t ht v := by
    have e := P.ae (h.heatLift v t)
    rw [h.j_heatLift _ ht] at e
    exact e.trans (Eventually.of_forall fun x => (P.row_eval h ht v x).symm)

end Resistance
end
end LiYau.FormData
