/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ResistanceRows
public import LeanPool.LiYau.Form.HeatApprox
public import LeanPool.LiYau.PowerRowLimit

/-! # Strictly positive heat kernel from the resistance inequality -/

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


open Metric
variable [BorelSpace X] [ProperSpace X]

omit [CompleteSpace F] in
include h in
theorem one (x : X) : ∃ a : F, P.rep a x = 1 := by
  obtain ⟨a,k⟩ := h.oneOn (isCompact_closedBall x 1)
  have e : P.rep a =ᵐ[μ.restrict (ball x 1)] fun _ => 1 := by
    filter_upwards [ae_restrict_of_ae k,ae_restrict_of_ae (P.ae a),
      ae_restrict_mem measurableSet_ball] with y hy he m
    exact he.symm.trans (hy (ball_subset_closedBall m))
  exact ⟨a,Measure.eqOn_of_ae_eq e (P.cont _).continuousOn continuousOn_const
    (by rw [isOpen_ball.interior_eq]; exact subset_closure) (mem_ball_self one_pos)⟩

open PowerControl

theorem row_ne (t : ℝ) (ht : 0 < t) (x : X) : (P.rows h).row t x ≠ 0 := by
  intro e
  have z (s : ℝ) (hs : 0 < s) (i : s < t) : (P.rows h).row s x = 0 := by
    apply heat_eq_zero (h := h) (sub_pos.mpr i)
    rw [← (P.rows h).evolution hs (sub_pos.mpr i),add_sub_cancel,e]
  obtain ⟨a,k⟩ := P.one h x
  have u := h.heatLift_limit a (fun n => (times_mem n).1) times_zero
  have l := ((P.eval_continuous x).tendsto a).comp u
  have m : P.rep a x = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq l tendsto_const_nhds ?_
    filter_upwards [times_zero.eventually (gt_mem_nhds ht)] with n hn
    change P.rep (h.heatLift (D.j a) (times n)) x = 0
    rw [← P.row_eval h (times_mem n).1]
    exact (congrArg (inner ℝ (D.j a)) (z _ (times_mem n).1 hn)).trans (inner_zero_right _)
  exact one_ne_zero (k.symm.trans m)

theorem kernel [GeodesicSpace X] : h.Kernel (P.rows h).kernel :=
  (P.rows h).isKernel (P.row_ne h)

end Resistance
end
end LiYau.FormData
