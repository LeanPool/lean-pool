/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SlopeHeat

/-! # Energy contraction of the constructed heat flow -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] (h : D.IsDirichlet) {a b : F} {s t : ℝ}

theorem energy_operator_contract {g : Lp ℝ 2 μ} (hg : D.HasOperator (D.j a) g) (ht : 0 < t) :
    D.energy (h.heatLift (D.j a) t) (h.heatLift (D.j a) t) ≤ D.energy a a := by
  let E (s : ℝ) := inner ℝ (h.heat (s+s) (D.j a)) g
  have c : Continuous E :=
    ((h.heat_continuous (D.j a)).comp (continuous_id.add continuous_id)).inner continuous_const
  have i : AntitoneOn E (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => -(2 * ‖h.heat s g‖ ^ 2))
      (convex_Icc 0 t) c.continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      exact (h.heat_energy_deriv hg hs.1).hasDerivWithinAt
    intro s _
    exact neg_nonpos.mpr (by positivity)
  have e := i (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  obtain ⟨b,j,k⟩ := h.heat_hasOperator hg ht.le
  obtain ⟨u,l,r⟩ := hg
  rw [h.injective ((h.j_heatLift _ ht).trans j.symm),k,j,← h.injective l,r,l,
    real_inner_comm,real_inner_comm _ g]
  unfold E at e
  rw [zero_add,h.heat_zero,h.heat_add ht.le ht.le,h.heat_symm ht.le] at e
  exact e

theorem energy_contract (ht : 0 < t) (a : F) :
    D.energy (h.heatLift (D.j a) t) (h.heatLift (D.j a) t) ≤ D.energy a a := by
  have c : Continuous (fun x => D.energy x x) := by fun_prop
  have j := h.tendsto_smooth a
  have i := ((h.heatLift_continuous ht).comp D.j.continuous).tendsto a
  apply le_of_tendsto_of_tendsto ((c.tendsto _).comp (i.comp j)) ((c.tendsto _).comp j)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact h.energy_operator_contract (h.smooth_hasOperator hr (D.j a)) ht

end
end LiYau.FormData.IsDirichlet
