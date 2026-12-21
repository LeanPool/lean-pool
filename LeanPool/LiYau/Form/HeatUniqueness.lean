/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Smoothing

/-! # Uniqueness for positive-time operator solutions by backward testing -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

theorem strong_unique {a b : ℝ} (p : a < b) {u : ℝ → Lp ℝ 2 μ}
    (c : ContinuousOn u (Icc a b))
    (e : ∀ s ∈ Ioo a b, ∃ w, D.HasOperator (u s) w ∧ HasDerivAt u (-w) s) :
    h.heat (b-a) (u a) = u b := by
  apply ext_inner_right ℝ
  intro f
  let G (s : ℝ) := inner ℝ (u s) (h.heat (b-s) f)
  have k : ContinuousOn G (Icc a b) :=
    c.inner ((h.heat_continuous f).comp (continuous_const.sub continuous_id)).continuousOn
  have l (s : ℝ) (i : s ∈ Ioo a b) : HasDerivAt G 0 s := by
    obtain ⟨w,j,r⟩ := e s i
    obtain ⟨v,m,q,_⟩ := h.heat_equation (sub_pos.mpr i.2) f
    have d : HasDerivAt (fun z => h.heat (b-z) f) v s := by
      simpa using! q.scomp s ((hasDerivAt_id' s).const_sub b)
    apply (r.inner ℝ d).congr_deriv
    rw [inner_neg_left,h.operator_symm j m,add_neg_cancel]
  obtain ⟨s,i,j⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) p k l
  have r := sub_eq_zero.mp ((div_eq_zero_iff.mp j.symm).resolve_right (sub_pos.mpr p).ne')
  rw [h.heat_symm (sub_nonneg.mpr p.le)]
  simpa only [G,sub_self,h.heat_zero] using r.symm

end
end LiYau.FormData.IsDirichlet
