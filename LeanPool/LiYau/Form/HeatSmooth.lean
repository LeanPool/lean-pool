/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Smoothing

/-! # Smoothness of heat orbits in L² and in the original form domain -/

@[expose] public section

open Set
open scoped ContDiff
open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

theorem heat_smooth (f : Lp ℝ 2 μ) : ContDiffOn ℝ ∞ (fun t => h.heat t f) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using (h.heat_continuous f).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => ?_, by simp, ?_⟩
    · obtain ⟨_,_,d,_⟩ := h.heat_equation ht f
      exact d.differentiableAt.differentiableWithinAt
    apply contDiffOn_of_locally_contDiffOn
    intro t ht
    change 0 < t at ht
    let a := t/2
    have ha : 0 < a := half_pos ht
    obtain ⟨g,hg,_⟩ := h.heat_operator_estimate ha f
    refine ⟨Ioi a, isOpen_Ioi, half_lt_self ht, ?_⟩
    have b : ContDiffOn ℝ n (fun s => s-a) (Ioi 0 ∩ Ioi a) := by fun_prop
    apply ((ih g).comp b (fun s hs => sub_pos.mpr (show a < s from hs.2))).neg.congr
    intro s hs
    have d := (h.heat_deriv hg (sub_pos.mpr (show a < s from hs.2))).scomp s
      ((hasDerivAt_id' s).sub_const a)
    rw [one_smul] at d
    apply HasDerivAt.deriv
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show a < s from hs.2)] with u hu
    change h.heat u f = h.heat (u-a) (h.heat a f)
    rw [← h.heat_add (sub_nonneg.mpr hu.le) ha.le, sub_add_cancel]

/-- The unit resolvent as a continuous linear map into F. -/
def unitLift : Lp ℝ 2 μ →L[ℝ] F :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  h.energyEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((h.transported.energyAlphaEquiv 1).toContinuousLinearMap.comp
      (h.transported.resolventEnergyMap 1 h.transported_closed))

theorem unitLift_eq (f : Lp ℝ 2 μ) : h.unitLift f = h.smooth 1 f := by
  rw [smooth, dite_eq_left zero_lt_one]
  unfold SymmetricForm.scaledResolvent
  rw [one_smul]
  rfl

/-- Recover the positive-time heat orbit in the form domain using the unit resolvent. -/
def heatLift (f : Lp ℝ 2 μ) (t : ℝ) : F :=
  h.unitLift (h.heat t f - deriv (fun s => h.heat s f) t)

theorem heatLift_smooth (f : Lp ℝ 2 μ) : ContDiffOn ℝ ∞ (h.heatLift f) (Ioi 0) := by
  have a := h.heat_smooth f
  exact (h.unitLift.contDiff.comp_contDiffOn
    (a.sub (a.deriv_of_isOpen isOpen_Ioi (by simp))))

theorem j_heatLift (f : Lp ℝ 2 μ) {t : ℝ} (ht : 0 < t) :
    D.j (h.heatLift f t) = h.heat t f := by
  obtain ⟨g,hg,d,_⟩ := h.heat_equation ht f
  rw [heatLift, h.unitLift_eq, d.deriv, sub_neg_eq_add]
  exact (h.operator_iff_resolvent _ _).mp hg

theorem heatLift_slice (f : Lp ℝ 2 μ) {t : ℝ} (ht : 0 < t) (v : F) :
    D.mass v (deriv (h.heatLift f) t) + D.energy (h.heatLift f t) v = 0 := by
  obtain ⟨g,⟨u,hu,he⟩,d,_⟩ := h.heat_equation ht f
  have a := ((h.heatLift_smooth f).differentiableOn (by simp) t ht).differentiableAt
    (Ioi_mem_nhds ht)
  have b := D.j.hasFDerivAt.comp_hasDerivAt t a.hasDerivAt
  have e : D.j (deriv (h.heatLift f) t) = -g := by
    apply HasDerivAt.unique b
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact h.j_heatLift f hs
  change inner ℝ (D.j v) (D.j (deriv (h.heatLift f) t)) + _ = 0
  rw [h.injective ((h.j_heatLift f ht).trans hu.symm), he, e, inner_neg_right, real_inner_comm]
  ring

end
end LiYau.FormData.IsDirichlet
