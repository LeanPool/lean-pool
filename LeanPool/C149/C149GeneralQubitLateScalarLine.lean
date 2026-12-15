/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitSmoothness
public import LeanPool.C149.C149GeneralQubitEarlySupport

/-! Printed scalar supporting lines on every input preceding the general contact. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)
lemma obj_eq_scalarObjective (lambda z : ℝ) (hl : lambda ≤ P.a) (hz : z ∈ Set.Icc P.d 1) :
    P.obj lambda z=P.alpha*max 0 (P.B z-lambda)*z+
      (P.beta-P.alpha)*max 0 (P.a-lambda)*P.m z := by
  have hb := P.a_le_B z ⟨le_trans P.d_pos.le hz.1,hz.2⟩
  rw [max_eq_right (by linarith : 0≤P.B z-lambda),max_eq_right (sub_nonneg.mpr hl)]
  dsimp only [obj,Y,C149.ScalarSupportMax.outputValue,Cap,C149.ScalarSupportMax.capacity,w,B,a,m]
  ring
lemma scalarSupport_late_before_contact (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (z : ℝ) (hz : P.zs < z) (hzc : z < P.contactAngle hqp hc hab) :
    P.IsScalarSupport (P.slope z) (P.obj (P.slope z) z) := by
  have hz1 : z<1 := lt_trans hzc (P.contactAngle_mem hqp hc hab).2
  have hs := P.slope_bounds hc z hz
  have hJ := P.J_strictAnti hc hab ⟨hz,hz1.le⟩
    ⟨(P.contactAngle_mem hqp hc hab).1,(P.contactAngle_mem hqp hc hab).2.le⟩ hzc
  rw [P.J_contactAngle hqp hc hab] at hJ
  have hprod : P.beta*(P.a-P.slope z)<P.obj (P.slope z) z := by
    dsimp only [J,obj] at hJ ⊢
    linarith
  refine ⟨hs.1.le,?_,?_,?_⟩
  · exact le_trans (mul_nonneg P.beta_pos.le (sub_nonneg.mpr hs.2.le)) hprod.le
  · rw [max_eq_right (sub_nonneg.mpr hs.2.le)]; exact hprod.le
  · intro u hu
    rw [←P.obj_eq_scalarObjective (P.slope z) u hs.2.le hu]
    exact P.obj_slope_max hc z u hz hz1.le hu
lemma exists_late_support (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (x : ℝ) (hx : x ∈ Set.Ico (P.Cap P.zs) (P.contactInput hqp hc hab)) :
    ∃ lambda intercept, P.IsScalarSupport lambda intercept ∧ intercept+lambda*x=P.H x := by
  rcases hx.1.eq_or_lt with he | he
  · refine ⟨P.a,P.alpha*P.L P.zs,P.scalarSupport_linear,?_⟩
    rw [←he,P.H_curved_at_capacity P.zs ⟨le_rfl,P.zs_mem.2⟩]
    ring
  · have hxs : x<P.Cap 1 := lt_trans hx.2 (P.contactInput_mem hqp hc hab).2
    obtain ⟨z,hz,hzx⟩ := P.exists_late_angle x ⟨he,hxs⟩
    have hzc : z<P.contactAngle hqp hc hab := by
      by_contra hn
      have h := P.Cap_strictMono.monotoneOn
        (le_trans P.zs_mem.1 (P.contactAngle_mem hqp hc hab).1.le)
        (le_trans P.zs_mem.1 hz.1.le) (le_of_not_gt hn)
      change P.contactInput hqp hc hab≤P.Cap z at h
      rw [hzx] at h
      linarith [hx.2]
    refine ⟨P.slope z,P.obj (P.slope z) z,P.scalarSupport_late_before_contact hqp hc hab z
      hz.1 hzc,?_⟩
    have hH : P.H x=P.Y z := by
      rw [←hzx,P.H_curved_at_capacity z ⟨hz.1.le,hz.2.le⟩,P.Y_eq]
    rw [hH]
    dsimp only [obj]
    rw [hzx]
    ring
lemma exists_support_before_contact (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (x : ℝ) (hx0 : 0 ≤ x) (hxc : x < P.contactInput hqp hc hab) :
    ∃ lambda intercept, P.IsScalarSupport lambda intercept ∧ intercept+lambda*x=P.H x := by
  rcases le_total x (P.Cap P.zs) with h | h
  · exact P.exists_early_support x ⟨hx0,h⟩
  · exact P.exists_late_support hqp hc hab x ⟨h,hxc⟩

end C149.GeneralQubitScalar.Params
