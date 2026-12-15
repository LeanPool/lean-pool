/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitContact

/-! General unique tangent contact and exact derivative/sign structure of literal H. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)
variable (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
/-- The unique angle between `zs` and `1` where the tangent residual `J` vanishes. -/
def contactAngle : ℝ := Classical.choose (P.existsUnique_contact hqp hc hab).exists
/-- The input capacity at the unique contact angle. -/
def contactInput : ℝ := P.Cap (P.contactAngle hqp hc hab)
/-- The slope of the profile tangent at the contact input. -/
def contactSlope : ℝ := P.slope (P.contactAngle hqp hc hab)
lemma contactAngle_mem : P.contactAngle hqp hc hab∈Set.Ioo P.zs 1 :=
  (Classical.choose_spec (P.existsUnique_contact hqp hc hab).exists).1
lemma J_contactAngle : P.J (P.contactAngle hqp hc hab)=0 :=
  (Classical.choose_spec (P.existsUnique_contact hqp hc hab).exists).2
lemma contactInput_mem : P.contactInput hqp hc hab∈Set.Ioo (P.Cap P.zs) (P.Cap 1) := by
  have hv := P.contactAngle_mem hqp hc hab
  exact ⟨P.Cap_strictMono P.zs_mem.1 (le_trans P.zs_mem.1 hv.1.le) hv.1,
    P.Cap_strictMono (le_trans P.zs_mem.1 hv.1.le) P.d_le_one hv.2⟩
lemma contactInput_pos : 0<P.contactInput hqp hc hab :=
  P.Cap_pos _ (le_trans P.zs_mem.1 (P.contactAngle_mem hqp hc hab).1.le)
lemma contactInput_lt_beta : P.contactInput hqp hc hab<P.beta :=
  lt_trans (P.contactInput_mem hqp hc hab).2 (P.Cap_one_lt_beta hab)
lemma contactSlope_bounds : 0<P.contactSlope hqp hc hab ∧ P.contactSlope hqp hc hab<P.a :=
  P.slope_bounds hc _ (P.contactAngle_mem hqp hc hab).1
lemma deriv_H_contact : deriv P.H (P.contactInput hqp hc hab)=P.contactSlope hqp hc hab :=
  P.deriv_H_capacity _ (P.contactAngle_mem hqp hc hab).1 (P.contactAngle_mem hqp hc hab).2
lemma contact_tangent :
    P.H (P.contactInput hqp hc hab)+(P.beta-P.contactInput hqp hc hab)*
      deriv P.H (P.contactInput hqp hc hab)=P.a*P.beta := by
  rw [P.deriv_H_contact hqp hc hab]
  have h := P.J_contactAngle hqp hc hab
  rw [J] at h
  rw [contactInput,P.H_curved_at_capacity _ ⟨(P.contactAngle_mem hqp hc hab).1.le,
    (P.contactAngle_mem hqp hc hab).2.le⟩]
  rw [P.Y_eq] at h
  exact sub_eq_zero.mp h
lemma deriv2_H_contact_neg : deriv (deriv P.H) (P.contactInput hqp hc hab)<0 :=
  P.deriv2_H_late_neg hc _ (P.contactInput_mem hqp hc hab)

/-- The tangent to `H` at `x` evaluated at `beta`, minus the endpoint output `a * beta`. -/
def tangentResidual (x : ℝ) : ℝ := P.H x+(P.beta-x)*deriv P.H x-P.a*P.beta
lemma tangentResidual_capacity (z : ℝ) (hz : z ∈ Set.Ioo P.zs 1) :
    P.tangentResidual (P.Cap z)=P.J z := by
  rw [tangentResidual,P.deriv_H_capacity z hz.1 hz.2,
    P.H_curved_at_capacity z ⟨hz.1.le,hz.2.le⟩,J,P.Y_eq]
lemma tangentResidual_contact : P.tangentResidual (P.contactInput hqp hc hab)=0 := by
  rw [tangentResidual,P.contact_tangent hqp hc hab,sub_self]
lemma tangentResidual_pos_before (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1))
    (hbefore : x < P.contactInput hqp hc hab) : 0<P.tangentResidual x := by
  obtain ⟨z,hz,he⟩ := P.exists_late_angle x hx
  have hzz : z<P.contactAngle hqp hc hab := by
    by_contra hn
    have h := P.Cap_strictMono.monotoneOn
      (le_trans P.zs_mem.1 (P.contactAngle_mem hqp hc hab).1.le)
      (le_trans P.zs_mem.1 hz.1.le) (le_of_not_gt hn)
    change P.contactInput hqp hc hab≤P.Cap z at h
    rw [he] at h
    linarith
  have h := P.J_strictAnti hc hab ⟨hz.1,hz.2.le⟩
    ⟨(P.contactAngle_mem hqp hc hab).1,(P.contactAngle_mem hqp hc hab).2.le⟩ hzz
  rw [P.J_contactAngle hqp hc hab] at h
  rwa [←he,P.tangentResidual_capacity z hz]
lemma tangentResidual_neg_after (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1))
    (hafter : P.contactInput hqp hc hab < x) : P.tangentResidual x<0 := by
  obtain ⟨z,hz,he⟩ := P.exists_late_angle x hx
  have hzz : P.contactAngle hqp hc hab<z := by
    by_contra hn
    have h := P.Cap_strictMono.monotoneOn (le_trans P.zs_mem.1 hz.1.le)
      (le_trans P.zs_mem.1 (P.contactAngle_mem hqp hc hab).1.le) (le_of_not_gt hn)
    change P.Cap z≤P.contactInput hqp hc hab at h
    rw [he] at h
    linarith
  have h := P.J_strictAnti hc hab
    ⟨(P.contactAngle_mem hqp hc hab).1,(P.contactAngle_mem hqp hc hab).2.le⟩
    ⟨hz.1,hz.2.le⟩ hzz
  rw [P.J_contactAngle hqp hc hab] at h
  rwa [←he,P.tangentResidual_capacity z hz]
lemma contact_unique_input (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1))
    (hres : P.tangentResidual x = 0) : x=P.contactInput hqp hc hab := by
  rcases lt_trichotomy x (P.contactInput hqp hc hab) with h | h | h
  · have hp := P.tangentResidual_pos_before hqp hc hab x hx h; linarith
  · exact h
  · have hn := P.tangentResidual_neg_after hqp hc hab x hx h; linarith
lemma hasDerivAt_tangentResidual (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1)) :
    HasDerivAt P.tangentResidual ((P.beta-x)*deriv (deriv P.H) x) x := by
  have h := (((P.differentiableAt_H_late x hx).hasDerivAt).add
    (((hasDerivAt_const x P.beta).sub (hasDerivAt_id x)).mul
      (P.hasDerivAt_deriv_H_late x hx))).sub_const (P.a*P.beta)
  convert h using 1
  · rfl
  · dsimp; ring
lemma strict_contact_tangent (x : ℝ) (hx : x ∈ Set.Ioo (P.Cap P.zs) (P.Cap 1))
    (hne : x ≠ P.contactInput hqp hc hab) :
    P.H x<P.H (P.contactInput hqp hc hab)+deriv P.H (P.contactInput hqp hc hab)*
      (x-P.contactInput hqp hc hab) := by
  obtain ⟨z,hz,he⟩ := P.exists_late_angle x hx
  have hne' : z≠P.contactAngle hqp hc hab := by
    intro hh; apply hne; rw [←he,hh]; rfl
  have h := P.obj_slope_strict_max hc (P.contactAngle hqp hc hab) z
    (P.contactAngle_mem hqp hc hab).1 (P.contactAngle_mem hqp hc hab).2.le
    ⟨le_trans P.zs_mem.1 hz.1.le,hz.2.le⟩ hne'
  have hxY : P.H x=P.Y z := by
    rw [←he,P.H_curved_at_capacity z ⟨hz.1.le,hz.2.le⟩,P.Y_eq]
  have hcY : P.H (P.contactInput hqp hc hab)=P.Y (P.contactAngle hqp hc hab) := by
    rw [contactInput,P.H_curved_at_capacity _ ⟨(P.contactAngle_mem hqp hc hab).1.le,
      (P.contactAngle_mem hqp hc hab).2.le⟩,P.Y_eq]
  rw [hxY,hcY,P.deriv_H_contact hqp hc hab]
  dsimp only [obj] at h
  change P.Y z<P.Y (P.contactAngle hqp hc hab)+P.slope (P.contactAngle hqp hc hab)*
    (x-P.Cap (P.contactAngle hqp hc hab))
  rw [he] at h
  linarith
lemma source_contact_residual (z : ℝ) (hz : P.d < z) :
    P.alpha*(P.cp z*P.L z+(P.beta-P.Cap z)*(P.wp z-P.a))=P.cp z*P.J z := by
  rw [J,P.Y_eq,P.slope_eq z hz]
  field_simp [ne_of_gt (P.cp_pos z hz)]
  ring

end C149.GeneralQubitScalar.Params
