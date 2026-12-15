/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitLateScalarLine
public import LeanPool.C149.C149GeneralContactStrict
public import LeanPool.C149.C149GeneralQubitConcavity

/-! The manuscript's actual least concave majorant of the literal qubit curve.
No shape or contact premise is assumed: all control and contact facts are
inherited from the literal scalar optimization under the strict source controls. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)
variable (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)

/-- The qubit envelope that follows `H` through the contact input, the contact line through
saturation, and the constant plateau thereafter. -/
def envelope (xi : ℝ) : ℝ :=
  if xi≤ P.contactInput hqp hc hab then P.H xi else
  if xi≤ P.beta then P.a*P.beta-P.contactSlope hqp hc hab*(P.beta-xi)
  else P.a*P.beta

lemma envelope_before (xi : ℝ) (hxi : xi ≤ P.contactInput hqp hc hab) :
    P.envelope hqp hc hab xi=P.H xi := by simp [envelope,hxi]
lemma envelope_middle (xi : ℝ) (hxi : xi ∈ Set.Icc (P.contactInput hqp hc hab) P.beta) :
    P.envelope hqp hc hab xi=P.a*P.beta-P.contactSlope hqp hc hab*(P.beta-xi) := by
  by_cases he : xi=P.contactInput hqp hc hab
  · rw [he,P.envelope_before hqp hc hab _ le_rfl]
    have ht := P.contact_tangent hqp hc hab
    rw [P.deriv_H_contact hqp hc hab] at ht
    linarith
  · have hh : ¬xi≤ P.contactInput hqp hc hab := by exact fun h => he (le_antisymm h hxi.1)
    simp [envelope,hh,hxi.2]
lemma envelope_after (xi : ℝ) (hxi : P.beta ≤ xi) :
    P.envelope hqp hc hab xi=P.a*P.beta := by
  by_cases he : xi=P.beta
  · rw [he,P.envelope_middle hqp hc hab _ ⟨(P.contactInput_lt_beta hqp hc hab).le,le_rfl⟩]
    ring
  · have hh : ¬xi≤ P.contactInput hqp hc hab := by linarith [P.contactInput_lt_beta hqp hc hab]
    have hb : ¬xi≤ P.beta := by exact fun h => he (le_antisymm h hxi)
    simp [envelope,hh,hb]

lemma envelope_chord (xi : ℝ) (hxi : xi ∈ Set.Icc (P.contactInput hqp hc hab) P.beta) :
    P.envelope hqp hc hab xi=
      ((P.beta-xi)/(P.beta-P.contactInput hqp hc hab))*P.H (P.contactInput hqp hc hab)+
      ((xi-P.contactInput hqp hc hab)/(P.beta-P.contactInput hqp hc hab))*(P.a*P.beta) := by
  rw [P.envelope_middle hqp hc hab xi hxi]
  have ht := P.contact_tangent hqp hc hab
  rw [P.deriv_H_contact hqp hc hab] at ht
  have he : P.H (P.contactInput hqp hc hab)=P.a*P.beta-
      (P.beta-P.contactInput hqp hc hab)*P.contactSlope hqp hc hab := by linarith
  rw [he]
  field_simp [ne_of_gt (sub_pos.mpr (P.contactInput_lt_beta hqp hc hab))]
  ring

lemma H_le_envelope (xi : ℝ) : P.H xi≤ P.envelope hqp hc hab xi := by
  by_cases hh : xi≤ P.contactInput hqp hc hab
  · rw [P.envelope_before hqp hc hab xi hh]
  · by_cases hb : xi<P.beta
    · rw [P.envelope_middle hqp hc hab xi ⟨(le_of_not_ge hh),hb.le⟩]
      have h := P.H_le_contactLine hqp hc hab xi hb
      simpa only [C149.GeneralAllocationTaylor.contactLine,P.deriv_H_contact hqp hc hab] using h
    · rw [P.envelope_after hqp hc hab xi (le_of_not_gt hb)]
      exact P.H_le_saturation xi

/-- Every actual nonnegative scalar supporting line majorizes the joined envelope. -/
lemma envelope_le_support (lam intercept xi : ℝ) (hs : P.IsScalarSupport lam intercept)
    (hxi : 0 ≤ xi) : P.envelope hqp hc hab xi≤ intercept+lam*xi := by
  by_cases hh : xi≤ P.contactInput hqp hc hab
  · rw [P.envelope_before hqp hc hab xi hh]
    exact P.H_support_bound lam intercept xi hs hxi
  · by_cases hb : xi≤ P.beta
    · have hxc := le_of_not_ge hh
      let c := P.contactInput hqp hc hab
      let t := (P.beta-xi)/(P.beta-c)
      let s := (xi-c)/(P.beta-c)
      have hgap : 0<P.beta-c := sub_pos.mpr (P.contactInput_lt_beta hqp hc hab)
      have ht : 0≤ t := div_nonneg (sub_nonneg.mpr hb) hgap.le
      have hS : 0≤ s := div_nonneg (sub_nonneg.mpr hxc) hgap.le
      have hsum : t+s=1 := by dsimp [t,s]; field_simp; ring
      have hcost : t*c+s*P.beta=xi := by dsimp [t,s]; field_simp; ring
      have h1 := mul_le_mul_of_nonneg_left
        (P.H_support_bound lam intercept c hs (P.contactInput_pos hqp hc hab).le) ht
      have h2 := mul_le_mul_of_nonneg_left
        (P.H_support_bound lam intercept P.beta hs P.beta_pos.le) hS
      rw [P.H_plateau P.beta le_rfl] at h2
      rw [P.envelope_chord hqp hc hab xi ⟨hxc,hb⟩]
      change t*P.H c+s*(P.a*P.beta)≤ intercept+lam*xi
      nlinarith [congrArg (fun v : ℝ => v*intercept) hsum,
        congrArg (fun v : ℝ => lam*v) hcost]
    · rw [P.envelope_after hqp hc hab xi (le_of_not_ge hb)]
      have h := P.H_support_bound lam intercept P.beta hs P.beta_pos.le
      rw [P.H_plateau P.beta le_rfl] at h
      have hm := mul_nonneg hs.1 (sub_nonneg.mpr (le_of_not_ge hb))
      nlinarith

lemma scalarSupport_contact :
    P.IsScalarSupport (P.contactSlope hqp hc hab)
      (P.a*P.beta-P.contactSlope hqp hc hab*P.beta) := by
  let z := P.contactAngle hqp hc hab
  have hz := P.contactAngle_mem hqp hc hab
  have hs := P.contactSlope_bounds hqp hc hab
  have hJ := P.J_contactAngle hqp hc hab
  have he : P.obj (P.contactSlope hqp hc hab) z=
      P.a*P.beta-P.contactSlope hqp hc hab*P.beta := by
    change P.Y z+(P.beta-P.Cap z)*P.slope z-P.a*P.beta=0 at hJ
    change P.Y z-P.slope z*P.Cap z=_
    change _=P.a*P.beta-P.slope z*P.beta
    linarith
  refine ⟨hs.1.le,?_,?_,?_⟩
  · nlinarith [mul_nonneg P.beta_pos.le (sub_nonneg.mpr hs.2.le)]
  · rw [max_eq_right (sub_nonneg.mpr hs.2.le)]
    ring_nf
    rfl
  · intro u hu
    rw [←P.obj_eq_scalarObjective (P.contactSlope hqp hc hab) u hs.2.le hu,←he]
    exact P.obj_slope_max hc z u hz.1 hz.2.le hu

lemma scalarSupport_saturation : P.IsScalarSupport 0 (P.a*P.beta) := by
  refine ⟨le_rfl,mul_nonneg P.a_pos.le P.beta_pos.le,?_,?_⟩
  · rw [sub_zero, max_eq_right P.a_pos.le]
    ring_nf
    rfl
  · intro z hz
    rw [sub_zero,sub_zero,max_eq_right (P.B_pos z (P.d_pos.le.trans hz.1)).le,
      max_eq_right P.a_pos.le]
    have hh := P.G_le_H z (P.Cap z) hz
    rw [P.G_at_capacity z hz.1] at hh
    have h := hh.trans (P.H_le_saturation (P.Cap z))
    change P.alpha*z*P.B z+(P.beta-P.alpha)*P.a*P.m z≤_ at h
    nlinarith

/-- The supporting lines are actual scalar supports, with equality at each
point of the explicit envelope. In particular, the infimum below is attained. -/
theorem exists_envelope_support (xi : ℝ) (hxi : 0 ≤ xi) :
    ∃ lam intercept, P.IsScalarSupport lam intercept ∧
      intercept+lam*xi=P.envelope hqp hc hab xi := by
  by_cases hh : xi<P.contactInput hqp hc hab
  · obtain ⟨lam,intercept,hs,he⟩ := P.exists_support_before_contact hqp hc hab xi hxi hh
    exact ⟨lam,intercept,hs,by rwa [P.envelope_before hqp hc hab xi hh.le]⟩
  · by_cases hb : xi≤ P.beta
    · refine ⟨P.contactSlope hqp hc hab,P.a*P.beta-P.contactSlope hqp hc hab*P.beta,
        P.scalarSupport_contact hqp hc hab,?_⟩
      rw [P.envelope_middle hqp hc hab xi ⟨le_of_not_gt hh,hb⟩]
      ring
    · exact ⟨0,P.a*P.beta,P.scalarSupport_saturation,by
        rw [P.envelope_after hqp hc hab xi (le_of_not_ge hb)]; ring⟩

theorem concaveOn_envelope : ConcaveOn ℝ (Set.Ici 0) (P.envelope hqp hc hab) := by
  apply concaveOn_of_affine_support _ _ (convex_Ici _)
  intro xi hxi
  obtain ⟨lam,intercept,hs,he⟩ := P.exists_envelope_support hqp hc hab xi hxi
  exact ⟨lam,intercept,he,fun y hy => P.envelope_le_support hqp hc hab lam intercept y hs hy⟩

/-- Genuine leastness among all real concave majorants on the nonnegative ray. -/
theorem envelope_le_of_concave_majorant (f : ℝ → ℝ)
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hmajor : ∀ xi, 0 ≤ xi → P.H xi ≤ f xi)
    (xi : ℝ) (hxi : 0 ≤ xi) : P.envelope hqp hc hab xi≤ f xi := by
  by_cases hh : xi≤ P.contactInput hqp hc hab
  · rw [P.envelope_before hqp hc hab xi hh]
    exact hmajor xi hxi
  · by_cases hb : xi≤ P.beta
    · let c := P.contactInput hqp hc hab
      let t := (P.beta-xi)/(P.beta-c)
      let s := (xi-c)/(P.beta-c)
      have hgap : 0<P.beta-c := sub_pos.mpr (P.contactInput_lt_beta hqp hc hab)
      have ht : 0≤ t := div_nonneg (sub_nonneg.mpr hb) hgap.le
      have hs : 0≤ s := div_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) hgap.le
      have hsum : t+s=1 := by dsimp [t,s]; field_simp; ring
      have hcost : t*c+s*P.beta=xi := by dsimp [t,s]; field_simp; ring
      have hconc := hf.2 (P.contactInput_pos hqp hc hab).le P.beta_pos.le ht hs hsum
      simp only [smul_eq_mul] at hconc
      rw [hcost] at hconc
      have h1 := mul_le_mul_of_nonneg_left (hmajor c (P.contactInput_pos hqp hc hab).le) ht
      have h2 := mul_le_mul_of_nonneg_left (hmajor P.beta P.beta_pos.le) hs
      rw [P.H_plateau P.beta le_rfl] at h2
      rw [P.envelope_chord hqp hc hab xi ⟨le_of_not_ge hh,hb⟩]
      change t*P.H c+s*(P.a*P.beta)≤ f xi
      linarith
    · rw [P.envelope_after hqp hc hab xi (le_of_not_ge hb)]
      have h := hmajor xi hxi
      rw [P.H_plateau xi (le_of_not_ge hb)] at h
      exact h

end C149.GeneralQubitScalar.Params
