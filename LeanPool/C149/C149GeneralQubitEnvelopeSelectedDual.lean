/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitEnvelopeDual

/-! Attained scalar support maximum and the source branchwise minimizing
lambda. These strengthen the exact dual with concrete optimizer selection. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

/-- The printed maximum is an actual support maximum, including zero,
product, and compact-angle maximizing inputs. -/
theorem exists_Phi_support_maximizer (lam : ℝ) (hl : 0 ≤ lam) :
    ∃ xi,0≤ xi ∧ P.H xi-lam*xi=P.Phi lam := by
  have hz : P.H 0-lam*0=0 := by
    rw [P.H_initial 0 ⟨le_rfl,(mul_pos P.ha P.d_pos).le⟩]
    ring
  by_cases h0 : max (P.beta*max 0 (P.a-lam)) (P.phiAngle lam)≤ 0
  · refine ⟨0,le_rfl,?_⟩
    rw [hz,Phi,max_eq_left h0]
  · by_cases hp : P.phiAngle lam≤ P.beta*max 0 (P.a-lam)
    · have he : P.Phi lam=P.beta*max 0 (P.a-lam) := by
        rw [Phi,max_eq_left hp,max_eq_right (mul_nonneg P.beta_pos.le (le_max_left _ _))]
      by_cases hla : lam≤ P.a
      · refine ⟨P.beta,P.beta_pos.le,?_⟩
        rw [he,P.H_plateau P.beta le_rfl,max_eq_right (sub_nonneg.mpr hla)]
        ring
      · refine ⟨0,le_rfl,?_⟩
        rw [hz,he,max_eq_left (sub_nonpos.mpr (le_of_not_ge hla)),mul_zero]
    · have hphi : 0≤ P.phiAngle lam := by
        have hprod := mul_nonneg P.beta_pos.le (le_max_left 0 (P.a-lam))
        linarith [le_of_not_ge hp]
      have he : P.Phi lam=P.phiAngle lam := by rw [Phi,max_eq_right (le_of_not_ge
        hp),max_eq_right hphi]
      obtain ⟨z,hz,hm⟩ := P.exists_phiAngle lam
      obtain ⟨xi,hxi,hh⟩ := P.phiObjective_le_H_support lam z hz
      refine ⟨xi,hxi,?_⟩
      have hu := P.H_support_bound lam (P.Phi lam) xi (P.scalarSupport_Phi lam hl) hxi
      rw [←hm,←he] at hh
      linarith

/-- The same exact formula characterizes a supporting line simultaneously
for every G_z and for the product curve. -/
theorem Phi_le_iff_all_scalar_curves (lam intercept : ℝ) (hl : 0 ≤ lam) :
    P.Phi lam≤ intercept ↔
      (∀ xi,0≤ xi→P.a*min xi P.beta≤ intercept+lam*xi) ∧
      (∀ z∈Set.Icc P.d 1,∀ xi,0≤ xi→P.G z xi≤ intercept+lam*xi) := by
  constructor
  · intro hp
    have hs := (P.isScalarSupport_iff_Phi_le lam intercept).2 ⟨hl,hp⟩
    constructor
    · intro xi hxi
      exact (le_max_left _ _).trans (P.H_support_bound lam intercept xi hs hxi)
    · intro z hz xi hxi
      exact P.G_support_bound lam intercept z xi hs hz hxi
  · rintro ⟨hp,hg⟩
    obtain ⟨xi,hxi,he⟩ := P.exists_Phi_support_maximizer lam hl
    have h := P.H_le xi (intercept+lam*xi) (hp xi hxi) (fun z hz => hg z hz xi hxi)
    linarith

variable (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)

/-- Explicit minimizing lambda on each source branch. The equality case at
contact uses the contact lambda, and the saturated ray uses zero. -/
def envelopeDualLambda (xi : ℝ) : ℝ :=
  if xi≤ P.alpha*P.d then P.B P.d else
  if xi≤ P.alpha*P.zs then (P.B (xi/P.alpha))^2 else
  if xi≤ P.Cap P.zs then P.a else
  if xi<P.contactInput hqp hc hab then deriv P.H xi else
  if xi≤ P.beta then P.contactSlope hqp hc hab else 0

lemma exists_selected_envelope_support (xi : ℝ) (hxi : 0 ≤ xi) :
    ∃ intercept,P.IsScalarSupport (P.envelopeDualLambda hqp hc hab xi) intercept ∧
      intercept+P.envelopeDualLambda hqp hc hab xi*xi=P.envelope hqp hc hab xi := by
  have hsc := (P.contactInput_mem hqp hc hab).1
  have hads := P.branch_thresholds
  by_cases h1 : xi≤ P.alpha*P.d
  · have hxc : xi≤ P.contactInput hqp hc hab := by linarith [hads.2.1,hads.2.2.1]
    rw [envelopeDualLambda,ite_eq_left h1]
    refine ⟨0,P.scalarSupport_initial,?_⟩
    rw [P.envelope_before hqp hc hab xi hxc,P.H_initial xi ⟨hxi,h1⟩]
    ring
  · by_cases h2 : xi≤ P.alpha*P.zs
    · have hxc : xi≤ P.contactInput hqp hc hab := by linarith [hads.2.2.1]
      let v := xi/P.alpha
      have hvd : P.d≤ v := (le_div_iff₀ P.ha).2 (by nlinarith [le_of_not_ge h1])
      have hvzs : v≤ P.zs := (div_le_iff₀ P.ha).2 (by nlinarith)
      have hdt : P.d<P.t := by
        by_contra h
        have he : P.zs=P.d := max_eq_left (le_of_not_gt h)
        rw [he] at h2
        exact h1 h2
      have hvt : v≤ P.t := by simpa [zs,max_eq_right hdt.le] using hvzs
      rw [envelopeDualLambda,ite_eq_right h1,ite_eq_left h2]
      refine ⟨P.alpha*(P.w v-(P.B v)^2*v),P.scalarSupport_matched v ⟨hvd,hvt⟩,?_⟩
      rw [P.envelope_before hqp hc hab xi hxc,P.H_matched xi ⟨le_of_not_ge h1,h2⟩]
      have hv : P.alpha*v=xi := by dsimp [v]; field_simp [ne_of_gt P.ha]
      change _=P.alpha*P.w v
      nlinarith
    · by_cases h3 : xi≤ P.Cap P.zs
      · rw [envelopeDualLambda,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3]
        refine ⟨P.alpha*P.L P.zs,P.scalarSupport_linear,?_⟩
        rw [P.envelope_before hqp hc hab xi (h3.trans hsc.le),P.H_linear xi ⟨le_of_not_ge h2,h3⟩]
        ring
      · by_cases h4 : xi<P.contactInput hqp hc hab
        · obtain ⟨z,hz,hzx⟩ := P.exists_late_angle xi ⟨lt_of_not_ge h3,
            h4.trans (P.contactInput_mem hqp hc hab).2⟩
          have hzc : z<P.contactAngle hqp hc hab := by
            by_contra hn
            have h := P.Cap_strictMono.monotoneOn
              (P.zs_mem.1.trans (P.contactAngle_mem hqp hc hab).1.le)
              (P.zs_mem.1.trans hz.1.le) (le_of_not_gt hn)
            change P.contactInput hqp hc hab≤ P.Cap z at h
            rw [hzx] at h
            linarith
          have hd : deriv P.H xi=P.slope z := by rw [←hzx,P.deriv_H_capacity z hz.1 hz.2]
          rw [envelopeDualLambda,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4,hd]
          refine ⟨P.obj (P.slope z) z,P.scalarSupport_late_before_contact hqp hc hab z hz.1 hzc,?_⟩
          rw [P.envelope_before hqp hc hab xi h4.le,←hzx,
            P.H_curved_at_capacity z ⟨hz.1.le,hz.2.le⟩]
          dsimp only [obj]
          rw [P.Y_eq]
          ring
        · by_cases h5 : xi≤ P.beta
          · rw [envelopeDualLambda,ite_eq_right h1,ite_eq_right h2,ite_eq_right
            h3,ite_eq_right h4,ite_eq_left h5]
            refine ⟨P.a*P.beta-P.contactSlope hqp hc hab*P.beta,P.scalarSupport_contact hqp
              hc hab,?_⟩
            rw [P.envelope_middle hqp hc hab xi ⟨le_of_not_gt h4,h5⟩]
            ring
          · rw [envelopeDualLambda,ite_eq_right h1,ite_eq_right h2,ite_eq_right
            h3,ite_eq_right h4,ite_eq_right h5]
            refine ⟨P.a*P.beta,P.scalarSupport_saturation,?_⟩
            rw [P.envelope_after hqp hc hab xi (le_of_not_ge h5)]
            ring

theorem envelopeDualLambda_nonneg (xi : ℝ) (hxi : 0 ≤ xi) :
    0≤ P.envelopeDualLambda hqp hc hab xi := by
  obtain ⟨intercept,hs,he⟩ := P.exists_selected_envelope_support hqp hc hab xi hxi
  exact hs.1

theorem envelopeDualLambda_attains (xi : ℝ) (hxi : 0 ≤ xi) :
    P.envelopeDualLambda hqp hc hab xi*xi+P.Phi (P.envelopeDualLambda hqp hc hab xi)=
      P.envelope hqp hc hab xi := by
  obtain ⟨intercept,hs,he⟩ := P.exists_selected_envelope_support hqp hc hab xi hxi
  have hp := ((P.isScalarSupport_iff_Phi_le _ intercept).1 hs).2
  have h := P.envelope_le_Phi_line hqp hc hab _ xi hs.1 hxi
  linarith

end C149.GeneralQubitScalar.Params
