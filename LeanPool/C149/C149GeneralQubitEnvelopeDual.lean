/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitEnvelope

/-! Exact printed support formula, including lambda >= a clipping, and the
attained supporting-line dual for the actual least concave majorant. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

/-- The angular dual objective at `z`, with the extra-capacity term weighted by the positive part
of `a - lam`. -/
def phiObjective (lam z : ℝ) : ℝ :=
  P.alpha*(P.w z-lam*z)+(P.beta-P.alpha)*max 0 (P.a-lam)*P.m z

/-- The supremum of the angular dual objective on the closed interval `[d, 1]`. -/
def phiAngle (lam : ℝ) : ℝ := sSup (P.phiObjective lam '' Set.Icc P.d 1)

/-- Exactly the three entries in the printed formula (Phi), with the compact
inner maximum represented by its real supremum and proved attained below. -/
def Phi (lam : ℝ) : ℝ := max 0 (max (P.beta*max 0 (P.a-lam)) (P.phiAngle lam))

lemma continuousOn_phiObjective (lam : ℝ) :
    ContinuousOn (P.phiObjective lam) (Set.Icc P.d 1) := by
  have hw : ContinuousOn P.w (Set.Icc P.d 1) := by
    intro z hz
    exact (P.hasDerivAt_w z (P.d_pos.le.trans hz.1)).continuousAt.continuousWithinAt
  have hm : Continuous P.m := by unfold m C149.OnePlaneScalar.mPlus; fun_prop
  unfold phiObjective
  fun_prop

lemma exists_phiAngle (lam : ℝ) : ∃ z∈Set.Icc P.d 1, P.phiAngle lam=P.phiObjective lam z := by
  have hn : (Set.Icc P.d 1).Nonempty := ⟨P.d,le_rfl,P.d_le_one⟩
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn hn (P.continuousOn_phiObjective lam)
  refine ⟨z,hz,?_⟩
  apply le_antisymm
  · apply csSup_le (hn.image _)
    rintro _ ⟨v,hv,rfl⟩
    exact hmax hv
  · apply le_csSup
    · refine ⟨P.phiObjective lam z,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      exact hmax hv
    · exact ⟨z,hz,rfl⟩

lemma phiObjective_le_phiAngle (lam z : ℝ) (hz : z ∈ Set.Icc P.d 1) :
    P.phiObjective lam z≤ P.phiAngle lam := by
  apply le_csSup
  · exact (isCompact_Icc.image_of_continuousOn (P.continuousOn_phiObjective lam)).bddAbove
  · exact ⟨z,hz,rfl⟩

lemma Phi_le_iff (lam intercept : ℝ) : P.Phi lam≤ intercept ↔
    0≤ intercept ∧ P.beta*max 0 (P.a-lam)≤ intercept ∧
      ∀ z∈Set.Icc P.d 1,P.phiObjective lam z≤ intercept := by
  constructor
  · intro h
    refine ⟨(le_max_left _ _).trans h,(le_max_left _ _).trans ((le_max_right _ _).trans h),?_⟩
    intro z hz
    exact (P.phiObjective_le_phiAngle lam z hz).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans h))
  · rintro ⟨h0,hp,hz⟩
    apply max_le h0 (max_le hp ?_)
    obtain ⟨z,hm,he⟩ := P.exists_phiAngle lam
    rw [he]
    exact hz z hm

lemma scalarObjective_eq_max_phiObjective (lam z : ℝ) (hz : z ∈ Set.Icc P.d 1) :
    P.alpha*max 0 (P.B z-lam)*z+(P.beta-P.alpha)*max 0 (P.a-lam)*P.m z=
      max 0 (P.phiObjective lam z) := by
  have hz0 := P.d_pos.le.trans hz.1
  have hm0 : 0≤ P.m z := by rw [P.m_formula]; positivity
  by_cases hl : lam≤ P.a
  · have hb := P.a_le_B z ⟨hz0,hz.2⟩
    rw [max_eq_right (by linarith : 0≤ P.B z-lam)]
    have hnon : 0≤ P.phiObjective lam z := by
      unfold phiObjective w
      have h1 := mul_nonneg (mul_nonneg P.ha.le (show 0≤ P.B z-lam by linarith)) hz0
      have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr P.hab) (le_max_left 0 (P.a-lam))) hm0
      nlinarith
    rw [max_eq_right hnon]
    unfold phiObjective w
    ring
  · have hl' : P.a≤ lam := (le_of_not_ge hl)
    rw [max_eq_left (sub_nonpos.mpr hl')]
    simp only [mul_zero,zero_mul,add_zero]
    unfold phiObjective w
    simp only [max_eq_left (sub_nonpos.mpr hl'),mul_zero,zero_mul,add_zero]
    by_cases hb : P.B z≤ lam
    · rw [max_eq_left (sub_nonpos.mpr hb),mul_zero,zero_mul]
      symm
      apply max_eq_left
      have h := mul_nonpos_of_nonneg_of_nonpos P.ha.le
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hz0)
      nlinarith
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hb)),max_eq_right]
      · ring
      · have h := mul_nonneg P.ha.le
          (mul_nonneg (sub_nonneg.mpr (le_of_not_ge hb)) hz0)
        nlinarith

/-- Phi is exactly the least intercept of a nonnegative scalar support. This
proves the clipping in the formula even when lambda is at least a. -/
lemma isScalarSupport_iff_Phi_le (lam intercept : ℝ) :
    P.IsScalarSupport lam intercept ↔ 0≤ lam ∧ P.Phi lam≤ intercept := by
  rw [P.Phi_le_iff]
  constructor
  · rintro ⟨hl,h0,hp,hz⟩
    refine ⟨hl,h0,hp,?_⟩
    intro z hm
    have h := hz z hm
    rw [P.scalarObjective_eq_max_phiObjective lam z hm] at h
    exact (le_max_right _ _).trans h
  · rintro ⟨hl,h0,hp,hz⟩
    refine ⟨hl,h0,hp,?_⟩
    intro z hm
    rw [P.scalarObjective_eq_max_phiObjective lam z hm]
    exact max_le h0 (hz z hm)

lemma scalarSupport_Phi (lam : ℝ) (hl : 0 ≤ lam) : P.IsScalarSupport lam (P.Phi lam) :=
  (P.isScalarSupport_iff_Phi_le lam (P.Phi lam)).2 ⟨hl,le_rfl⟩

lemma phiObjective_le_H_support (lam z : ℝ) (hz : z ∈ Set.Icc P.d 1) :
    ∃ xi,0≤ xi ∧ P.phiObjective lam z≤ P.H xi-lam*xi := by
  by_cases hl : lam≤ P.a
  · refine ⟨P.Cap z,(P.Cap_pos z hz.1).le,?_⟩
    have hh := P.G_le_H z (P.Cap z) hz
    rw [P.G_at_capacity z hz.1] at hh
    rw [phiObjective,max_eq_right (sub_nonneg.mpr hl)]
    have he : P.alpha*(P.w z-lam*z)+(P.beta-P.alpha)*(P.a-lam)*P.m z=
        P.Y z-lam*P.Cap z := by
      rw [P.Y_eq]
      change _=P.a*(P.alpha*z+(P.beta-P.alpha)*P.m z)+P.alpha*(P.w
        z-P.a*z)-lam*(P.alpha*z+(P.beta-P.alpha)*P.m z)
      ring
    rw [he]
    linarith
  · refine ⟨P.alpha*z,mul_nonneg P.ha.le (P.d_pos.le.trans hz.1),?_⟩
    have hh := P.G_le_H z (P.alpha*z) hz
    rw [P.G_early z (P.alpha*z) hz.1 le_rfl] at hh
    rw [phiObjective,max_eq_left (sub_nonpos.mpr (le_of_not_ge hl))]
    simp only [mul_zero,zero_mul,add_zero]
    unfold w
    nlinarith

/-- Exact support maximum of all scalar G_z curves and the product curve,
equivalently of their literal pointwise maximum H. -/
theorem Phi_eq_scalar_support (lam : ℝ) (hl : 0 ≤ lam) :
    P.Phi lam=sSup ((fun xi => P.H xi-lam*xi) '' Set.Ici 0) := by
  let S := (fun xi => P.H xi-lam*xi) '' Set.Ici 0
  have hb : BddAbove S := by
    refine ⟨P.Phi lam,?_⟩
    rintro _ ⟨xi,hxi,rfl⟩
    have h := P.H_support_bound lam (P.Phi lam) xi (P.scalarSupport_Phi lam hl) hxi
    linarith
  have h0 : (0:ℝ)∈S := by
    refine ⟨0,by norm_num,?_⟩
    dsimp only
    rw [P.H_initial 0 ⟨le_rfl,(mul_pos P.ha P.d_pos).le⟩]
    ring
  have hs0 : 0≤ sSup S := le_csSup hb h0
  apply le_antisymm
  · apply (P.Phi_le_iff lam _).2
    refine ⟨hs0,?_,?_⟩
    · by_cases he : lam≤ P.a
      · rw [max_eq_right (sub_nonneg.mpr he)]
        have h := le_csSup hb (show P.H P.beta-lam*P.beta∈S from ⟨P.beta,P.beta_pos.le,rfl⟩)
        rw [P.H_plateau P.beta le_rfl] at h
        nlinarith
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge he)),mul_zero]
        exact hs0
    · intro z hz
      obtain ⟨xi,hxi,hh⟩ := P.phiObjective_le_H_support lam z hz
      exact hh.trans (le_csSup hb ⟨xi,hxi,rfl⟩)
  · apply csSup_le ⟨0,h0⟩
    rintro _ ⟨xi,hxi,rfl⟩
    have h := P.H_support_bound lam (P.Phi lam) xi (P.scalarSupport_Phi lam hl) hxi
    linarith

variable (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)

lemma envelope_le_Phi_line (lam xi : ℝ) (hl : 0 ≤ lam) (hxi : 0 ≤ xi) :
    P.envelope hqp hc hab xi≤ lam*xi+P.Phi lam := by
  have h := P.envelope_le_support hqp hc hab lam (P.Phi lam) xi (P.scalarSupport_Phi lam hl) hxi
  linarith

theorem exists_envelope_dual_minimizer (xi : ℝ) (hxi : 0 ≤ xi) :
    ∃ lam,0≤ lam ∧ lam*xi+P.Phi lam=P.envelope hqp hc hab xi := by
  obtain ⟨lam,intercept,hs,he⟩ := P.exists_envelope_support hqp hc hab xi hxi
  have hp := ((P.isScalarSupport_iff_Phi_le lam intercept).1 hs).2
  refine ⟨lam,hs.1,?_⟩
  have h := P.envelope_le_Phi_line hqp hc hab lam xi hs.1 hxi
  linarith

/-- The source infimum is attained for every nonnegative input. -/
theorem envelope_eq_dual_infimum (xi : ℝ) (hxi : 0 ≤ xi) :
    P.envelope hqp hc hab xi=sInf ((fun lam => lam*xi+P.Phi lam) '' Set.Ici 0) := by
  let S := (fun lam => lam*xi+P.Phi lam) '' Set.Ici 0
  have hb : BddBelow S := by
    refine ⟨P.envelope hqp hc hab xi,?_⟩
    rintro _ ⟨lam,hl,rfl⟩
    exact P.envelope_le_Phi_line hqp hc hab lam xi hl hxi
  obtain ⟨lam,hl,he⟩ := P.exists_envelope_dual_minimizer hqp hc hab xi hxi
  apply le_antisymm
  · apply le_csInf (Set.image_nonempty.mpr ⟨0,le_rfl⟩)
    rintro _ ⟨l,hl',rfl⟩
    exact P.envelope_le_Phi_line hqp hc hab l xi hl' hxi
  · rw [←he]
    exact csInf_le hb ⟨lam,hl,rfl⟩

end C149.GeneralQubitScalar.Params
