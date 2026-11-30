/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitLiteralHContact

/-! Appendix C continuous active-fraction prerequisites at the certified controls.
The profile used here is the literal compact fixed-control H. Derivatives are
proved from its already constructed local capacity inverse, not assumed.
No global concavity, adjacent-integer theorem or Taylor remainder is asserted. -/

@[expose] public section


noncomputable section
namespace C149.QubitContinuousAllocationContact
open C149.DRE46Scalar C149.QubitLateScalar C149.QubitUniqueContact
open C149.QubitLiteralHDerivatives C149.QubitLiteralHContact
open Filter
open scoped Topology

/-- Actual scalar input of an active fraction in Appendix C, beta=2. -/
def activeInput (xi u : ℝ) : ℝ := 2-(2-xi)/u
/-- The manuscript's continuous relaxation, at a beta=3/2. -/
def allocationValue (xi u : ℝ) : ℝ := (3/2:ℝ)+u*(literalH (activeInput xi u)-3/2)
/-- Active fraction selected by the genuine contact. -/
def theta (xi : ℝ) : ℝ := (2-xi)/(2-xidagger)
/-- Tangent-through-product residual of literal H. -/
def tangentResidual (y : ℝ) : ℝ := literalH y+(2-y)*deriv literalH y-3/2

theorem contact_gap_pos : 0 < 2-xidagger := by linarith [xidagger_bounds.2]

theorem theta_mem (xi : ℝ) (hxi : xidagger < xi) (hxi2 : xi < 2) :
    theta xi ∈ Set.Ioo (0:ℝ) 1 := by
  constructor
  · exact div_pos (sub_pos.mpr hxi2) contact_gap_pos
  · apply (div_lt_one contact_gap_pos).2
    linarith

theorem activeInput_theta (xi : ℝ) (hxi2 : xi < 2) :
    activeInput xi (theta xi)=xidagger := by
  dsimp [activeInput,theta]
  field_simp [ne_of_gt (sub_pos.mpr hxi2),ne_of_gt contact_gap_pos]
  ring

theorem hasDerivAt_activeInput (xi u : ℝ) (hu : u ≠ 0) :
    HasDerivAt (activeInput xi) ((2-xi)/u^2) u := by
  have h := (hasDerivAt_const u (2:ℝ)).sub
    ((hasDerivAt_const u (2-xi)).div (hasDerivAt_id u) hu)
  convert h using 1
  · rfl
  · dsimp
    ring

/-- First derivative is actual, throughout the complete open curved branch. -/
theorem hasDerivAt_allocationValue (xi u : ℝ) (hu : u ≠ 0)
    (hy : activeInput xi u ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) :
    HasDerivAt (allocationValue xi) (tangentResidual (activeInput xi u)) u := by
  have hH := (differentiableAt_literalH_interior _ hy).hasDerivAt
  have h := (hasDerivAt_const u (3/2:ℝ)).add
    ((hasDerivAt_id u).mul ((hH.comp u (hasDerivAt_activeInput xi u hu)).sub_const (3/2)))
  convert h using 1
  · rfl
  · dsimp [tangentResidual,activeInput]
    field_simp
    ring

theorem deriv_allocationValue (xi u : ℝ) (hu : u ≠ 0)
    (hy : activeInput xi u ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) :
    deriv (allocationValue xi) u =
      literalH (activeInput xi u)+(2-activeInput xi u)*deriv literalH (activeInput xi u)-3/2 :=
  (hasDerivAt_allocationValue xi u hu hy).deriv

/-- Literal tangent residual is exactly the established source residual. -/
theorem tangentResidual_capacity (v : ℝ) (hv : v ∈ Set.Ioo d 1) :
    tangentResidual (C v)=J v := by
  have hh : literalH (C v)=Y v := C149.QubitLatePhysical.H_at_capacity v hv.1 hv.2.le
  rw [tangentResidual,hh,deriv_literalH_capacity v hv.1 hv.2]
  rfl

theorem tangentResidual_contact : tangentResidual xidagger=0 := by
  dsimp [tangentResidual]
  linarith [literalH_contact_tangent]

/-- The first derivative vanishes at the source-selected fraction. -/
theorem hasDerivAt_allocationValue_theta (xi : ℝ) (hxi : xidagger < xi) (hxi2 : xi < 2) :
    HasDerivAt (allocationValue xi) 0 (theta xi) := by
  have hy : activeInput xi (theta xi) ∈ Set.Ioo (24/25:ℝ) (9/5) := by
    rw [activeInput_theta xi hxi2]
    exact ⟨by linarith [xidagger_bounds.1],xidagger_bounds.2⟩
  have h := hasDerivAt_allocationValue xi (theta xi) (ne_of_gt (theta_mem xi hxi hxi2).1) hy
  rwa [activeInput_theta xi hxi2,tangentResidual_contact] at h

theorem deriv_allocationValue_theta (xi : ℝ) (hxi : xidagger < xi) (hxi2 : xi < 2) :
    deriv (allocationValue xi) (theta xi)=0 :=
  (hasDerivAt_allocationValue_theta xi hxi hxi2).deriv

/-- No derivative premise is supplied: regularity of H' comes from the genuine
literal-H capacity inverse at every curved point. -/
theorem hasDerivAt_tangentResidual (y : ℝ)
    (hy : y ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) :
    HasDerivAt tangentResidual ((2-y)*deriv (deriv literalH) y) y := by
  obtain ⟨v,hv,hCv⟩ := exists_interior_angle y hy
  have hH := (differentiableAt_literalH_interior y hy).hasDerivAt
  have hD : HasDerivAt (deriv literalH) (deriv (deriv literalH) y) y := by
    have h := (hasDerivAt_deriv_literalH_capacity v hv.1 hv.2).differentiableAt.hasDerivAt
    simpa only [hCv] using h
  have h := (hH.add (((hasDerivAt_const y (2:ℝ)).sub (hasDerivAt_id y)).mul hD)).sub_const (3/2)
  convert h using 1
  · rfl
  · dsimp
    ring

/-- The actual first derivative agrees locally with the calculated residual. -/
theorem deriv_allocationValue_eventuallyEq (xi u : ℝ) (hu : u ≠ 0)
    (hy : activeInput xi u ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) :
    deriv (allocationValue xi) =ᶠ[𝓝 u] fun w => tangentResidual (activeInput xi w) := by
  have hcont := (hasDerivAt_activeInput xi u hu).continuousAt
  have hynear : ∀ᶠ w in 𝓝 u, activeInput xi w∈Set.Ioo (24/25:ℝ) (9/5) :=
    hcont (Ioo_mem_nhds hy.1 hy.2)
  have hune : ∀ᶠ w in 𝓝 u, w≠0 := isOpen_ne.mem_nhds hu
  filter_upwards [hynear,hune] with w hw hwne
  exact (hasDerivAt_allocationValue xi w hwne hw).deriv

/-- Genuine second derivative of the continuous relaxation on the curved regime. -/
theorem hasDerivAt_deriv_allocationValue (xi u : ℝ) (hu : u ≠ 0)
    (hy : activeInput xi u ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) :
    HasDerivAt (deriv (allocationValue xi))
      (((2-activeInput xi u)*deriv (deriv literalH) (activeInput xi u))*((2-xi)/u^2)) u := by
  have h := (hasDerivAt_tangentResidual _ hy).comp u (hasDerivAt_activeInput xi u hu)
  exact h.congr_of_eventuallyEq (deriv_allocationValue_eventuallyEq xi u hu hy)

/-- Exact Appendix C contact curvature formula, with an actual second derivative. -/
theorem deriv2_allocationValue_theta (xi : ℝ) (hxi : xidagger < xi) (hxi2 : xi < 2) :
    deriv (deriv (allocationValue xi)) (theta xi)=
      (2-xidagger)^2/theta xi*deriv (deriv literalH) xidagger := by
  have ht := theta_mem xi hxi hxi2
  have hy : activeInput xi (theta xi)∈Set.Ioo (24/25:ℝ) (9/5) := by
    rw [activeInput_theta xi hxi2]
    exact ⟨by linarith [xidagger_bounds.1],xidagger_bounds.2⟩
  rw [(hasDerivAt_deriv_allocationValue xi (theta xi) (ne_of_gt ht.1) hy).deriv,
    activeInput_theta xi hxi2]
  dsimp [theta]
  field_simp [ne_of_gt contact_gap_pos,ne_of_gt (sub_pos.mpr hxi2)]

theorem deriv2_allocationValue_theta_neg (xi : ℝ) (hxi : xidagger < xi) (hxi2 : xi < 2) :
    deriv (deriv (allocationValue xi)) (theta xi)<0 := by
  rw [deriv2_allocationValue_theta xi hxi hxi2]
  exact mul_neg_of_pos_of_neg (div_pos (sq_pos_of_pos contact_gap_pos)
    (theta_mem xi hxi hxi2).1) deriv2_literalH_contact_neg

/-- Literal-H tangent residual is positive before and negative after the unique
contact, throughout the open curved branch. -/
theorem tangentResidual_pos (y : ℝ) (hy : y ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5))
    (hbefore : y < xidagger) : 0<tangentResidual y := by
  obtain ⟨v,hv,hCv⟩ := exists_interior_angle y hy
  have hvd : v<vdagger := by
    by_contra hn
    have h := C_strictMono.monotoneOn contact_angle_interior.1.le hv.1.le (le_of_not_gt hn)
    change xidagger≤C v at h
    linarith
  rw [←hCv,tangentResidual_capacity v hv]
  have h := J_strictAnti_curved hv contact_angle_interior hvd
  simpa only [J_vdagger] using h

theorem tangentResidual_neg (y : ℝ) (hy : y ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5))
    (hafter : xidagger < y) : tangentResidual y<0 := by
  obtain ⟨v,hv,hCv⟩ := exists_interior_angle y hy
  have hvd : vdagger<v := by
    by_contra hn
    have h := C_strictMono.monotoneOn hv.1.le contact_angle_interior.1.le (le_of_not_gt hn)
    change C v≤xidagger at h
    linarith
  rw [←hCv,tangentResidual_capacity v hv]
  have h := J_strictAnti_curved contact_angle_interior hv hvd
  simpa only [J_vdagger] using h

/-- Stationarity anywhere on the open curved regime singles out theta. -/
theorem stationary_unique (xi u : ℝ) (hu : u ≠ 0)
    (hy : activeInput xi u ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5))
    (hstationary : deriv (allocationValue xi) u = 0) : u=theta xi := by
  have hc : activeInput xi u=xidagger := by
    apply literalH_contact_unique _ hy
    rw [(hasDerivAt_allocationValue xi u hu hy).deriv] at hstationary
    dsimp [tangentResidual] at hstationary
    linarith
  dsimp [activeInput] at hc
  apply (eq_div_iff (ne_of_gt contact_gap_pos)).2
  field_simp [hu] at hc
  nlinarith


/-- The active input increases through the contact as the active fraction
increases through theta; all denominators and order guards are explicit. -/
theorem activeInput_lt_contact_iff (xi u : ℝ) (hu : 0 < u) :
    activeInput xi u<xidagger ↔ u<theta xi := by
  dsimp [activeInput,theta]
  constructor
  · intro h
    apply (lt_div_iff₀ contact_gap_pos).2
    have hh : 2-xidagger<(2-xi)/u := by linarith
    have hh' := (lt_div_iff₀ hu).1 hh
    nlinarith
  · intro h
    have hh := (lt_div_iff₀ contact_gap_pos).1 h
    have hh' : 2-xidagger<(2-xi)/u := (lt_div_iff₀ hu).2 (by nlinarith)
    linarith

theorem contact_lt_activeInput_iff (xi u : ℝ) (hu : 0 < u) :
    xidagger<activeInput xi u ↔ theta xi<u := by
  dsimp [activeInput,theta]
  constructor
  · intro h
    apply (div_lt_iff₀ contact_gap_pos).2
    have hh : (2-xi)/u<2-xidagger := by linarith
    have hh' := (div_lt_iff₀ hu).1 hh
    nlinarith
  · intro h
    have hh := (div_lt_iff₀ contact_gap_pos).1 h
    have hh' : (2-xi)/u<2-xidagger := (div_lt_iff₀ hu).2 (by nlinarith)
    linarith

/-- Exact derivative signs on either side of theta within the curved regime. -/
theorem deriv_allocationValue_pos_before (xi u : ℝ) (hu : 0 < u)
    (hy : activeInput xi u ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) (hbefore : u < theta xi) :
    0<deriv (allocationValue xi) u := by
  rw [(hasDerivAt_allocationValue xi u (ne_of_gt hu) hy).deriv]
  exact tangentResidual_pos _ hy ((activeInput_lt_contact_iff xi u hu).2 hbefore)

theorem deriv_allocationValue_neg_after (xi u : ℝ) (hu : 0 < u)
    (hy : activeInput xi u ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) (hafter : theta xi < u) :
    deriv (allocationValue xi) u<0 := by
  rw [(hasDerivAt_allocationValue xi u (ne_of_gt hu) hy).deriv]
  exact tangentResidual_neg _ hy ((contact_lt_activeInput_iff xi u hu).2 hafter)

/-- The accepted strict source tangent gap becomes a strict tangent gap of
literal H, throughout its complete open curved branch. -/
theorem literalH_strict_contact_tangent (y : ℝ)
    (hy : y ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) (hne : y ≠ xidagger) :
    literalH y<literalH xidagger+deriv literalH xidagger*(y-xidagger) := by
  obtain ⟨v,hv,hCv⟩ := exists_interior_angle y hy
  have hvne : v≠vdagger := by
    intro he
    apply hne
    rw [←hCv,he]
    rfl
  have hg := S_slope_strict_max vdagger v contact_angle_interior.1
    ⟨hv.1.le,hv.2.le⟩ hvne
  rw [S_eq_output_sub_capacity,S_eq_output_sub_capacity] at hg
  have hh : literalH (C v)=Y v := C149.QubitLatePhysical.H_at_capacity v hv.1 hv.2.le
  rw [←hCv,hh,literalH_at_contact,deriv_literalH_contact]
  change Y v<Y vdagger+C149.DRE46Scalar.slope vdagger*(C v-C vdagger)
  linarith

/-- The relaxed value at theta is the actual contact chord value. -/
theorem allocationValue_theta (xi : ℝ) (hxi2 : xi < 2) :
    allocationValue xi (theta xi)=(3/2:ℝ)-deriv literalH xidagger*(2-xi) := by
  rw [allocationValue,activeInput_theta xi hxi2]
  have hc := literalH_contact_tangent
  dsimp [theta]
  field_simp [ne_of_gt contact_gap_pos]
  nlinarith

/-- A strict maximum over the entire positive curved regime, without a global
concavity premise on H. This is the local rounding prerequisite, not yet an
adjacent-integer theorem across the other profile branches. -/
theorem allocationValue_strict_max_curved (xi u : ℝ) (hxi2 : xi < 2)
    (hu : 0 < u) (hy : activeInput xi u ∈ Set.Ioo (24 / 25 : ℝ) (9 / 5)) (hne : u ≠ theta xi) :
    allocationValue xi u<allocationValue xi (theta xi) := by
  have hyne : activeInput xi u≠xidagger := by
    intro he
    apply hne
    dsimp [activeInput] at he
    apply (eq_div_iff (ne_of_gt contact_gap_pos)).2
    field_simp [ne_of_gt hu] at he
    nlinarith
  have hg := literalH_strict_contact_tangent _ hy hyne
  have hgu := mul_lt_mul_of_pos_left hg hu
  have hyu : u*activeInput xi u=2*u-(2-xi) := by
    dsimp [activeInput]
    field_simp [ne_of_gt hu]
  rw [allocationValue_theta xi hxi2]
  dsimp [allocationValue]
  nlinarith [congrArg (fun z : ℝ => u*z) literalH_contact_tangent,
    congrArg (fun z : ℝ => deriv literalH xidagger*z) hyu]

/-- Strict local maximality in an actual open neighborhood of theta. -/
theorem allocationValue_strict_local_max (xi : ℝ) (hxi : xidagger < xi) (hxi2 : xi < 2) :
    ∀ᶠ u in 𝓝 (theta xi), u≠theta xi →
      allocationValue xi u<allocationValue xi (theta xi) := by
  have ht := theta_mem xi hxi hxi2
  have hpos : ∀ᶠ u in 𝓝 (theta xi), 0<u := Ioi_mem_nhds ht.1
  have hy : activeInput xi (theta xi)∈Set.Ioo (24/25:ℝ) (9/5) := by
    rw [activeInput_theta xi hxi2]
    exact ⟨by linarith [xidagger_bounds.1],xidagger_bounds.2⟩
  have hcont := (hasDerivAt_activeInput xi (theta xi) (ne_of_gt ht.1)).continuousAt
  have hcurved : ∀ᶠ u in 𝓝 (theta xi), activeInput xi u∈Set.Ioo (24/25:ℝ) (9/5) :=
    hcont (Ioo_mem_nhds hy.1 hy.2)
  filter_upwards [hpos,hcurved] with u hu huc hne
  exact allocationValue_strict_max_curved xi u hxi2 hu huc hne


end C149.QubitContinuousAllocationContact
