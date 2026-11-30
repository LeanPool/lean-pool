/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralEarlyUpper
public import LeanPool.C149.C149GeneralQubitLateScalarLine

/-!
Early repeated-helper profile bounds up to contact and through the anchor.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

/-- The necessary early repeated-helper upper bound: every actual compatible
matrix tuple is below the printed qubit curve before its unique contact.
The proof uses one actual pointwise packet at each threshold and explicit
scalar supporting-line witnesses, retaining arbitrary complex matrices. -/
theorem repeated_profile_le_H_before_contact
    (N : ℕ) (hN : 0 < N) (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (xi : ℝ) (hxi : 0 ≤ xi) (hcontact : xi < P.contactInput hqp hc hab) :
    C149.GeneralRateProfile.profile (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N P.p P.q)
      P.c P.alpha P.beta xi ≤ P.H xi := by
  obtain ⟨lam,intercept,hs,he⟩ := P.exists_support_before_contact hqp hc hab xi hxi hcontact
  have hh := P.repeated_profile_le_of_scalar_support N hN hab xi lam intercept hxi hs
  rwa [he] at hh

/-- Printed anchor specialization used by the all-input allocation theorem.
No physical upper-bound or completion-monotonicity premise is assumed. -/
theorem repeated_profile_le_H_through_anchor
    (N : ℕ) (hN : 0 < N) (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (ya : ℝ) (hya : ya < P.contactInput hqp hc hab)
    (xi : ℝ) (hxi : xi ∈ Set.Icc 0 ya) :
    C149.GeneralRateProfile.profile (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N P.p P.q)
      P.c P.alpha P.beta xi ≤ P.H xi :=
  P.repeated_profile_le_H_before_contact N hN hqp hc hab xi hxi.1 (hxi.2.trans_lt hya)

end C149.GeneralQubitScalar.Params
