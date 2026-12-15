/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralEarlyProfile
public import LeanPool.C149.C149GeneralQubitEarlySupport

/-!
Early-branch supporting-line bounds for the repeated-helper rate profile.
-/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

/-- Scalar supporting inequalities transfer to the literal repeated-helper
compact profile, retaining all comparison blocks and all spectral schedules. -/
theorem repeated_profile_le_of_scalar_support
    (N : ℕ) (hN : 0 < N) (hab : P.alpha < P.beta)
    (xi lam intercept : ℝ) (hxi : 0 ≤ xi) (hs : P.IsScalarSupport lam intercept) :
    C149.GeneralRateProfile.profile (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N P.p P.q)
      P.c P.alpha P.beta xi≤ intercept+lam*xi := by
  exact C149.GeneralEarlyProfile.repeated_profile_le_support N hN
    P.p P.q P.c P.alpha P.beta lam intercept xi P.hp P.hq P.hqp P.hpq P.hc P.hc1
    P.ha hab hs.1 hs.2.1 hxi hs.2.2.1 hs.2.2.2

/-- The initial, matched-rate, and constant-slope qubit branches are actual
upper bounds for every repeated helper. The scalar support is derived, rather
than taken as a physical pointwise assumption. -/
theorem repeated_profile_le_early_H
    (N : ℕ) (hN : 0 < N) (hab : P.alpha < P.beta)
    (xi : ℝ) (hxi : xi ∈ Set.Icc 0 (P.Cap P.zs)) :
    C149.GeneralRateProfile.profile (C149.TwoEigenvalueGeometricWrapper.repeatedHelper N P.p P.q)
      P.c P.alpha P.beta xi≤P.H xi := by
  obtain ⟨lam,intercept,hs,he⟩ := P.exists_early_support xi hxi
  have hh := P.repeated_profile_le_of_scalar_support N hN hab xi lam intercept hxi.1 hs
  rwa [he] at hh

end C149.GeneralQubitScalar.Params
