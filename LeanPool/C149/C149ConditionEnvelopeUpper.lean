/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralEarlyProfile
public import LeanPool.C149.C149GeneralQubitEnvelopeSelectedDual

/-! Arbitrary finite helper transfer of the actual scalar envelope. The helper
is neither a qubit nor a prescribed repeated spectrum. Only the ambient
condition interval, Hermiticity and trace normalization enter the transfer. -/

@[expose] public section


noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)
variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Every actual scalar support controls every compatible schedule and
comparison block of any finite helper with the stated spectral interval. -/
theorem profile_le_of_order_scalar_support
    (tau : Matrix H H ℂ) (hTau : tau.IsHermitian) (hNorm : trace tau = 1)
    (scale : ℝ) (hscale : 0 < scale)
    (hlo : (P.q * scale) • (1 : Matrix H H ℂ) ≤ tau)
    (hhi : tau ≤ (P.p * scale) • (1 : Matrix H H ℂ))
    (hab : P.alpha < P.beta)
    (xi lam intercept : ℝ) (hxi : 0 ≤ xi) (hs : P.IsScalarSupport lam intercept) :
    C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi≤ intercept+lam*xi := by
  exact C149.GeneralEarlyProfile.profile_le_support tau P.p P.q scale P.c
    P.alpha P.beta lam intercept xi hTau
    (by simp [C003B.BlockGap.rTr,hNorm]) P.hp P.hq hscale P.hpq hlo hhi
    P.hc P.hc1 P.ha hab hs.1 hs.2.1 hxi hs.2.2.1 hs.2.2.2

/-- Source all-rank envelope upper bound under transparent order bounds.
The support at xi is proved by the actual piecewise scalar envelope. -/
theorem profile_le_envelope_of_order
    (hqp : P.q < P.p) (hc : 0 < P.c) (hab : P.alpha < P.beta)
    (tau : Matrix H H ℂ) (hTau : tau.IsHermitian) (hNorm : trace tau = 1)
    (scale : ℝ) (hscale : 0 < scale)
    (hlo : (P.q * scale) • (1 : Matrix H H ℂ) ≤ tau)
    (hhi : tau ≤ (P.p * scale) • (1 : Matrix H H ℂ))
    (xi : ℝ) (hxi : 0 ≤ xi) :
    C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi≤P.envelope hqp hc hab xi := by
  obtain ⟨lam,intercept,hs,he⟩ := P.exists_envelope_support hqp hc hab xi hxi
  have hh := P.profile_le_of_order_scalar_support tau hTau hNorm scale hscale
    hlo hhi hab xi lam intercept hxi hs
  rwa [he] at hh

/-- The manuscript's full all-lambda supporting inequality, including the
clipped regime lambda >= a, for every such finite helper. -/
theorem profile_le_Phi_of_order
    (tau : Matrix H H ℂ) (hTau : tau.IsHermitian) (hNorm : trace tau = 1)
    (scale : ℝ) (hscale : 0 < scale)
    (hlo : (P.q * scale) • (1 : Matrix H H ℂ) ≤ tau)
    (hhi : tau ≤ (P.p * scale) • (1 : Matrix H H ℂ))
    (hab : P.alpha < P.beta) (xi lam : ℝ) (hxi : 0 ≤ xi) (hlam : 0 ≤ lam) :
    C149.GeneralRateProfile.profile tau P.c P.alpha P.beta xi≤P.Phi lam+lam*xi :=
  P.profile_le_of_order_scalar_support tau hTau hNorm scale hscale hlo hhi
    hab xi lam (P.Phi lam) hxi (P.scalarSupport_Phi lam hlam)

end C149.GeneralQubitScalar.Params
