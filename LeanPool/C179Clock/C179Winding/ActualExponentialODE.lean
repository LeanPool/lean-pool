/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.ScalarTaylorGerm
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! # Actual Exponential ODE

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.ActualExponentialODE
open C179Winding.ScalarTaylorGerm Set Filter
open scoped Topology

/-- This is exactly the one-variable stock derivation: the body of
`PowerSeries.derivative` in Mathlib is `MvPowerSeries.pderiv ()`. No new
formal operation or assumption is introduced by using its smaller public owner. -/
abbrev D : Derivation ℂ (PowerSeries ℂ) (PowerSeries ℂ) :=
  MvPowerSeries.pderiv ()

theorem coeff_D (F : PowerSeries ℂ) (n : ℕ) : (D F).coeff n = F.coeff (n+1)*(n+1) := by
  simp [PowerSeries.coeff,D,MvPowerSeries.coeff_pderiv]

theorem D_jet (c : ℂ) (f : ℂ → ℂ) : D (jet c f) = jet c (deriv f) := by
  ext n
  rw [coeff_D,coeff_jet,coeff_jet,iteratedDeriv_succ',Nat.factorial_succ]
  push_cast
  have h1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp [h1,Nat.factorial_ne_zero]

theorem jet_congr {c : ℂ} {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 c] g) : jet c f = jet c g := by
  ext n
  rw [coeff_jet,coeff_jet]
  exact congrArg ((n.factorial : ℂ)⁻¹ * ·) (h.iteratedDeriv_eq n)

/-- Actual uncentered scalar germs and their exponential satisfy the native
formal ODE. The exponential is nonzero by its genuine constant coefficient. -/
theorem exp_jet_ode {c : ℂ} {f : ℂ → ℂ} (h : AnalyticAt ℂ f c) :
    let W := jet c (fun z => Complex.exp (f z))
    W≠0 ∧ D W = W * D (jet c f) := by
  dsimp only
  constructor
  · intro hz
    have hh:=congrArg PowerSeries.constantCoeff hz
    rw [jet_zero_value,PowerSeries.constantCoeff_zero] at hh
    exact Complex.exp_ne_zero _ hh
  · rw [D_jet,D_jet,← jet_mul h.cexp' h.deriv]
    apply jet_congr
    filter_upwards [h.eventually_analyticAt] with z hz
    exact hz.differentiableAt.hasDerivAt.cexp.deriv
end C179Winding.ActualExponentialODE
