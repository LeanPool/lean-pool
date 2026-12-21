/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Winding.RealMeasuredTaylor
public import LeanPool.C179Clock.C179Winding.ActualExponentialODE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Guest Exp

Support for the physical clock synchronization theorem. -/

public section
noncomputable section
namespace C179Winding.GuestExp
open C179Winding.RealMeasuredTaylor C179Winding.ActualExponentialODE Filter Set
open scoped Topology

/-- The exponential of a function analytic at the chosen center. -/
@[expose] def eFun {c : ℝ} (b : analyticFuncs c) : analyticFuncs c :=
  ⟨fun t => Real.exp (b.val t),(show AnalyticAt ℝ b.val c from b.property).rexp'⟩

/-- The hyperbolic cosine of a function analytic at the chosen center. -/
@[expose] def coshFun {c : ℝ} (b : analyticFuncs c) : analyticFuncs c :=
  ⟨fun t => Real.cosh (b.val t),Real.analyticAt_cosh.comp b.property⟩

/-- The derivative of a function analytic at the chosen center. -/
@[expose] def df {c : ℝ} (b : analyticFuncs c) : analyticFuncs c :=
  ⟨deriv b.val,(show AnalyticAt ℝ b.val c from b.property).deriv⟩

theorem real_ODE_map {c : ℝ} (b : analyticFuncs c) :
    D (realComplexMap c b) = realComplexMap c (df b) := by
  ext n
  change (D (PowerSeries.map Complex.ofRealHom (realJet c b.val))).coeff n =
    (PowerSeries.map Complex.ofRealHom (realJet c (deriv b.val))).coeff n
  rw [coeff_D,PowerSeries.coeff_map,PowerSeries.coeff_map,coeff_realJet,coeff_realJet,
    iteratedDeriv_succ',Nat.factorial_succ]
  simp only [Complex.ofRealHom_eq_coe,Complex.ofReal_mul,Complex.ofReal_inv,Nat.cast_mul,
    Nat.cast_succ,Complex.ofReal_natCast,Complex.ofReal_add,Complex.ofReal_one]
  have h1 : (n:ℂ)+1≠0 := by exact_mod_cast n.succ_ne_zero
  field_simp [h1,Nat.factorial_ne_zero]

private theorem T_congr {c : ℝ} {b a : analyticFuncs c} (h : b.val =ᶠ[𝓝 c] a.val) :
    realComplexMap c b = realComplexMap c a := by
  change PowerSeries.map Complex.ofRealHom (realJet c b.val)=PowerSeries.map Complex.ofRealHom
    (realJet c a.val)
  congr 1
  ext n
  rw [coeff_realJet,coeff_realJet]
  exact congrArg ((n.factorial : ℝ)⁻¹ * ·) (h.iteratedDeriv_eq n)

private theorem T_constant {c : ℝ} (b : analyticFuncs c) :
    (realComplexMap c b).constantCoeff = (b.val c : ℂ) := by
  change (PowerSeries.map Complex.ofRealHom (realJet c b.val)).constantCoeff=_
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,realJet_zero_value]
  rfl

/-- The actual uncentered exponentials of real analytic guest lengths are
nonzero, satisfy the differential exponential law, and are quadratic over
their genuine hyperbolic cosines. No complex continuation of the guest path
or unverified formal exponential substitute appears as an assumption. -/
theorem true_guest_ode_and_quadratic {c : ℝ} (b : analyticFuncs c) :
    let T := realComplexMap c
    let E := T (eFun b)
    E≠0 ∧ D E=E*D (T b) ∧ E^2-2*T (coshFun b)*E+1=0 := by
  dsimp only
  constructor
  · intro hh
    have h := congrArg PowerSeries.constantCoeff hh
    rw [T_constant,PowerSeries.constantCoeff_zero] at h
    exact (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) h
  constructor
  · rw [real_ODE_map,real_ODE_map,←map_mul]
    apply T_congr
    filter_upwards [(show AnalyticAt ℝ b.val c from b.property).eventually_analyticAt] with t ht
    exact ht.differentiableAt.hasDerivAt.exp.deriv
  · have h : eFun b^2-2*coshFun b*eFun b+1=0 := by
      apply Subtype.ext
      funext t
      change Real.exp (b.val t)^2-2*Real.cosh (b.val t)*Real.exp (b.val t)+1=0
      rw [Real.cosh_eq,Real.exp_neg]
      field_simp [Real.exp_ne_zero]
      ring
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero] using
      congrArg (realComplexMap c) h
end C179Winding.GuestExp
