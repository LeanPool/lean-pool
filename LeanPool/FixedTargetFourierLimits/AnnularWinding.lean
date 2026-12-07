/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.AnnularPolynomialObstruction
public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! Annular Winding for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Set unitInterval
open scoped Topology LaurentPolynomial

namespace C153.AnnularWinding

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
open C153.AnnularLogLift C153.AnnularSpecialization
open C153.NormalizedCompactness C153.AnalyticComposition
open C153.AnnularPolynomialObstruction

/-- The logarithmic lift of a positively oriented circle traversal as `x` runs from zero to one.
-/
def circuit (x : ℝ) : ℂ := (x : ℂ) * period

theorem circuit_mem_strip {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : circuit x ∈ strip ρ := by
  simpa [circuit, strip, period, Complex.mul_re, Complex.mul_im] using
    And.intro (neg_neg_of_pos hρ) hρ

@[fun_prop] theorem continuous_circuit : Continuous circuit := by unfold circuit; fun_prop

theorem exp_period : Complex.exp period = 1 := by
  simpa using exp_add_int_period 0 (1 : ℤ)

/-- The phase loop of the actual target on one positively oriented unit circle.
Its codomain `Real.Angle` is Mathlib's `AddCircle (2π)`. -/
def targetLoop {ρ : ℝ} (hρ : 0 < ρ) (T : ℂ → ℂ)
    (hTc : ContinuousOn T (annulus ρ)) (hT0 : ∀ z ∈ annulus ρ, T z ≠ 0)
    (hT1 : T 1 = 1) : Path (0 : Real.Angle) 0 where
  toFun t := (Complex.arg (T (Complex.exp (circuit (t : ℝ)))) : Real.Angle)
  source' := by simp [circuit, hT1]
  target' := by simp [circuit, exp_period, hT1]
  continuous_toFun := by
    have htc : Continuous (fun t : I => T (Complex.exp (circuit (t : ℝ)))) :=
      hTc.comp_continuous (by fun_prop) (fun t => exp_mem_annulus (circuit_mem_strip hρ _))
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg_coe_angle
      (hT0 _ (exp_mem_annulus (circuit_mem_strip hρ (t : ℝ))))).comp
        (f := fun t : I => T (Complex.exp (circuit (t : ℝ)))) htc.continuousAt

/-- Topological winding of the phase loop of `T`, using Mathlib's fundamental
circle group isomorphism, not an assumed logarithm-translation predicate. -/
def winding {ρ : ℝ} (hρ : 0 < ρ) (T : ℂ → ℂ)
    (hTc : ContinuousOn T (annulus ρ)) (hT0 : ∀ z ∈ annulus ρ, T z ≠ 0)
    (hT1 : T 1 = 1) : ℤ :=
  AddCircle.windingNumber (.of (.mk (targetLoop hρ T hTc hT0 hT1)))

/-- The annular logarithm's integer deck increment is exactly the topological
winding number of the target's phase loop. -/
theorem winding_eq_deck_integer {ρ : ℝ} (hρ : 0 < ρ) (T : ℂ → ℂ)
    (hTc : ContinuousOn T (annulus ρ)) (hT0 : ∀ z ∈ annulus ρ, T z ≠ 0)
    (hT1 : T 1 = 1) (L : ℂ → ℂ) (hL : ContinuousOn L (strip ρ))
    (hL0 : L 0 = 0) (hLe : ∀ t ∈ strip ρ, Complex.exp (L t) = T (Complex.exp t))
    (w : ℤ) (hw : L period = w • period) : winding hρ T hTc hT0 hT1 = w := by
  let f : C(I, ℝ) := ⟨fun t => (L (circuit (t : ℝ))).im,
    Complex.continuous_im.comp
      (hL.comp_continuous (by fun_prop) (fun t => circuit_mem_strip hρ _))⟩
  have hf : ((↑) : ℝ → Real.Angle) ∘ f = targetLoop hρ T hTc hT0 hT1 := by
    funext t
    change ((L (circuit (t : ℝ))).im : Real.Angle) =
      (Complex.arg (T (Complex.exp (circuit (t : ℝ)))) : Real.Angle)
    rw [← hLe _ (circuit_mem_strip hρ _), Complex.arg_exp]
    exact (Real.Angle.coe_toIocMod _ _).symm
  have he := AddCircle.windingNumber_eq_div (targetLoop hρ T hTc hT0 hT1) f hf
  have hf0 : f 0 = 0 := by simp [f, circuit, hL0]
  have hf1 : f 1 = (w : ℝ) * (2 * Real.pi) := by
    change (L (circuit 1)).im = (w : ℝ) * (2 * Real.pi)
    have hc : circuit 1 = period := by simp [circuit]
    rw [hc, hw]
    simp [period, zsmul_eq_mul, Complex.mul_im, Complex.mul_re]
  rw [hf0, hf1, sub_zero, mul_div_cancel_right₀ _ (ne_of_gt Real.two_pi_pos)] at he
  change AddCircle.windingNumber (.of (.mk (targetLoop hρ T hTc hT0 hT1))) = w
  exact_mod_cast he

/-- The derived normalized analytic logarithm has endpoint increment prescribed
by the actual topological winding of `T`. -/
theorem exists_lift_with_winding {ρ : ℝ} (hρ : 0 < ρ)
    (T : ℂ → ℂ) (hT : AnalyticOnNhd ℂ T (annulus ρ))
    (hT0 : ∀ z ∈ annulus ρ, T z ≠ 0) (hT1 : T 1 = 1) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (strip ρ) ∧ L 0 = 0 ∧
      (∀ t ∈ strip ρ, Complex.exp (L t) = T (Complex.exp t)) ∧
      L period = winding hρ T hT.continuousOn hT0 hT1 • period := by
  obtain ⟨L, hL, hL0, hLe⟩ := exists_normalized_analytic_lift hρ T hT hT0 hT1
  obtain ⟨w, hdeck⟩ := exists_integer_deck_increment hρ T L hL.continuousOn hLe
  have hw : L period = w • period := by
    simpa [hL0] using hdeck 0 (zero_mem_strip hρ) 1
  have hww := winding_eq_deck_integer hρ T hT.continuousOn hT0 hT1 L hL.continuousOn hL0 hLe w hw
  exact ⟨L, hL, hL0, hLe, by simpa [hww] using hw⟩

/-- A nonzero finite Laurent polynomial cannot annihilate the local logarithm
of an arbitrary analytic zero-free annular target of nonzero topological winding.
All continuation, deck increments and translated roots are derived here. -/
theorem impossible_local_polynomial_of_nonzero_winding {q R : ℕ}
    (a : Coord q R → ℂ) (ha : polyOfCoords a ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (T : ℂ → ℂ)
    (hT : AnalyticOnNhd ℂ T (annulus ρ))
    (hT0 : ∀ z ∈ annulus ρ, T z ≠ 0) (hT1 : T 1 = 1)
    (hw : winding hρ T hT.continuousOn hT0 hT1 ≠ 0)
    (hlocal : (fun z => finiteEvalComplex a z (Complex.log (T z))) =ᶠ[𝓝 1] 0) : False := by
  obtain ⟨L, hL, hL0, hLe, hLw⟩ := exists_lift_with_winding hρ T hT hT0 hT1
  apply impossible_local_polynomial_of_nonzero_deck a ha hρ hL hL0 hLe _ hlocal
  rw [hLw]
  have hwc : (winding hρ T hT.continuousOn hT0 hT1 : ℂ) ≠ 0 := by exact_mod_cast hw
  simpa only [period, zsmul_eq_mul] using mul_ne_zero hwc Complex.two_pi_I_ne_zero

end C153.AnnularWinding
