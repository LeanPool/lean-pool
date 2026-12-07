/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.AnnularWinding

/-! Circle Winding for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Set unitInterval
open scoped Topology

namespace C153.CircleWinding
open C153.AnnularLogLift C153.AnnularWinding

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The standard positively oriented circle parametrization has unit norm. -/
theorem exp_circuit_norm (x : ℝ) : ‖Complex.exp (circuit x)‖ = 1 := by
  simp [Complex.norm_exp, circuit, period, Complex.mul_re, Complex.mul_im]

/-- The phase loop uses only the target's values and continuity on the unit
circle. It is independent of every analytic annulus and logarithmic lift. -/
def circleLoop (T : ℂ → ℂ) (hTc : ContinuousOn T {z : ℂ | ‖z‖ = 1})
    (hT0 : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0) (hT1 : T 1 = 1) :
    Path (0 : Real.Angle) 0 where
  toFun t := (Complex.arg (T (Complex.exp (circuit (t : ℝ)))) : Real.Angle)
  source' := by simp [circuit, hT1]
  target' := by simp [circuit, exp_period, hT1]
  continuous_toFun := by
    have htc : Continuous (fun t : I => T (Complex.exp (circuit (t : ℝ)))) :=
      hTc.comp_continuous (by fun_prop) (fun t => exp_circuit_norm _)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (Complex.continuousAt_arg_coe_angle (hT0 _ (exp_circuit_norm (t : ℝ)))).comp
      (f := fun t : I => T (Complex.exp (circuit (t : ℝ)))) htc.continuousAt

/-- The positivity witness for the period of the circle used in the winding number. -/
local instance positiveCirclePeriodFact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The winding number of the normalized target, defined using its phase along the unit circle.
-/
def circleWinding (T : ℂ → ℂ) (hTc : ContinuousOn T {z : ℂ | ‖z‖ = 1})
    (hT0 : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0) (hT1 : T 1 = 1) : ℤ :=
  letI := positiveCirclePeriodFact
  AddCircle.windingNumber (.of (.mk (circleLoop T hTc hT0 hT1)))

theorem circle_subset_annulus {ρ : ℝ} (hρ : 0 < ρ) :
    {z : ℂ | ‖z‖ = 1} ⊆ annulus ρ := by
  intro z hz
  change Real.exp (-ρ) < ‖z‖ ∧ ‖z‖ < Real.exp ρ
  rw [hz]
  simpa [annulus] using one_mem_annulus hρ

/-- The circle-only phase loop and any annular phase loop coincide pointwise. -/
theorem circleLoop_eq_annular_targetLoop (T : ℂ → ℂ)
    (hCc : ContinuousOn T {z : ℂ | ‖z‖ = 1})
    (hC0 : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0) (hT1 : T 1 = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hAc : ContinuousOn T (annulus ρ))
    (hA0 : ∀ z ∈ annulus ρ, T z ≠ 0) :
    circleLoop T hCc hC0 hT1 = targetLoop hρ T hAc hA0 hT1 := by
  ext t
  rfl

/-- The topological winding in the annular obstruction is exactly the winding
of the actual unit-circle target; no invariance premise is assumed. -/
theorem circleWinding_eq_annular_winding (T : ℂ → ℂ)
    (hCc : ContinuousOn T {z : ℂ | ‖z‖ = 1})
    (hC0 : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0) (hT1 : T 1 = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hAc : ContinuousOn T (annulus ρ))
    (hA0 : ∀ z ∈ annulus ρ, T z ≠ 0) :
    circleWinding T hCc hC0 hT1 = winding hρ T hAc hA0 hT1 := by
  unfold circleWinding winding
  rw [circleLoop_eq_annular_targetLoop T hCc hC0 hT1 hρ hAc hA0]

/-- Any two annuli that contain the circle give the same topological winding. -/
theorem annular_winding_radius_independent (T : ℂ → ℂ) (hT1 : T 1 = 1)
    {ρ ρ₂ : ℝ} (hρ : 0 < ρ) (hρ₂ : 0 < ρ₂)
    (hρc : ContinuousOn T (annulus ρ)) (hρ0 : ∀ z ∈ annulus ρ, T z ≠ 0)
    (hρ₂c : ContinuousOn T (annulus ρ₂)) (hρ₂0 : ∀ z ∈ annulus ρ₂, T z ≠ 0) :
    winding hρ T hρc hρ0 hT1 = winding hρ₂ T hρ₂c hρ₂0 hT1 := by
  have hc : ContinuousOn T {z : ℂ | ‖z‖ = 1} := hρc.mono (circle_subset_annulus hρ)
  have hz : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0 := fun z hz => hρ0 z (circle_subset_annulus hρ hz)
  exact (circleWinding_eq_annular_winding T hc hz hT1 hρ hρc hρ0).symm.trans
    (circleWinding_eq_annular_winding T hc hz hT1 hρ₂ hρ₂c hρ₂0)

end C153.CircleWinding
