/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanGravityDerivation Newton shell extension. -/
module

public import LeanPool.C19FieldSectors.NewtonShell.Error
public import LeanPool.C19FieldSectors.NewtonShell.Theorem

/-! # Uniform shell bounds and the radial field -/

@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell

noncomputable section

open Filter Topology Set MeasureTheory
open scoped Stage2
open Stage1Native.SharedAction V37WeakSourceBalance

/-- Conventional potential sign, opposite to the positive slow-clock dent. -/
def radialPotential (R r : ℝ) : ℝ := -clockCoefficient shellMass / max r R

theorem radial_potential_derivative_inside {R r : ℝ} (hr : r < R) :
    HasDerivAt (radialPotential R) 0 r := by
  apply (hasDerivAt_const r (-clockCoefficient shellMass / R)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hr] with s hs
  simp [radialPotential, max_eq_right hs.le]

theorem radial_potential_derivative_outside {R r : ℝ} (hR : 0 < R) (hr : R < r) :
    HasDerivAt (radialPotential R) (clockCoefficient shellMass / r ^ 2) r := by
  have hd : HasDerivAt (fun s : ℝ => -clockCoefficient shellMass * s⁻¹)
      (clockCoefficient shellMass / r ^ 2) r := by
    convert (hasDerivAt_inv (hR.trans hr).ne').const_mul (-clockCoefficient shellMass) using 1
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with s hs
  simp [radialPotential, max_eq_left hs.le, div_eq_mul_inv]

/-- The conventional radial field vanishes in the cavity and obeys inverse
square in the exterior. Here field means the negative derivative of the
limiting potential, prior to a separate dynamical probe model. -/
theorem radial_field {R : ℝ} (hR : 0 < R) :
    (∀ r < R, -deriv (radialPotential R) r = 0) ∧
    (∀ r > R, -deriv (radialPotential R) r = -clockCoefficient shellMass / r ^ 2) := by
  constructor
  · intro r hr
    rw [(radial_potential_derivative_inside hr).deriv, neg_zero]
  · intro r hr
    rw [(radial_potential_derivative_outside hR hr).deriv, neg_div]

private theorem gap_of_shell {R δ : ℝ} (hR : 0 ≤ R) (y : PhysicalSpace)
    (hy : δ ≤ |‖y‖ - R|) (x : UnitSphere) : δ ≤ ‖y - shellPosition R x‖ := by
  apply hy.trans
  have h := abs_norm_sub_norm_le y (shellPosition R x)
  rwa [shellPosition_norm hR x] at h

private theorem clock_integral_eq_coefficient (R : ℝ) (y : PhysicalSpace) :
    (∫ x, greenConstant / ‖y - shellPosition R x‖ / χref ∂surface) =
     clockCoefficient (12 * D / χref) * (∫ x, shellKernel R y x ∂surface) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold greenConstant clockCoefficient shellKernel
  have hD := background_interior.2.1
  field_simp [hD.ne']

/-- A single spacing threshold controls every detector in the entire region
separated by δ from the sphere, at every fixed or varying readout epoch. -/
theorem uniform_shell_clock {R δ ε : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a → a < A → ∀ t (y : PhysicalSpace),
      δ ≤ |‖y‖ - R| →
      |cellDent (shellProfile R a) a t (cellOf a y) -
        clockCoefficient shellMass / max ‖y‖ R| ≤ ε * surface.real univ := by
  obtain ⟨A, hA, h⟩ := uniform_clock_integral surface (shellPosition R)
    (shellPosition_measurable R) R (fun x => (shellPosition_norm hR.le x).le) hδ hε
  refine ⟨A, hA, fun a ha haA t y hy => ?_⟩
  have hne : ‖y‖ ≠ R := by
    intro eq
    rw [eq, sub_self, abs_zero] at hy
    exact hδ.not_ge hy
  have bound := h a ha haA t y (gap_of_shell hR.le y hy)
  rw [clock_integral_eq_coefficient, shell_integral hR y hne] at bound
  have eq : clockCoefficient (12 * D / χref) * (surface.real univ / max ‖y‖ R) =
      clockCoefficient shellMass / max ‖y‖ R := by
    unfold shellMass measuredMass clockCoefficient
    ring
  rw [eq] at bound
  exact bound

/-- Any pair of detectors with a common fixed margin to the interior wall
admits one uniform threshold for their differential clock reading. -/
theorem uniform_cavity_pairs {R δ ε : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a → a < A → ∀ t (x y : PhysicalSpace),
      ‖x‖ ≤ R - δ → ‖y‖ ≤ R - δ →
      |cellDent (shellProfile R a) a t (cellOf a x) -
        cellDent (shellProfile R a) a t (cellOf a y)| ≤ 2 * ε * surface.real univ := by
  obtain ⟨A, hA, h⟩ := uniform_shell_clock hR hδ hε
  refine ⟨A, hA, fun a ha haA t x y hx hy => ?_⟩
  have hx' : ‖x‖ ≤ R := by linarith
  have hy' : ‖y‖ ≤ R := by linarith
  have xgap : δ ≤ |‖x‖ - R| := by rw [abs_of_nonpos (sub_nonpos.mpr hx')]; linarith
  have ygap : δ ≤ |‖y‖ - R| := by rw [abs_of_nonpos (sub_nonpos.mpr hy')]; linarith
  have xb := h a ha haA t x xgap
  have yb := h a ha haA t y ygap
  rw [max_eq_right hx'] at xb
  rw [max_eq_right hy', abs_sub_comm] at yb
  exact (abs_sub_le _ (clockCoefficient shellMass / R) _).trans (by linarith)

end

end LeanEinstein.Stage2.NewtonShell
