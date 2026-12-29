/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Two continuum inverse-distance radial modes -/

@[expose] public section

namespace Rydberg.Radial

open Set MeasureTheory
noncomputable section

/-- The reduced radial wave is r times the three-dimensional s-wave. -/
def mode (k b r : ℝ) : ℝ := (r + b * r ^ 2) * Real.exp (-k * r)

private def slope (k b r : ℝ) : ℝ :=
  (1 + 2 * b * r - k * (r + b * r ^ 2)) * Real.exp (-k * r)

private theorem mode_derivative (k b r : ℝ) :
    HasDerivAt (mode k b) (slope k b r) r := by
  have x := hasDerivAt_id r
  have e := (x.const_mul (-k)).exp
  convert (x.add ((x.pow 2).const_mul b)).mul e using 1
  · ext y
    rfl
  · norm_num [slope, Pi.add_apply, Pi.pow_apply]
    ring

private theorem mode_second (k b r : ℝ) :
    deriv (deriv (mode k b)) r =
    (2 * b - 2 * k * (1 + 2 * b * r) + k ^ 2 * (r + b * r ^ 2)) * Real.exp (-k * r) := by
  have h : deriv (mode k b) = slope k b := funext fun x => (mode_derivative k b x).deriv
  rw [h]
  have x := hasDerivAt_id r
  have e := (x.const_mul (-k)).exp
  have d := (((x.const_mul (2 * b)).const_add 1).sub
    ((x.add ((x.pow 2).const_mul b)).const_mul k)).mul e
  have eq : HasDerivAt (slope k b)
      ((2 * b - 2 * k * (1 + 2 * b * r) + k ^ 2 * (r + b * r ^ 2)) * Real.exp (-k * r)) r := by
    convert d using 1
    · ext y
      rfl
    · norm_num [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      ring
  exact eq.deriv

/-- One-dimensional reduced radial differential expression with inverse-distance attraction. -/
def radialHamiltonian (a g : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  -a * deriv (deriv u) r - g * (u r / r)

/-- Exponential decay and two independent polynomial coefficients determine
the allowed frequencies for the constant and linear radial factors. -/
theorem residual_coefficients (a g k b r : ℝ) (hr : 0 < r) :
    radialHamiltonian a g (mode k b) r - (-a * k ^ 2) * mode k b r =
      (2 * a * (k - b) - g + b * (4 * a * k - g) * r) * Real.exp (-k * r) := by
  rw [radialHamiltonian, mode_second, mode]
  field_simp [hr.ne']
  ring

theorem eigenmode_iff (a g k b : ℝ) :
    (∀ r > 0, radialHamiltonian a g (mode k b) r = (-a * k ^ 2) * mode k b r) ↔
      2 * a * (k - b) = g ∧ b * (4 * a * k - g) = 0 := by
  constructor
  · intro h
    have atRadius (r : ℝ) (hr : 0 < r) :
        2 * a * (k - b) - g + b * (4 * a * k - g) * r = 0 := by
      have e := residual_coefficients a g k b r hr
      rw [h r hr, sub_self] at e
      exact (mul_eq_zero.mp e.symm).resolve_right (Real.exp_ne_zero _)
    exact ⟨by linarith only [atRadius 1 (by norm_num), atRadius 2 (by norm_num)],
      by linarith only [atRadius 1 (by norm_num), atRadius 2 (by norm_num)]⟩
  · rintro ⟨h₀, h₁⟩ r hr
    apply sub_eq_zero.mp
    rw [residual_coefficients a g k b r hr, h₀, h₁]
    ring

private theorem power_decay (n : ℕ) (k : ℝ) (hk : 0 < k) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(2 * k) * r)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (n : ℝ)) (b := 2 * k)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) (by norm_num) (by positivity)
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using h

theorem mode_square_integrable (k b : ℝ) (hk : 0 < k) :
    IntegrableOn (fun r => (mode k b r) ^ 2) (Ioi 0) := by
  have h := (power_decay 2 k hk).add
    ((power_decay 3 k hk).const_mul (2 * b)) |>.add
    ((power_decay 4 k hk).const_mul (b ^ 2))
  convert h using 1
  funext r
  simp only [Pi.add_apply, mode, mul_pow]
  rw [sq (Real.exp _), ← Real.exp_add]
  rw [show -(2 * k) * r = -k * r + -k * r by ring]
  ring

/-- Positive decay rate, radial eigenmode equation, and square integrability of a trial. -/
def Admissible (a g k b : ℝ) : Prop :=
  0 < k ∧ (∀ r > 0, radialHamiltonian a g (mode k b) r = (-a * k ^ 2) * mode k b r) ∧
    IntegrableOn (fun r => (mode k b r) ^ 2) (Ioi 0)

/-- On one and the same attractive potential, the two radial coefficients
select two different negative energies. The second wave has one positive node. -/
theorem two_bound_reference_modes (a g : ℝ) (ha : 0 < a) (hg : 0 < g) :
    ∃ k₀ k₁ b, Admissible a g k₀ 0 ∧ Admissible a g k₁ b ∧
      k₁ < k₀ ∧ b < 0 ∧ mode k₁ b (-1 / b) = 0 ∧
      k₀ = 2 * k₁ := by
  let k₀ := g / (2 * a)
  let k₁ := g / (4 * a)
  have h₀ : 0 < k₀ := div_pos hg (by positivity)
  have h₁ : 0 < k₁ := div_pos hg (by positivity)
  have rel : k₀ = 2 * k₁ := by dsimp [k₀, k₁]; field_simp; norm_num
  refine ⟨k₀, k₁, -k₁, ⟨h₀, (eigenmode_iff ..).2 ?_, mode_square_integrable _ _ h₀⟩,
    ⟨h₁, (eigenmode_iff ..).2 ?_, mode_square_integrable _ _ h₁⟩,
    by linarith, by linarith, ?_, rel⟩
  · constructor
    · dsimp [k₀]; field_simp; ring
    · simp
  · have e : 4 * a * k₁ = g := by dsimp [k₁]; field_simp
    exact ⟨by linarith only [e], by rw [e, sub_self, mul_zero]⟩
  · unfold mode
    suffices -1 / -k₁ + -k₁ * (-1 / -k₁) ^ 2 = 0 by rw [this, zero_mul]
    field_simp
    ring

theorem reference_binding_ratio (a k₀ k₁ : ℝ) (ha : 0 < a) (h₁ : 0 < k₁) (h : k₀ = 2 * k₁) :
    (a * k₁ ^ 2) / (a * k₀ ^ 2) = 1 / 4 := by
  rw [h]
  field_simp
  ring

end
end Rydberg.Radial
