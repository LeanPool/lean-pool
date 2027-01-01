/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.Variational

/-! Continuous-time energy identities for the finite action. -/

@[expose] public section

namespace LeanNoether

open BigOperators
noncomputable section

variable {I : Type}

/-! ### Continuous-time energy gate

The v40.5 action gives an exact continuous-time power identity when the
potential directional derivative is paired with the Euler--Lagrange force.
This file formalizes that identity and the ordinary calculus step from zero
energy derivative to a constant energy.  It does not apply the conclusion to
the centered Verlet update, whose discrete energy defect is already recorded
in `CenteredDefect`. -/

/-- The sum of the kinetic power `dot v a` and the supplied potential energy rate. -/
def continuousPowerResidual [Fintype I]
    (v a : Coordinate I) (potentialRate : ℝ) : ℝ :=
  dot v a + potentialRate

theorem continuousPowerResidual_zero_of_euler_lagrange [Fintype I]
    (v a : Coordinate I) (potentialRate : ℝ)
    (heuler : potentialRate = -dot a v) :
    continuousPowerResidual v a potentialRate = 0 := by
  unfold continuousPowerResidual
  rw [heuler, dot_comm]
  ring

theorem continuous_energy_constant_of_zero_derivative
    (energy : ℝ → ℝ) (henergy : Differentiable ℝ energy)
    (hderiv : ∀ t, deriv energy t = 0) (t : ℝ) :
    energy t = energy 0 := by
  exact is_const_of_deriv_eq_zero henergy hderiv t 0

theorem continuous_energy_two_time_equal
    (energy : ℝ → ℝ) (henergy : Differentiable ℝ energy)
    (hderiv : ∀ t, deriv energy t = 0) (s t : ℝ) :
    energy t = energy s := by
  exact is_const_of_deriv_eq_zero henergy hderiv t s

end
end LeanNoether
