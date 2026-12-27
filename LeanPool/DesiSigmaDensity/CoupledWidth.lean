/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.DesiSigmaDensity.Evolution
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Tracking the moving width target

The width and density coordinates form an affine triangular update. Subtracting
the appropriate multiple of the density error gives a width coordinate with
a homogeneous recurrence. The error against the current target is the sum
of this adjusted width error and the remaining density term.
-/

namespace LeanPool

namespace DesiSigmaDensity

public section

/-- The lag of the width behind the target at the state's own density. -/
@[expose] def widthTrackingError (s : State) : Rat := s.width - targetWidth s.density

/-- The current-target error includes the change of target during the step. -/
theorem evolve_width_tracking_error (s : State) :
    widthTrackingError (evolve s) = (3 / 4) * widthTrackingError s +
      (widthCand * tangentRatio / 8) * (s.density - criticalDensity) := by
  unfold widthTrackingError
  rw [evolve_width, evolve_density, widthStep_eq, densityStep_eq]
  unfold targetWidth
  ring

/-- Exact error against the moving target after any number of coupled steps. -/
theorem iterState_width_tracking_error (s : State) (n : Nat) :
    widthTrackingError (iterState n s) =
      powRat (3 / 4) n *
        (widthTrackingError s - widthCand * tangentRatio * (s.density - criticalDensity)) +
      powRat (7 / 8) n * (widthCand * tangentRatio * (s.density - criticalDensity)) := by
  induction n with
  | zero =>
    rw [iterState_zero, powRat_zero, powRat_zero]
    ring
  | succ n ih =>
    rw [iterState_succ, evolve_width_tracking_error, ih,
      iterState_density_error, powRat_succ, powRat_succ]
    ring

/-- Starting at density zero, one can hit the new target from a different width
or cross it in one step. Both starting widths lie in the stated width box. -/
theorem moving_target_hit_and_cross :
    (∃ s : State, s.density = 0 ∧ InInterval 0 1 s.width ∧
      0 < widthTrackingError s ∧ widthTrackingError (evolve s) = 0) ∧
      (∃ s : State, s.density = 0 ∧ InInterval 0 1 s.width ∧
        0 < widthTrackingError s ∧ widthTrackingError (evolve s) < 0) := by
  constructor
  · refine ⟨⟨0, targetWidth 0 + 4 * (targetWidth (1 / 8) - targetWidth 0) / 3, 0⟩,
      rfl, ?_, ?_, ?_⟩
    all_goals
      norm_num [InInterval, widthTrackingError, targetWidth, widthCand, tangentRatio,
        evolve, densityStep, widthStep, criticalDensity, relaxDensity, relaxWidth]
  · refine ⟨⟨0, (targetWidth 0 + targetWidth (1 / 8)) / 2, 0⟩, rfl, ?_, ?_, ?_⟩
    all_goals
      norm_num [InInterval, widthTrackingError, targetWidth, widthCand, tangentRatio,
        evolve, densityStep, widthStep, criticalDensity, relaxDensity, relaxWidth]

end

end DesiSigmaDensity

end LeanPool
