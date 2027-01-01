/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.OccupiedTorus

/-! # Additive angle coordinates for the exact two-phase Ward orbit

The trigonometric phase parameters compose as rotations on the two native
fields. The occupied orbit can be followed by finite angles rather than
only by the infinitesimal generators in the original Ward certificate. -/

@[expose] public section
namespace C19Ward

open LeanDirac C19Core.CoarseGraining Complex
noncomputable section

variable {Site : Type}

/-- The native complex phase has the ordinary additive angle composition. -/
theorem unit_phase_add (t u : ℝ) :
    unitPhase (t+u) = unitPhase t * unitPhase u := by
  apply Complex.ext
  · simp [unitPhase, Complex.mul_re, Real.cos_add]
  · simp [unitPhase, Complex.mul_im, Real.sin_add]
    ring

/-- Negating an angle gives the conjugate unit phase. -/
theorem unit_phase_neg (t : ℝ) :
    unitPhase (-t) = star (unitPhase t) := by
  apply Complex.ext <;> simp [unitPhase, Real.cos_neg, Real.sin_neg]

/-- The two independent angle coordinates add componentwise on every
native matter–χ state. -/
theorem two_phase_angle_add (t₁ u₁ t₂ u₂ : ℝ) (p : SiteVector) :
    twoPhaseRotate (unitPhase (t₁+t₂)) (unitPhase (u₁+u₂)) p =
      twoPhaseRotate (unitPhase t₁) (unitPhase u₁)
        (twoPhaseRotate (unitPhase t₂) (unitPhase u₂) p) := by
  rw [unit_phase_add, unit_phase_add]
  exact (two_phase_compose (unitPhase t₁) (unitPhase u₁)
    (unitPhase t₂) (unitPhase u₂) p).symm

/-- A pair of opposite angle shifts cancels exactly, even away from the
occupied seed. -/
theorem two_phase_angle_cancel (t u : ℝ) (p : SiteVector) :
    twoPhaseRotate (unitPhase (-t)) (unitPhase (-u))
      (twoPhaseRotate (unitPhase t) (unitPhase u) p) = p := by
  rw [unit_phase_neg, unit_phase_neg]
  exact two_phase_inverse (unitPhase t) (unitPhase u)
    (unitPhase_normSq t) (unitPhase_normSq u) p

/-- The additive angle law also holds for a spatially varying native layer,
with one global parameter pair shared by all sites. -/
theorem two_phase_layer_angle_add (t₁ u₁ t₂ u₂ : ℝ)
    (q : VectorLayer Site) :
    twoPhaseRotate (unitPhase (t₁+t₂)) (unitPhase (u₁+u₂)) ∘ q =
      twoPhaseRotate (unitPhase t₁) (unitPhase u₁) ∘
        (twoPhaseRotate (unitPhase t₂) (unitPhase u₂) ∘ q) := by
  funext i
  exact two_phase_angle_add t₁ u₁ t₂ u₂ (q i)

/-- Every finite angle pair in the occupied orbit remains on the same exact
rotating-frame equilibrium, with the V3.7 action-derived rate. -/
theorem occupied_angle_orbit_equilibrium (g : C19Lattice Site)
    (t u : ℝ) :
    MatterRelativeEquilibrium g
      (-(C19Jeans.restRate C19Bogoliubov.seed))
      (twoPhaseRotate (unitPhase t) (unitPhase u) ∘ occupiedSeed) := by
  exact relative_equilibrium_two_unit_phases g _ _
    (occupied_seed_relative_equilibrium g) t u

/-- Opposite shifts restore the literal occupied state at each site; the
zero-force response is attached to this reversible finite orbit. -/
theorem occupied_angle_orbit_reversible (i : Site) (t u : ℝ) :
    twoPhaseRotate (unitPhase (-t)) (unitPhase (-u))
      (twoPhaseRotate (unitPhase t) (unitPhase u) (occupiedSeed i)) =
      occupiedSeed i :=
  two_phase_angle_cancel t u (occupiedSeed i)

end
end C19Ward
