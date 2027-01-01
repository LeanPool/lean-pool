/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.AngleOrbit

/-! # Full V3.7 action along the two independent global angle orbits

The imported Noether action invariance is now specialized to the exact
trigonometric phase coordinates used by the native force-orbit proof. The
state, velocity and every bond remain arbitrary. Hence these are action
identities, not merely force identities on the occupied seed. -/

@[expose] public section
namespace C19Ward

open LeanDirac Complex
noncomputable section

variable {Site Edge : Type} [Fintype Site] [Fintype Edge]

/-- Rotate the full action state by separate matter and χ angles. -/
def angleState (t u : ℝ) (s : State Site) : State Site :=
  LeanNoether.phaseState (unitPhase t) (unitPhase u) s

/-- Rotate the corresponding velocity using the same phase pair. -/
def angleVelocity (t u : ℝ) (v : Velocity Site) : Velocity Site :=
  LeanNoether.phaseVelocity (unitPhase t) (unitPhase u) v

/-- The complete native V3.7 Lagrangian is constant on the two-angle orbit,
for every state, velocity and directed C19 bond configuration. -/
theorem action_angle_invariant (s : State Site) (v : Velocity Site)
    (bond : Edge → Bond Site) (t u : ℝ) :
    substrateLagrangian 19 1 (angleState t u s)
      (angleVelocity t u v) bond =
      substrateLagrangian 19 1 s v bond := by
  exact exact_action_two_phase_handoff 19 1
    (unitPhase t) (unitPhase u)
    (unitPhase_normSq t) (unitPhase_normSq u) s v bond

/-- The matter-angle action function is constant even after an arbitrary
fixed rotation of χ. -/
theorem action_matter_angle_constant (s : State Site)
    (v : Velocity Site) (bond : Edge → Bond Site) (u : ℝ) :
    (fun t : ℝ => substrateLagrangian 19 1
      (angleState t u s) (angleVelocity t u v) bond) =
    fun _ => substrateLagrangian 19 1 s v bond := by
  funext t
  exact action_angle_invariant s v bond t u

/-- The χ-angle action function is independently constant after any fixed
matter rotation. -/
theorem action_chi_angle_constant (s : State Site)
    (v : Velocity Site) (bond : Edge → Bond Site) (t : ℝ) :
    (fun u : ℝ => substrateLagrangian 19 1
      (angleState t u s) (angleVelocity t u v) bond) =
    fun _ => substrateLagrangian 19 1 s v bond := by
  funext u
  exact action_angle_invariant s v bond t u

/-- Both full-action directional Ward responses vanish at every pair of
angles, with no equilibrium assumption. -/
theorem action_two_angle_first_ward (s : State Site)
    (v : Velocity Site) (bond : Edge → Bond Site) (t₀ u₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ => substrateLagrangian 19 1
        (angleState t u₀ s) (angleVelocity t u₀ v) bond)
      0 t₀ ∧
    HasDerivAt
      (fun u : ℝ => substrateLagrangian 19 1
        (angleState t₀ u s) (angleVelocity t₀ u v) bond)
      0 u₀ := by
  constructor
  · rw [action_matter_angle_constant s v bond u₀]
    exact hasDerivAt_const t₀ (substrateLagrangian 19 1 s v bond)
  · rw [action_chi_angle_constant s v bond t₀]
    exact hasDerivAt_const u₀ (substrateLagrangian 19 1 s v bond)

/-- Any coupled angle path, including counter-rotation, remains on a
constant full-action orbit. A vanishing derivative here is an exact
symmetry consequence, not a small-angle approximation. -/
theorem action_coupled_angle_path_constant (s : State Site)
    (v : Velocity Site) (bond : Edge → Bond Site)
    (f h : ℝ → ℝ) :
    (fun x : ℝ => substrateLagrangian 19 1
      (angleState (f x) (h x) s)
      (angleVelocity (f x) (h x) v) bond) =
    fun _ => substrateLagrangian 19 1 s v bond := by
  funext x
  exact action_angle_invariant s v bond (f x) (h x)

/-- The full native action has zero response along any two-angle path at
any point of that path. -/
theorem action_coupled_angle_response_zero (s : State Site)
    (v : Velocity Site) (bond : Edge → Bond Site)
    (f h : ℝ → ℝ) (x₀ : ℝ) :
    HasDerivAt
      (fun x : ℝ => substrateLagrangian 19 1
        (angleState (f x) (h x) s)
        (angleVelocity (f x) (h x) v) bond)
      0 x₀ := by
  rw [action_coupled_angle_path_constant s v bond f h]
  exact hasDerivAt_const x₀ (substrateLagrangian 19 1 s v bond)

end
end C19Ward
