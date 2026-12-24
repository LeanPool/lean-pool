/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.NativeBalance

/-! Action-level balance identities for the finite lattice state. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac

variable {Site : Type} [Fintype Site]
noncomputable section

/-! The locked v40.5 action pair and the exact centered-step Hamiltonian
increment.  The latter keeps the work residual separate from the full energy
increment; zero work residual alone is not exact discrete Hamiltonian
conservation for a nonlinear centered update. -/

/-- The normalized C19 kinetic energy minus the substrate potential at a field state. -/
def nativeLagrangian (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : ℝ :=
  normalizedSubstrateC19Lagrangian state velocity geometry

theorem nativeLagrangian_eq_action_lagrangian
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    nativeLagrangian state velocity geometry =
      substrateC19Lagrangian chi0 chiKineticNormalization
        state velocity geometry := by
  rfl

theorem native_action_pair
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    nativeLagrangian state velocity geometry =
        LeanDirac.kinetic chiKineticNormalization velocity -
          substrateC19Potential chi0 state geometry ∧
      nativeEnergy state velocity geometry =
        LeanDirac.kinetic chiKineticNormalization velocity +
          substrateC19Potential chi0 state geometry := by
  constructor <;> rfl

theorem centered_path_energy_increment
    (U : Coordinate Site → ℝ) (h : ℝ) (hh : h ≠ 0)
    (old now a : Coordinate Site) :
    pathEnergy U (centeredPosition h old now a)
        (centeredVelocity h now (centeredPosition h old now a)) -
      pathEnergy U now (centeredVelocity h old now) =
        centeredDefect U h old now a + h ^ 2 * normSq a := by
  rw [centeredVelocity_step h hh old now a]
  unfold pathEnergy centeredDefect potentialIncrement
  have hkin :
      kinetic (centeredVelocity h old now + h • a) -
          kinetic (centeredVelocity h old now) =
        h * dot (centeredVelocity h old now) a +
          h ^ 2 * normSq a / 2 := by
    exact kinetic_increment_eq_work h (centeredVelocity h old now) a
  calc
    kinetic (centeredVelocity h old now + h • a) +
          U (centeredPosition h old now a) -
          (kinetic (centeredVelocity h old now) + U now) =
        (kinetic (centeredVelocity h old now + h • a) -
          kinetic (centeredVelocity h old now)) +
          (U (centeredPosition h old now a) - U now) := by ring
    _ = (h * dot (centeredVelocity h old now) a +
          h ^ 2 * normSq a / 2) +
          (U (centeredPosition h old now a) - U now) := by rw [hkin]
    _ = U (centeredPosition h old now a) - U now +
          h * dot a (centeredVelocity h old now) -
          h ^ 2 * normSq a / 2 + h ^ 2 * normSq a := by
      rw [dot_comm]
      ring

theorem centered_path_energy_conserved_iff
    (U : Coordinate Site → ℝ) (h : ℝ) (hh : h ≠ 0)
    (old now a : Coordinate Site) :
    pathEnergy U (centeredPosition h old now a)
        (centeredVelocity h now (centeredPosition h old now a)) =
      pathEnergy U now (centeredVelocity h old now) ↔
    centeredDefect U h old now a = -h ^ 2 * normSq a := by
  have hinc := centered_path_energy_increment U h hh old now a
  constructor
  · intro hzero
    rw [hzero] at hinc
    linarith
  · intro hzero
    rw [hzero] at hinc
    linarith

end
end LeanNoether
