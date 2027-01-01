/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.CenteredDefect
public import LeanPool.GlobalPhaseNoether.BondCurrent

/-! Native field balance identities. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac

variable {Site : Type} [Fintype Site]
noncomputable section

/-! Adapters from the generic balance laws to the locked v40.5 native action. -/

/-- The normalized C19 Hamiltonian at the given field state and velocity. -/
def nativeEnergy (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : ℝ :=
  nativeHamiltonian state velocity geometry

theorem nativeEnergy_eq_action_hamiltonian
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    nativeEnergy state velocity geometry =
      substrateC19Hamiltonian chi0 chiKineticNormalization
        state velocity geometry := by
  rfl

theorem nativeEnergy_nonnegative
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    0 ≤ nativeEnergy state velocity geometry := by
  unfold nativeEnergy nativeHamiltonian
  exact substrate_c19_hamiltonian_nonnegative chi0 chiKineticNormalization
    state velocity geometry (by norm_num [chi0])
      (by rw [chi_kinetic_normalization_eq_one]; norm_num)

/-- The component indexed by zero of the native Ψ field at one site. -/
def nativePsiScalar (state : State Site) (site : Site) : ℂ :=
  state.psi site 0

/-- The velocity of the component indexed by zero of the native Ψ field at one site. -/
def nativePsiScalarVelocity (velocity : Velocity Site) (site : Site) : ℂ :=
  velocity.psiDot site 0

/-- The phase pairing of Ψ component zero with its velocity, summed over the sites. -/
def nativePsiPhaseCharge (state : State Site) (velocity : Velocity Site) : ℝ :=
  materialCharge (fun site => nativePsiScalar state site)
    (fun site => nativePsiScalarVelocity velocity site)

theorem nativePsiPhaseCharge_expanded
    (state : State Site) (velocity : Velocity Site) :
    nativePsiPhaseCharge state velocity =
      phasePair (fun site => state.psi site 0)
        (fun site => velocity.psiDot site 0) := by
  rfl

theorem nativePsiPhaseCharge_zero_of_real_data
    (state : State Site) (velocity : Velocity Site)
    (hstate : ∀ site, (state.psi site 0).im = 0)
    (hvelocity : ∀ site, (velocity.psiDot site 0).im = 0) :
    nativePsiPhaseCharge state velocity = 0 := by
  unfold nativePsiPhaseCharge materialCharge phasePair
  apply Finset.sum_eq_zero
  intro site hsite
  simp [nativePsiScalar, nativePsiScalarVelocity, hstate, hvelocity]

/-- The change in native energy between two states at fixed velocity and geometry. -/
def nativeEnergyIncrement (old now : State Site)
    (velocity : Velocity Site) (geometry : C19Lattice Site) : ℝ :=
  nativeEnergy now velocity geometry - nativeEnergy old velocity geometry

theorem nativeEnergyIncrement_zero_of_same_state
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    nativeEnergyIncrement state state velocity geometry = 0 := by
  unfold nativeEnergyIncrement
  ring

theorem v40_5_constants_in_scope :
    chi0 = 19 ∧ chiKineticNormalization = 1 ∧ kappa = 19 := by
  exact ⟨by norm_num [chi0], chi_kinetic_normalization_eq_one, kappa_eq_nineteen⟩

end
end LeanNoether
