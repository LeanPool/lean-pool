/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Core.ExteriorArea
public import LeanPool.C19Core.C19Geometry
public import LeanPool.C19Core.BackgroundContract

/-!
# Substrate action

This module states the action before importing any Dirac, Clifford, or spinor
completion theorem. It preserves the two-field ontology, equal-grade kinetic
metric, and directed C19 wedge-area energy. It uses the sixth-power radial
well and the directed C19 chi spring.  This is an extension of the retained
quartic reference action in `NativeAction`, not a globally identical rewrite;
their exact agreement is separately proved only on the selected transverse
family.
-/

@[expose] public section


namespace LeanDirac

variable {Site : Type} {Edge : Type*}

noncomputable section
open BigOperators

/-- Sixth-power radial well of the current substrate action. -/
def substrateRadialWell (chi0Value rhoChi : Real) : Real :=
  (rhoChi - chi0Value ^ 2) ^ 6 / (4 * chi0Value ^ 8)

/--
On-site substrate potential combining the sixth-power chi radial well and local
psi-chi density terms.
-/
def substrateSitePotential (chi0Value : Real) (state : State Site)
    (site : Site) : Real :=
  let rhoPsi := density (state.psi site)
  let rhoChi := density (state.chi site)
  substrateRadialWell chi0Value rhoChi +
    rhoChi * rhoPsi / 2 + rhoPsi ^ 2 / 4

/-- Weighted nearest-bond spring energy for differences of the chi field. -/
def substrateChiSpringBond (state : State Site) (edge : Bond Site) : Real :=
  edge.weight / 2 * density
    (difference (state.chi edge.source) (state.chi edge.target))

/-- Total substrate potential: on-site energy, directed wedge-area energy, and chi spring energy. -/
def substratePotential [Fintype Site] [Fintype Edge]
    (chi0Value : Real) (state : State Site) (bond : Edge -> Bond Site) : Real :=
  (Finset.univ.sum fun site => substrateSitePotential chi0Value state site) +
    (Finset.univ.sum fun edge =>
      exteriorAreaBond chi0Value state (bond edge)) +
    Finset.univ.sum fun edge => substrateChiSpringBond state (bond edge)

/--
Substrate Lagrangian given by the weighted kinetic energy minus the complete
substrate potential.
-/
def substrateLagrangian [Fintype Site] [Fintype Edge]
    (chi0Value B : Real) (state : State Site) (velocity : Velocity Site)
    (bond : Edge -> Bond Site) : Real :=
  kinetic B velocity - substratePotential chi0Value state bond

/--
Substrate Hamiltonian given by the weighted kinetic energy plus the complete
substrate potential.
-/
def substrateHamiltonian [Fintype Site] [Fintype Edge]
    (chi0Value B : Real) (state : State Site) (velocity : Velocity Site)
    (bond : Edge -> Bond Site) : Real :=
  kinetic B velocity + substratePotential chi0Value state bond

/-- Complete substrate potential specialized to the directed C19 bond geometry. -/
def substrateC19Potential [Fintype Site]
    (chi0Value : Real) (state : State Site)
    (geometry : C19Lattice Site) : Real :=
  substratePotential (Edge := C19Edge Site) chi0Value state (c19Bond geometry)

/-- Complete substrate Lagrangian specialized to the directed C19 bond geometry. -/
def substrateC19Lagrangian [Fintype Site]
    (chi0Value B : Real) (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : Real :=
  substrateLagrangian (Edge := C19Edge Site)
    chi0Value B state velocity (c19Bond geometry)

/-- Complete substrate Hamiltonian specialized to the directed C19 bond geometry. -/
def substrateC19Hamiltonian [Fintype Site]
    (chi0Value B : Real) (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : Real :=
  substrateHamiltonian (Edge := C19Edge Site)
    chi0Value B state velocity (c19Bond geometry)

/-- C19 substrate Lagrangian specialized to chi0 = 19 and the derived equal-grade kinetic weight. -/
def normalizedSubstrateC19Lagrangian [Fintype Site]
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : Real :=
  substrateC19Lagrangian chi0 chiKineticNormalization state velocity geometry

/--
C19 substrate Hamiltonian specialized to chi0 = 19 and the derived equal-grade
kinetic weight.
-/
def normalizedSubstrateC19Hamiltonian [Fintype Site]
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : Real :=
  substrateC19Hamiltonian chi0 chiKineticNormalization state velocity geometry

theorem normalized_substrate_action_uses_equal_grade_kinetic_weight
    [Fintype Site] (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    normalizedSubstrateC19Lagrangian state velocity geometry =
      substrateC19Lagrangian chi0 1 state velocity geometry := by
  simp [normalizedSubstrateC19Lagrangian, chi_kinetic_normalization_eq_one]

theorem normalized_substrate_hamiltonian_uses_equal_grade_kinetic_weight
    [Fintype Site] (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    normalizedSubstrateC19Hamiltonian state velocity geometry =
      substrateC19Hamiltonian chi0 1 state velocity geometry := by
  simp [normalizedSubstrateC19Hamiltonian, chi_kinetic_normalization_eq_one]

theorem substrate_radial_well_nonnegative
    (chi0Value rhoChi : Real) (hchi : 0 < chi0Value) :
    0 <= substrateRadialWell chi0Value rhoChi := by
  unfold substrateRadialWell
  positivity

theorem substrate_site_potential_nonnegative
    (chi0Value : Real) (state : State Site) (site : Site)
    (hchi : 0 < chi0Value) :
    0 <= substrateSitePotential chi0Value state site := by
  unfold substrateSitePotential
  dsimp
  have hp := density_nonnegative (state.psi site)
  have hx := density_nonnegative (state.chi site)
  have hr := substrate_radial_well_nonnegative chi0Value
    (density (state.chi site)) hchi
  positivity

theorem substrate_chi_spring_bond_nonnegative
    (state : State Site) (edge : Bond Site)
    (hweight : 0 <= edge.weight) :
    0 <= substrateChiSpringBond state edge := by
  unfold substrateChiSpringBond
  exact mul_nonneg (div_nonneg hweight (by norm_num))
    (density_nonnegative _)

theorem substrate_potential_nonnegative [Fintype Site] [Fintype Edge]
    (chi0Value : Real) (state : State Site) (bond : Edge -> Bond Site)
    (hchi : 0 < chi0Value) (hweight : forall edge, 0 <= (bond edge).weight) :
    0 <= substratePotential chi0Value state bond := by
  unfold substratePotential
  apply add_nonneg
  · apply add_nonneg
    · exact Finset.sum_nonneg (fun site _ =>
        substrate_site_potential_nonnegative chi0Value state site hchi)
    · exact Finset.sum_nonneg (fun edge _ =>
        exterior_area_bond_nonnegative chi0Value state (bond edge)
          hchi (hweight edge))
  · exact Finset.sum_nonneg (fun edge _ =>
      substrate_chi_spring_bond_nonnegative state (bond edge) (hweight edge))

theorem substrate_c19_hamiltonian_nonnegative [Fintype Site]
    (chi0Value B : Real) (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) (hchi : 0 < chi0Value) (hB : 0 <= B) :
    0 <= substrateC19Hamiltonian chi0Value B state velocity geometry := by
  unfold substrateC19Hamiltonian substrateHamiltonian
  exact add_nonneg (kinetic_nonnegative B velocity hB)
    (substrate_potential_nonnegative chi0Value state (c19Bond geometry) hchi
      (fun edge => le_of_lt (c19_bond_weight_positive geometry edge)))

/-- Certificate for the normalized substrate constants, action, and nonnegative Hamiltonian. -/
structure SubstrateActionCertificate (Site : Type) : Prop where
  chi0Value : chi0 = 19
  kappaValue : kappa = 19
  kineticWeight : chiKineticNormalization = 1
  actionValue : forall [Fintype Site] (state : State Site)
    (velocity : Velocity Site) (geometry : C19Lattice Site),
    normalizedSubstrateC19Lagrangian state velocity geometry =
      substrateC19Lagrangian 19 1 state velocity geometry
  nonnegativeHamiltonian : forall [Fintype Site]
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site),
    0 <= normalizedSubstrateC19Hamiltonian state velocity geometry

theorem substrate_action : SubstrateActionCertificate Site where
  chi0Value := by norm_num [chi0]
  kappaValue := kappa_eq_nineteen
  kineticWeight := chi_kinetic_normalization_eq_one
  actionValue := by
    intro inst state velocity geometry
    simp [normalizedSubstrateC19Lagrangian, chi0,
      chi_kinetic_normalization_eq_one]
  nonnegativeHamiltonian := by
    intro inst state velocity geometry
    rw [normalized_substrate_hamiltonian_uses_equal_grade_kinetic_weight]
    exact substrate_c19_hamiltonian_nonnegative chi0 1 state velocity geometry
      (by norm_num [chi0]) (by norm_num)

end
end LeanDirac
