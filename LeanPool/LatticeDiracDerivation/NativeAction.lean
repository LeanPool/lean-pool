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

public import LeanPool.LatticeDiracDerivation.ExteriorArea
public import LeanPool.LatticeDiracDerivation.C19Geometry

/-! Equal-metric tangent action used by the Dirac factorization. -/

@[expose] public section

namespace LeanDirac

variable {Site : Type} {Edge : Type*}

noncomputable section
open BigOperators

/-- The on-site potential `(ρχ - chi0 ^ 2) ^ 2 / 4 + ρχ * ρψ / 2 + ρψ ^ 2 / 4`, where `ρψ` and
`ρχ` are the squared norms of the `psi` and `chi` fields at `site`. -/
def sitePotential (chi0 : ℝ) (state : State Site) (site : Site) : ℝ :=
  let rhoPsi := density (state.psi site)
  let rhoChi := density (state.chi site)
  (rhoChi - chi0 ^ 2) ^ 2 / 4 + rhoChi * rhoPsi / 2 + rhoPsi ^ 2 / 4

/-- The total potential energy: the sum of `sitePotential` over all sites plus the sum of
`exteriorAreaBond` over all edges, each edge mapped to a bond by `bond`. -/
def potential [Fintype Site] [Fintype Edge]
    (chi0 : ℝ) (state : State Site) (bond : Edge → Bond Site) : ℝ :=
  (∑ site, sitePotential chi0 state site) +
    ∑ edge, exteriorAreaBond chi0 state (bond edge)

/-- The Lagrangian, kinetic energy minus potential energy. -/
def lagrangian [Fintype Site] [Fintype Edge]
    (chi0 B : ℝ) (state : State Site) (velocity : Velocity Site)
    (bond : Edge → Bond Site) : ℝ :=
  kinetic B velocity - potential chi0 state bond

/-- The Hamiltonian, kinetic energy plus potential energy. -/
def hamiltonian [Fintype Site] [Fintype Edge]
    (chi0 B : ℝ) (state : State Site) (velocity : Velocity Site)
    (bond : Edge → Bond Site) : ℝ :=
  kinetic B velocity + potential chi0 state bond

/-- The potential energy `potential` with edges the directed C19 edges of `geometry`. -/
def c19Potential [Fintype Site]
    (chi0 : ℝ) (state : State Site) (geometry : C19Lattice Site) : ℝ :=
  potential (Edge := C19Edge Site) chi0 state (c19Bond geometry)

/-- The Lagrangian `lagrangian` with edges the directed C19 edges of `geometry`. -/
def c19Lagrangian [Fintype Site]
    (chi0 B : ℝ) (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : ℝ :=
  lagrangian (Edge := C19Edge Site) chi0 B state velocity (c19Bond geometry)

/-- The Hamiltonian `hamiltonian` with edges the directed C19 edges of `geometry`. -/
def c19Hamiltonian [Fintype Site]
    (chi0 B : ℝ) (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : ℝ :=
  hamiltonian (Edge := C19Edge Site) chi0 B state velocity (c19Bond geometry)

/-- Auxiliary equal-metric action used to isolate the transverse tangent. Its
chi kinetic weight is the value derived in `Foundation` from the Euclidean
cubical Clifford metric. -/
def equalMetricReferenceC19Lagrangian [Fintype Site]
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : ℝ :=
  c19Lagrangian chi0 chiKineticNormalization state velocity geometry

/--
Hamiltonian companion of the quartic reference C19 action with the derived
equal-grade kinetic weight.
-/
def equalMetricReferenceC19Hamiltonian [Fintype Site]
    (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) : ℝ :=
  c19Hamiltonian chi0 chiKineticNormalization state velocity geometry

theorem equal_metric_reference_c19_lagrangian_uses_derived_kinetic_weight
    [Fintype Site] (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    equalMetricReferenceC19Lagrangian state velocity geometry =
      c19Lagrangian chi0 1 state velocity geometry := by
  simp [equalMetricReferenceC19Lagrangian, chi_kinetic_normalization_eq_one]

theorem equal_metric_reference_c19_hamiltonian_uses_derived_kinetic_weight
    [Fintype Site] (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) :
    equalMetricReferenceC19Hamiltonian state velocity geometry =
      c19Hamiltonian chi0 1 state velocity geometry := by
  simp [equalMetricReferenceC19Hamiltonian, chi_kinetic_normalization_eq_one]

theorem site_potential_nonnegative
    (chi0 : ℝ) (state : State Site) (site : Site) :
    0 ≤ sitePotential chi0 state site := by
  unfold sitePotential
  dsimp
  have hp := density_nonnegative (state.psi site)
  have hx := density_nonnegative (state.chi site)
  positivity

theorem potential_nonnegative [Fintype Site] [Fintype Edge]
    (chi0 : ℝ) (state : State Site) (bond : Edge → Bond Site)
    (hchi : 0 < chi0) (hweight : ∀ edge, 0 ≤ (bond edge).weight) :
    0 ≤ potential chi0 state bond := by
  unfold potential
  apply add_nonneg
  · exact Finset.sum_nonneg (fun site _ =>
      site_potential_nonnegative chi0 state site)
  · exact Finset.sum_nonneg (fun edge _ =>
      exterior_area_bond_nonnegative chi0 state (bond edge)
        hchi (hweight edge))

theorem hamiltonian_nonnegative [Fintype Site] [Fintype Edge]
    (chi0 B : ℝ) (state : State Site) (velocity : Velocity Site)
    (bond : Edge → Bond Site) (hchi : 0 < chi0) (hB : 0 ≤ B)
    (hweight : ∀ edge, 0 ≤ (bond edge).weight) :
    0 ≤ hamiltonian chi0 B state velocity bond := by
  exact add_nonneg (kinetic_nonnegative B velocity hB)
    (potential_nonnegative chi0 state bond hchi hweight)

theorem c19_hamiltonian_nonnegative [Fintype Site]
    (chi0 B : ℝ) (state : State Site) (velocity : Velocity Site)
    (geometry : C19Lattice Site) (hchi : 0 < chi0) (hB : 0 ≤ B) :
    0 ≤ c19Hamiltonian chi0 B state velocity geometry := by
  exact hamiltonian_nonnegative chi0 B state velocity (c19Bond geometry)
    hchi hB (fun edge => le_of_lt (c19_bond_weight_positive geometry edge))

theorem total_capacity_coefficients_unique
    (a mu chi0 : ℝ) (hunit : 4 * a = 1)
    (hvacuum : 2 * mu = chi0 ^ 2) :
    a = 1/4 ∧ mu = chi0 ^ 2/2 := by
  constructor <;> linarith

theorem total_capacity_expansion (rhoChi rhoPsi chi0 : ℝ) :
    (rhoChi + rhoPsi) ^ 2 / 4 - chi0 ^ 2 * rhoChi / 2 + chi0 ^ 4 / 4 =
      (rhoChi - chi0 ^ 2) ^ 2 / 4 +
        rhoChi * rhoPsi / 2 + rhoPsi ^ 2 / 4 := by
  ring

end
end LeanDirac
