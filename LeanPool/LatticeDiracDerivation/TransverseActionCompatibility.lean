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

public import LeanPool.LatticeDiracDerivation.SubstrateActionVariation
public import LeanPool.LatticeDiracDerivation.EqualMetricReferenceDirac

/-!
# Exact free-transverse action compatibility

On the finite-periodic transverse family used by the Dirac derivation, chi
remains the same uniform axial vacuum at every site. The radial correction and
direct chi spring therefore vanish exactly. The substrate action and its
equal-metric tangent reference agree on this restricted family for every
perturbation amplitude, before taking a tangent or continuum limit.
-/

@[expose] public section


namespace LeanDirac

variable {Site : Type} {Edge : Type*}
variable {Mode : Type}

noncomputable section

theorem substrate_uniform_axial_vacuum_site_potential_zero
    (r : Real) (site : Site) :
    substrateSitePotential r (uniformAxialVacuum r) site = 0 := by
  simp [substrateSitePotential, substrateRadialWell, uniformAxialVacuum, density,
    Fin.sum_univ_succ, Complex.normSq, pow_two]

theorem substrate_uniform_axial_vacuum_chi_spring_zero
    (r : Real) (edge : Bond Site) :
    substrateChiSpringBond (uniformAxialVacuum r) edge = 0 := by
  simp [substrateChiSpringBond, uniformAxialVacuum, difference, density]

theorem substrate_uniform_axial_vacuum_potential_zero
    [Fintype Site] [Fintype Edge]
    (r : Real) (bond : Edge -> Bond Site) :
    substratePotential r (uniformAxialVacuum r) bond = 0 := by
  simp [substratePotential, substrate_uniform_axial_vacuum_site_potential_zero,
    uniform_axial_vacuum_bond_zero,
    substrate_uniform_axial_vacuum_chi_spring_zero]

theorem substrate_uniform_axial_vacuum_is_global_minimum
    [Fintype Site] [Fintype Edge]
    (r : Real) (hr : 0 < r) (bond : Edge -> Bond Site)
    (hweight : forall edge, 0 <= (bond edge).weight) (state : State Site) :
    substratePotential r (uniformAxialVacuum r) bond <=
      substratePotential r state bond := by
  rw [substrate_uniform_axial_vacuum_potential_zero]
  exact substrate_potential_nonnegative r state bond hr hweight

theorem substrate_uniform_transverse_site_potential_eq_reference
    (r eps : Real) (f g : Site -> Complex) (site : Site) :
    substrateSitePotential r (uniformTransverseState r eps f g) site =
      sitePotential r (uniformTransverseState r eps f g) site := by
  unfold substrateSitePotential substrateRadialWell sitePotential
  rw [uniform_transverse_psi_density, uniform_transverse_chi_density]
  ring

theorem substrate_uniform_transverse_chi_spring_zero
    (r eps : Real) (f g : Site -> Complex) (edge : Bond Site) :
    substrateChiSpringBond (uniformTransverseState r eps f g) edge = 0 := by
  simp [substrateChiSpringBond, uniformTransverseState, difference, density]

theorem substrate_uniform_transverse_potential_eq_reference
    [Fintype Site] [Fintype Edge]
    (r eps : Real) (f g : Site -> Complex) (bond : Edge -> Bond Site) :
    substratePotential r (uniformTransverseState r eps f g) bond =
      potential r (uniformTransverseState r eps f g) bond := by
  unfold substratePotential potential
  simp_rw [substrate_uniform_transverse_site_potential_eq_reference,
    substrate_uniform_transverse_chi_spring_zero]
  simp

theorem substrate_uniform_transverse_lagrangian_eq_reference
    [Fintype Site] [Fintype Edge]
    (r B eps : Real) (f g fDot gDot : Site -> Complex)
    (bond : Edge -> Bond Site) :
    substrateLagrangian r B
        (uniformTransverseState r eps f g)
        (uniformTransverseVelocity eps fDot gDot) bond =
      lagrangian r B
        (uniformTransverseState r eps f g)
        (uniformTransverseVelocity eps fDot gDot) bond := by
  unfold substrateLagrangian lagrangian
  rw [substrate_uniform_transverse_potential_eq_reference]

theorem substrate_uniform_transverse_site_first_variation_eq_reference
    (r eps : Real) (f g : Site -> Complex)
    (direction : State Site) (site : Site) :
    substrateSitePotentialFirstVariation r
        (uniformTransverseState r eps f g) direction site =
      sitePotentialFirstVariation r
        (uniformTransverseState r eps f g) direction site := by
  unfold substrateSitePotentialFirstVariation
    substrateRadialWellFirstVariation sitePotentialFirstVariation
  dsimp
  rw [uniform_transverse_psi_density, uniform_transverse_chi_density]
  ring

theorem substrate_uniform_transverse_spring_first_variation_zero
    (r eps : Real) (f g : Site -> Complex)
    (direction : State Site) (edge : Bond Site) :
    substrateChiSpringBondFirstVariation
      (uniformTransverseState r eps f g) direction edge = 0 := by
  simp [substrateChiSpringBondFirstVariation, chiBondDifference,
    uniformTransverseState, difference, c3RealPair]

theorem substrate_uniform_transverse_potential_first_variation_eq_reference
    [Fintype Site] [Fintype Edge]
    (r eps : Real) (f g : Site -> Complex)
    (direction : State Site) (bond : Edge -> Bond Site) :
    substratePotentialFirstVariation r
        (uniformTransverseState r eps f g) direction bond =
      potentialFirstVariation r
        (uniformTransverseState r eps f g) direction bond := by
  unfold substratePotentialFirstVariation potentialFirstVariation
  simp_rw [substrate_uniform_transverse_site_first_variation_eq_reference,
    substrate_uniform_transverse_spring_first_variation_zero]
  simp

theorem substrate_periodic_transverse_component_first_variation_eq_reference
    {L : Nat} [NeZero L] [Fintype Edge]
    (r eps : Real) (component : PeriodicTransverseChannel)
    (field : PeriodicCubicSite L -> Complex)
    (direction : State (PeriodicCubicSite L))
    (bond : Edge -> Bond (PeriodicCubicSite L)) :
    substratePotentialFirstVariation r
        (periodicTransverseComponentState r eps component field)
        direction bond =
      potentialFirstVariation r
        (periodicTransverseComponentState r eps component field)
        direction bond := by
  unfold periodicTransverseComponentState
  split <;>
    exact substrate_uniform_transverse_potential_first_variation_eq_reference
      r eps _ _ direction bond

theorem periodic_substrate_lagrangian_eq_reference
    {L : Nat} [NeZero L] {momentum : LatticeMomentum}
    (r B eps : Real) (mode : PeriodicC19FourierMode L momentum)
    (position velocity : UniformCell2) :
    substrateC19Lagrangian r B
        (periodicModeState r eps mode position)
        (periodicModeVelocity eps mode velocity)
        (periodicC19Geometry L) =
      c19Lagrangian r B
        (periodicModeState r eps mode position)
        (periodicModeVelocity eps mode velocity)
        (periodicC19Geometry L) := by
  exact substrate_uniform_transverse_lagrangian_eq_reference
    r B eps
    (periodicModeField mode (position 0))
    (periodicModeField mode (position 1))
    (periodicModeField mode (velocity 0))
    (periodicModeField mode (velocity 1))
    (c19Bond (periodicC19Geometry L))

theorem periodic_normalized_substrate_lagrangian_eq_reference
    {L : Nat} [NeZero L] {momentum : LatticeMomentum}
    (eps : Real) (mode : PeriodicC19FourierMode L momentum)
    (position velocity : UniformCell2) :
    normalizedSubstrateC19Lagrangian
        (periodicModeState chi0 eps mode position)
        (periodicModeVelocity eps mode velocity)
        (periodicC19Geometry L) =
      equalMetricReferenceC19Lagrangian
        (periodicModeState chi0 eps mode position)
        (periodicModeVelocity eps mode velocity)
        (periodicC19Geometry L) := by
  exact periodic_substrate_lagrangian_eq_reference
    chi0 chiKineticNormalization eps mode position velocity

/--
Certificate that the current and quartic reference actions agree on the selected
transverse tangent family only.
-/
structure TransverseActionCompatibilityCertificate (Site : Type) : Prop where
  vacuumZero : forall {VacuumSite VacuumEdge : Type}
    [Fintype VacuumSite] [Fintype VacuumEdge]
    (r : Real) (bond : VacuumEdge -> Bond VacuumSite),
    substratePotential r (uniformAxialVacuum r) bond = 0
  vacuumGlobalMinimum : forall {VacuumSite VacuumEdge : Type}
    [Fintype VacuumSite] [Fintype VacuumEdge]
    (r : Real) (_hr : 0 < r) (bond : VacuumEdge -> Bond VacuumSite)
    (_hweight : forall edge, 0 <= (bond edge).weight)
    (state : State VacuumSite),
    substratePotential r (uniformAxialVacuum r) bond <=
      substratePotential r state bond
  siteEquality : forall (r eps : Real) (f g : Site -> Complex) (site : Site),
    substrateSitePotential r (uniformTransverseState r eps f g) site =
      sitePotential r (uniformTransverseState r eps f g) site
  springVanishes : forall (r eps : Real) (f g : Site -> Complex)
    (edge : Bond Site),
    substrateChiSpringBond (uniformTransverseState r eps f g) edge = 0
  firstVariationEquality : forall {VariationSite VariationEdge : Type}
    [Fintype VariationSite] [Fintype VariationEdge]
    (r eps : Real) (f g : VariationSite -> Complex)
    (direction : State VariationSite)
    (bond : VariationEdge -> Bond VariationSite),
    substratePotentialFirstVariation r
        (uniformTransverseState r eps f g) direction bond =
      potentialFirstVariation r
        (uniformTransverseState r eps f g) direction bond
  finitePeriodicEquality : forall {L : Nat} [NeZero L]
    {momentum : LatticeMomentum} (eps : Real)
    (mode : PeriodicC19FourierMode L momentum)
    (position velocity : UniformCell2),
    normalizedSubstrateC19Lagrangian
        (periodicModeState chi0 eps mode position)
        (periodicModeVelocity eps mode velocity)
        (periodicC19Geometry L) =
      equalMetricReferenceC19Lagrangian
        (periodicModeState chi0 eps mode position)
        (periodicModeVelocity eps mode velocity)
        (periodicC19Geometry L)

theorem substrate_transverse_action_compatibility :
    TransverseActionCompatibilityCertificate Site where
  vacuumZero := substrate_uniform_axial_vacuum_potential_zero
  vacuumGlobalMinimum := substrate_uniform_axial_vacuum_is_global_minimum
  siteEquality := substrate_uniform_transverse_site_potential_eq_reference
  springVanishes := substrate_uniform_transverse_chi_spring_zero
  firstVariationEquality :=
    substrate_uniform_transverse_potential_first_variation_eq_reference
  finitePeriodicEquality := periodic_normalized_substrate_lagrangian_eq_reference

end
end LeanDirac
