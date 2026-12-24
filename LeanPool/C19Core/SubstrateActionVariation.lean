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

public import LeanPool.C19Core.SubstrateAction
public import LeanPool.C19Core.Differential

/-!
# Substrate-action first variation

This module differentiates the substrate potential directly. It remains
upstream of every Dirac, Clifford, and spinor completion theorem.
-/

@[expose] public section


namespace LeanDirac

variable {Site : Type} {Edge : Type*}

noncomputable section
open BigOperators

/-- Directional first variation of the sixth-power chi radial well. -/
def substrateRadialWellFirstVariation (chi0Value rhoChi chiPair : Real) : Real :=
  3 * (rhoChi - chi0Value ^ 2) ^ 5 / chi0Value ^ 8 * chiPair

theorem substrate_radial_well_hasDerivAt
    (chi0Value : Real) (state direction : State Site) (site : Site) :
    AnalyticHasDerivAt
      (fun eps : Real => substrateRadialWell chi0Value
        (density ((stateLine state direction eps).chi site)))
      (substrateRadialWellFirstVariation chi0Value
        (density (state.chi site))
        (c3RealPair (state.chi site) (direction.chi site))) 0 := by
  have hChi := density_quadratic_line_hasDerivAt
    (state.chi site) (direction.chi site) c3Zero
  have hChi' : AnalyticHasDerivAt
      (fun eps : Real => density ((stateLine state direction eps).chi site))
      (2 * c3RealPair (state.chi site) (direction.chi site)) 0 := by
    convert hChi using 1
    funext eps
    simp [stateLine, c3Line, c3QuadraticLine]
  have h := ((hChi'.sub_const (chi0Value ^ 2)).pow 6).div_const
    (4 * chi0Value ^ 8)
  convert h using 1
  · funext eps
    simp [substrateRadialWell, Pi.pow_apply]
  · unfold substrateRadialWellFirstVariation
    simp [stateLine, c3Line]
    ring

/-- Directional first variation of the complete on-site substrate potential. -/
def substrateSitePotentialFirstVariation (chi0Value : Real)
    (state direction : State Site) (site : Site) : Real :=
  let rhoPsi := density (state.psi site)
  let rhoChi := density (state.chi site)
  substrateRadialWellFirstVariation chi0Value rhoChi
      (c3RealPair (state.chi site) (direction.chi site)) +
    rhoPsi * c3RealPair (state.chi site) (direction.chi site) +
    (rhoChi + rhoPsi) *
      c3RealPair (state.psi site) (direction.psi site)

theorem substrate_site_potential_hasDerivAt (chi0Value : Real)
    (state direction : State Site) (site : Site) :
    AnalyticHasDerivAt
      (fun eps : Real =>
        substrateSitePotential chi0Value (stateLine state direction eps) site)
      (substrateSitePotentialFirstVariation chi0Value state direction site) 0 := by
  have hRadial := substrate_radial_well_hasDerivAt
    chi0Value state direction site
  have hChi := density_quadratic_line_hasDerivAt
    (state.chi site) (direction.chi site) c3Zero
  have hPsi := density_quadratic_line_hasDerivAt
    (state.psi site) (direction.psi site) c3Zero
  have hChi' : AnalyticHasDerivAt
      (fun eps : Real => density ((stateLine state direction eps).chi site))
      (2 * c3RealPair (state.chi site) (direction.chi site)) 0 := by
    convert hChi using 1
    funext eps
    simp [stateLine, c3Line, c3QuadraticLine]
  have hPsi' : AnalyticHasDerivAt
      (fun eps : Real => density ((stateLine state direction eps).psi site))
      (2 * c3RealPair (state.psi site) (direction.psi site)) 0 := by
    convert hPsi using 1
    funext eps
    simp [stateLine, c3Line, c3QuadraticLine]
  have h := (hRadial.add ((hChi'.mul hPsi').div_const 2)).add
    ((hPsi'.pow 2).div_const 4)
  convert h using 1
  · funext eps
    simp [substrateSitePotential, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  · unfold substrateSitePotentialFirstVariation
    dsimp
    simp [stateLine, c3Line]
    ring

/-- Difference of chi values across a directed bond. -/
def chiBondDifference (state : State Site) (edge : Bond Site) : C3 :=
  difference (state.chi edge.source) (state.chi edge.target)

/-- Difference of the chi variation across a directed bond. -/
def chiBondFirstVariation (direction : State Site) (edge : Bond Site) : C3 :=
  difference (direction.chi edge.source) (direction.chi edge.target)

theorem chi_bond_state_line_exact (state direction : State Site)
    (edge : Bond Site) (eps : Real) :
    chiBondDifference (stateLine state direction eps) edge =
      c3Line (chiBondDifference state edge)
        (chiBondFirstVariation direction edge) eps := by
  funext component
  simp [chiBondDifference, chiBondFirstVariation, stateLine, c3Line,
    c3Add, c3ScaleReal, difference]
  ring

/-- Directional first variation of one chi spring-bond energy. -/
def substrateChiSpringBondFirstVariation
    (state direction : State Site) (edge : Bond Site) : Real :=
  edge.weight * c3RealPair (chiBondDifference state edge)
    (chiBondFirstVariation direction edge)

theorem substrate_chi_spring_bond_hasDerivAt
    (state direction : State Site) (edge : Bond Site) :
    AnalyticHasDerivAt
      (fun eps : Real =>
        substrateChiSpringBond (stateLine state direction eps) edge)
      (substrateChiSpringBondFirstVariation state direction edge) 0 := by
  have hDensity := density_quadratic_line_hasDerivAt
    (chiBondDifference state edge)
    (chiBondFirstVariation direction edge) c3Zero
  have hLine : AnalyticHasDerivAt
      (fun eps : Real => density
        (chiBondDifference (stateLine state direction eps) edge))
      (2 * c3RealPair (chiBondDifference state edge)
        (chiBondFirstVariation direction edge)) 0 := by
    convert hDensity using 1
    funext eps
    rw [chi_bond_state_line_exact]
    simp [c3Line, c3QuadraticLine]
  have h := HasDerivAt.const_mul (edge.weight / 2) hLine
  convert h using 1
  · funext eps
    simp [substrateChiSpringBond, chiBondDifference]
  · unfold substrateChiSpringBondFirstVariation
    ring

/-- Directional first variation of the complete finite substrate potential. -/
def substratePotentialFirstVariation [Fintype Site] [Fintype Edge]
    (chi0Value : Real) (state direction : State Site)
    (bond : Edge -> Bond Site) : Real :=
  (Finset.univ.sum fun site =>
    substrateSitePotentialFirstVariation chi0Value state direction site) +
  (Finset.univ.sum fun edge =>
    exteriorAreaBondFirstVariation chi0Value state direction (bond edge)) +
  Finset.univ.sum fun edge =>
    substrateChiSpringBondFirstVariation state direction (bond edge)

theorem substrate_potential_hasDerivAt [Fintype Site] [Fintype Edge]
    (chi0Value : Real) (state direction : State Site)
    (bond : Edge -> Bond Site) :
    AnalyticHasDerivAt
      (fun eps : Real =>
        substratePotential chi0Value (stateLine state direction eps) bond)
      (substratePotentialFirstVariation chi0Value state direction bond) 0 := by
  have hsites := HasDerivAt.fun_sum
    (u := Finset.univ)
    (fun site _ =>
      substrate_site_potential_hasDerivAt chi0Value state direction site)
  have hareas := HasDerivAt.fun_sum
    (u := Finset.univ)
    (fun edge _ => exterior_area_bond_hasDerivAt
      chi0Value state direction (bond edge))
  have hsprings := HasDerivAt.fun_sum
    (u := Finset.univ)
    (fun edge _ => substrate_chi_spring_bond_hasDerivAt
      state direction (bond edge))
  have h := (hsites.add hareas).add hsprings
  convert h using 1
  · funext eps
    simp [substratePotential]
  · rfl

/--
Certificate that the stated on-site, spring, and total expressions are the action's
analytic first variations.
-/
structure SubstrateActionVariationCertificate (Site : Type) : Prop where
  siteVariation : forall (chi0Value : Real)
    (state direction : State Site) (site : Site),
    AnalyticHasDerivAt
      (fun eps : Real =>
        substrateSitePotential chi0Value (stateLine state direction eps) site)
      (substrateSitePotentialFirstVariation chi0Value state direction site) 0
  springVariation : forall (state direction : State Site) (edge : Bond Site),
    AnalyticHasDerivAt
      (fun eps : Real =>
        substrateChiSpringBond (stateLine state direction eps) edge)
      (substrateChiSpringBondFirstVariation state direction edge) 0
  potentialVariation : forall {VariationSite VariationEdge : Type}
    [Fintype VariationSite] [Fintype VariationEdge]
    (chi0Value : Real) (state direction : State VariationSite)
    (bond : VariationEdge -> Bond VariationSite),
    AnalyticHasDerivAt
      (fun eps : Real =>
        substratePotential chi0Value (stateLine state direction eps) bond)
      (substratePotentialFirstVariation chi0Value state direction bond) 0

theorem substrate_action_variation : SubstrateActionVariationCertificate Site where
  siteVariation := substrate_site_potential_hasDerivAt
  springVariation := substrate_chi_spring_bond_hasDerivAt
  potentialVariation := substrate_potential_hasDerivAt

end
end LeanDirac
