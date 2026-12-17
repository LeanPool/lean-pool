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

public import LeanPool.LatticeDiracDerivation.NativeAction
public import LeanPool.LatticeDiracDerivation.Core.Differential

/-!
# Generic first variation of the native two-field action

This module derives the directional derivative of the full native potential.
It imports only the native action and therefore carries no prepared rays,
background, spinor, or downstream Dirac dependency.
-/

@[expose] public section

namespace LeanDirac

variable {Site : Type} {Edge : Type*}

noncomputable section
open BigOperators

/-- The directional derivative of the on-site part of the reciprocal potential. -/
def sitePotentialFirstVariation (chi0 : ℝ)
    (state direction : State Site) (site : Site) : ℝ :=
  let rhoPsi := density (state.psi site)
  let rhoChi := density (state.chi site)
  (rhoChi - chi0 ^ 2 + rhoPsi) *
      c3RealPair (state.chi site) (direction.chi site) +
    (rhoChi + rhoPsi) *
      c3RealPair (state.psi site) (direction.psi site)

theorem site_potential_hasDerivAt (chi0 : ℝ)
    (state direction : State Site) (site : Site) :
    AnalyticHasDerivAt
      (fun eps : ℝ => sitePotential chi0 (stateLine state direction eps) site)
      (sitePotentialFirstVariation chi0 state direction site) 0 := by
  have hChi := density_quadratic_line_hasDerivAt
    (state.chi site) (direction.chi site) c3Zero
  have hPsi := density_quadratic_line_hasDerivAt
    (state.psi site) (direction.psi site) c3Zero
  have hChi' : AnalyticHasDerivAt
      (fun eps : ℝ => density ((stateLine state direction eps).chi site))
      (2 * c3RealPair (state.chi site) (direction.chi site)) 0 := by
    convert hChi using 1
    funext eps
    simp [stateLine, c3Line, c3QuadraticLine]
  have hPsi' : AnalyticHasDerivAt
      (fun eps : ℝ => density ((stateLine state direction eps).psi site))
      (2 * c3RealPair (state.psi site) (direction.psi site)) 0 := by
    convert hPsi using 1
    funext eps
    simp [stateLine, c3Line, c3QuadraticLine]
  have h :=
    ((((hChi'.sub_const (chi0 ^ 2)).pow 2).div_const 4).add
      ((hChi'.mul hPsi').div_const 2)).add
      ((hPsi'.pow 2).div_const 4)
  convert h using 1
  · funext eps
    simp [sitePotential, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  · unfold sitePotentialFirstVariation
    dsimp
    simp [stateLine, c3Line]
    ring

/-- The sum of the on-site and bond variations of the native potential. -/
def potentialFirstVariation [Fintype Site] [Fintype Edge]
    (chi0 : ℝ) (state direction : State Site)
    (bond : Edge → Bond Site) : ℝ :=
  (∑ site, sitePotentialFirstVariation chi0 state direction site) +
    ∑ edge, exteriorAreaBondFirstVariation chi0 state direction (bond edge)

theorem potential_hasDerivAt [Fintype Site] [Fintype Edge]
    (chi0 : ℝ) (state direction : State Site)
    (bond : Edge → Bond Site) :
    AnalyticHasDerivAt
      (fun eps : ℝ => potential chi0 (stateLine state direction eps) bond)
      (potentialFirstVariation chi0 state direction bond) 0 := by
  have hsites := HasDerivAt.fun_sum
    (u := Finset.univ)
    (fun site _ => site_potential_hasDerivAt chi0 state direction site)
  have hedges := HasDerivAt.fun_sum
    (u := Finset.univ)
    (fun edge _ => exterior_area_bond_hasDerivAt
      chi0 state direction (bond edge))
  have h := hsites.add hedges
  convert h using 1
  · funext eps
    simp [potential]
  · rfl

end
end LeanDirac
