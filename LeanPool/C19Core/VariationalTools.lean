/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import LeanPool.C19Core.V37Substrate

/-! # Variational Tools -/

@[expose] public section

variable {Site Edge : Type}

namespace Stage1Native
export LeanEinstein.V37Substrate
  (C3 chi0 State Velocity density difference C19Neighbor c19Coord c19Weight c19Reverse
   c19_reverse_coord C19Lattice C19Edge wedge)
end Stage1Native

/- Source: LeanDirac.Foundation -/
namespace Stage1Native

noncomputable section
open BigOperators Complex

/-- A directed pair of sites carrying a real weight. -/
structure Bond (Site : Type) where
  /-- Starting site of a directed bond. -/
  source : Site
  /-- Ending site of a directed bond. -/
  target : Site
  /-- Coefficient assigned to the directed bond. -/
  weight : ℝ

/-- Sum of the quadratic kinetic energies of the two triplet fields. -/
def kinetic [Fintype Site] (B : ℝ) (velocity : Velocity Site) : ℝ :=
  (∑ site, density (velocity.psiDot site)) / 2 +
    B * (∑ site, density (velocity.chiDot site)) / 2

end
end Stage1Native


/- Source: LeanDirac.C19Geometry -/
namespace Stage1Native

theorem c19_weight_positive (neighbor : C19Neighbor) :
    0 < c19Weight neighbor := by
  unfold c19Weight
  split <;> norm_num

/-- Weighted directed bond determined by a C19 site and direction. -/
def c19Bond (geometry : C19Lattice Site) (edge : C19Edge Site) : Bond Site where
  source := edge.1
  target := geometry.neighbor edge.1 edge.2
  weight := c19Weight edge.2

end Stage1Native

/- Source: LeanDirac.ExteriorArea -/
namespace Stage1Native

noncomputable section
open Complex

/-- Bond energy from the difference of the endpoint exterior products. -/
def exteriorAreaBond (chi0 : ℝ) (state : State Site)
    (edge : Bond Site) : ℝ :=
  edge.weight / (2 * chi0^2) * density
    (difference
      (wedge (state.chi edge.source) (state.psi edge.source))
      (wedge (state.chi edge.target) (state.psi edge.target)))

/-- Coordinate unit triplet for an internal component. -/
def basis (selected : Fin 3) : C3 :=
  fun component => if component = selected then 1 else 0

end
end Stage1Native


/- Source: LeanDirac.NativeAction -/
namespace Stage1Native

noncomputable section
open BigOperators

/-- Single-site contribution to the potential used in the variation. -/
def sitePotential (chi0 : ℝ) (state : State Site) (site : Site) : ℝ :=
  let rhoPsi := density (state.psi site)
  let rhoChi := density (state.chi site)
  (rhoChi - chi0^2)^2 / 4 + rhoChi * rhoPsi / 2 + rhoPsi^2 / 4

/-- Sum of site potentials and exterior-area bond energies. -/
def potential [Fintype Site] [Fintype Edge]
    (chi0 : ℝ) (state : State Site) (bond : Edge → Bond Site) : ℝ :=
  (∑ site, sitePotential chi0 state site) +
    ∑ edge, exteriorAreaBond chi0 state (bond edge)

/-- Specialization of the potential to the bonds of a C19 lattice. -/
def c19Potential [Fintype Site]
    (chi0 : ℝ) (state : State Site) (geometry : C19Lattice Site) : ℝ :=
  potential (Edge := C19Edge Site) chi0 state (c19Bond geometry)

end
end Stage1Native


/- Source: LeanDirac.Dirac003 -/
namespace Stage1Native

noncomputable section
open BigOperators

/-- Real derivative predicate used for one-parameter field variations. -/
abbrev AnalyticHasDerivAt (f : ℝ → ℝ) (f' x : ℝ) : Prop :=
  @HasDerivAt ℝ inferInstance ℝ
    Real.normedAddCommGroup.toAddCommGroup
    RCLike.toInnerProductSpaceReal.toModule
    inferInstance inferInstance f f' x

/-- Real bilinear pairing underlying variations of the complex triplets. -/
def c3RealPair (u v : C3) : ℝ :=
  ∑ component, (u component * star (v component)).re

/-- Componentwise addition of triplets. -/
def c3Add (u v : C3) : C3 := fun component => u component + v component

/-- Multiply each complex component by a real scalar. -/
def c3ScaleReal (a : ℝ) (u : C3) : C3 :=
  fun component => (a : ℂ) * u component

/-- Triplet polynomial with specified constant, linear and quadratic coefficients. -/
def c3QuadraticLine (u v q : C3) (eps : ℝ) : C3 :=
  c3Add (c3Add u (c3ScaleReal eps v)) (c3ScaleReal (eps^2) q)

theorem density_quadratic_line_exact (u v q : C3) (eps : ℝ) :
    density (c3QuadraticLine u v q eps) =
      density u + 2 * eps * c3RealPair u v +
      eps^2 * (density v + 2 * c3RealPair u q) +
      2 * eps^3 * c3RealPair v q + eps^4 * density q := by
  simp [density, c3QuadraticLine, c3Add, c3ScaleReal, c3RealPair,
    Fin.sum_univ_succ, Complex.normSq]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

theorem density_quadratic_line_hasDerivAt (u v q : C3) :
    AnalyticHasDerivAt (fun eps : ℝ => density (c3QuadraticLine u v q eps))
      (2 * c3RealPair u v) 0 := by
  have hfun :
      (fun eps : ℝ => density (c3QuadraticLine u v q eps)) =
      (fun eps : ℝ =>
        density u + 2 * eps * c3RealPair u v +
        eps^2 * (density v + 2 * c3RealPair u q) +
        2 * eps^3 * c3RealPair v q + eps^4 * density q) := by
    funext eps
    exact density_quadratic_line_exact u v q eps
  rw [hfun]
  have hconst := hasDerivAt_const (𝕜 := ℝ) 0 (density u)
  have hlinear := (HasDerivAt.const_mul (2 : ℝ)
    (hasDerivAt_id (0 : ℝ))).mul_const (c3RealPair u v)
  have hquad := (hasDerivAt_pow 2 (0 : ℝ)).mul_const
    (density v + 2 * c3RealPair u q)
  have hcubic := (HasDerivAt.const_mul (2 : ℝ)
    (hasDerivAt_pow 3 (0 : ℝ))).mul_const (c3RealPair v q)
  have hquartic := (hasDerivAt_pow 4 (0 : ℝ)).mul_const (density q)
  have hsum := (((hconst.add hlinear).add hquad).add hcubic).add hquartic
  convert hsum using 1
  · funext eps
    simp only [Pi.add_apply, id_eq]
  · norm_num

/-- Triplet with all three complex components zero. -/
def c3Zero : C3 := fun _ => 0

@[simp] theorem c3_scale_zero (a : ℝ) : c3ScaleReal a c3Zero = c3Zero := by
  funext component
  simp [c3ScaleReal, c3Zero]

@[simp] theorem c3_zero_scale (u : C3) : c3ScaleReal 0 u = c3Zero := by
  funext component
  simp [c3ScaleReal, c3Zero]

@[simp] theorem c3_add_zero_right (u : C3) : c3Add u c3Zero = u := by
  funext component
  simp [c3Add, c3Zero]

/-- Affine line in triplet space through a base point in a given direction. -/
def c3Line (u v : C3) (eps : ℝ) : C3 :=
  c3Add u (c3ScaleReal eps v)

/-- Vary both fields along their specified affine lines. -/
def stateLine (state direction : State Site) (eps : ℝ) : State Site where
  psi site := c3Line (state.psi site) (direction.psi site) eps
  chi site := c3Line (state.chi site) (direction.chi site) eps

/-- Linear coefficient of the onsite exterior product along a state variation. -/
def wedgeFirstVariation (state direction : State Site) (site : Site) : C3 :=
  c3Add
    (wedge (direction.chi site) (state.psi site))
    (wedge (state.chi site) (direction.psi site))

/-- Quadratic coefficient of the onsite exterior product along a state variation. -/
def wedgeSecondVariation (direction : State Site) (site : Site) : C3 :=
  wedge (direction.chi site) (direction.psi site)

theorem wedge_state_line_exact (state direction : State Site)
    (site : Site) (eps : ℝ) :
    wedge ((stateLine state direction eps).chi site)
      ((stateLine state direction eps).psi site) =
      c3QuadraticLine
        (wedge (state.chi site) (state.psi site))
        (wedgeFirstVariation state direction site)
        (wedgeSecondVariation direction site) eps := by
  funext component
  fin_cases component <;>
    simp [stateLine, c3Line, c3Add, c3ScaleReal, c3QuadraticLine,
      wedgeFirstVariation, wedgeSecondVariation, wedge] <;>
    ring

/-- Exterior product at the target minus that at the source. -/
def bondAreaDifference (state : State Site) (edge : Bond Site) : C3 :=
  difference
    (wedge (state.chi edge.source) (state.psi edge.source))
    (wedge (state.chi edge.target) (state.psi edge.target))

/-- Linear coefficient of the bond exterior-product difference. -/
def bondAreaFirstVariation (state direction : State Site)
    (edge : Bond Site) : C3 :=
  difference
    (wedgeFirstVariation state direction edge.source)
    (wedgeFirstVariation state direction edge.target)

/-- Quadratic coefficient of the bond exterior-product difference. -/
def bondAreaSecondVariation (direction : State Site)
    (edge : Bond Site) : C3 :=
  difference
    (wedgeSecondVariation direction edge.source)
    (wedgeSecondVariation direction edge.target)

theorem bond_area_state_line_exact (state direction : State Site)
    (edge : Bond Site) (eps : ℝ) :
    bondAreaDifference (stateLine state direction eps) edge =
      c3QuadraticLine
        (bondAreaDifference state edge)
        (bondAreaFirstVariation state direction edge)
        (bondAreaSecondVariation direction edge) eps := by
  funext component
  simp only [bondAreaDifference, difference,
    wedge_state_line_exact, c3QuadraticLine, c3Add, c3ScaleReal,
    bondAreaFirstVariation, bondAreaSecondVariation]
  ring_nf

/-- Directional derivative of one exterior-area bond energy. -/
def exteriorAreaBondFirstVariation (chi0 : ℝ)
    (state direction : State Site) (edge : Bond Site) : ℝ :=
  edge.weight / chi0^2 *
    c3RealPair (bondAreaDifference state edge)
      (bondAreaFirstVariation state direction edge)

theorem exterior_area_bond_hasDerivAt (chi0 : ℝ)
    (state direction : State Site) (edge : Bond Site) :
    AnalyticHasDerivAt
      (fun eps : ℝ => exteriorAreaBond chi0 (stateLine state direction eps) edge)
      (exteriorAreaBondFirstVariation chi0 state direction edge) 0 := by
  have h := HasDerivAt.const_mul (edge.weight / (2 * chi0^2))
    (density_quadratic_line_hasDerivAt
      (bondAreaDifference state edge)
      (bondAreaFirstVariation state direction edge)
      (bondAreaSecondVariation direction edge))
  convert h using 1
  · funext eps
    unfold exteriorAreaBond
    change edge.weight / (2 * chi0^2) *
      density (bondAreaDifference (stateLine state direction eps) edge) = _
    rw [bond_area_state_line_exact]
  · unfold exteriorAreaBondFirstVariation
    ring

/-- Directional derivative of the onsite potential. -/
def sitePotentialFirstVariation (chi0 : ℝ)
    (state direction : State Site) (site : Site) : ℝ :=
  let rhoPsi := density (state.psi site)
  let rhoChi := density (state.chi site)
  (rhoChi - chi0^2 + rhoPsi) *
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
    ((((hChi'.sub_const (chi0^2)).pow 2).div_const 4).add
      ((hChi'.mul hPsi').div_const 2)).add
      ((hPsi'.pow 2).div_const 4)
  convert h using 1
  · funext eps
    simp [sitePotential, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  · unfold sitePotentialFirstVariation
    dsimp
    simp [stateLine, c3Line]
    ring

/-- Total first variation of the site and exterior-area energies. -/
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

/-- State variation of the Lagrangian at fixed velocity. -/
def lagrangianStateFirstVariation [Fintype Site] [Fintype Edge]
    (chi0 : ℝ) (state direction : State Site)
    (bond : Edge → Bond Site) : ℝ :=
  -potentialFirstVariation chi0 state direction bond

/-- State variation supported in the Ψ field alone. -/
def purePsiDirection (etaPsi : Site → C3) : State Site where
  psi := etaPsi
  chi := fun _ => c3Zero

/-- State variation supported in the χ field alone. -/
def pureChiDirection (etaChi : Site → C3) : State Site where
  psi := fun _ => c3Zero
  chi := etaChi

/-- Scalar force pairing for a test variation of Ψ. -/
def psiEulerLagrangeForce [Fintype Site] [Fintype Edge]
    (chi0 : ℝ) (state : State Site) (bond : Edge → Bond Site)
    (etaPsi : Site → C3) : ℝ :=
  lagrangianStateFirstVariation chi0 state
    (purePsiDirection etaPsi) bond

/-- Scalar force pairing for a test variation of χ. -/
def chiEulerLagrangeForce [Fintype Site] [Fintype Edge]
    (chi0 : ℝ) (state : State Site) (bond : Edge → Bond Site)
    (etaChi : Site → C3) : ℝ :=
  lagrangianStateFirstVariation chi0 state
    (pureChiDirection etaChi) bond

/-- Pair the Ψ momentum with a Ψ test velocity. -/
def psiMomentumPair [Fintype Site]
    (velocity : Velocity Site) (etaPsi : Site → C3) : ℝ :=
  ∑ site, c3RealPair (velocity.psiDot site) (etaPsi site)

/-- Pair the χ momentum with a χ test velocity using its kinetic weight. -/
def chiMomentumPair [Fintype Site]
    (B : ℝ) (velocity : Velocity Site) (etaChi : Site → C3) : ℝ :=
  B * ∑ site, c3RealPair (velocity.chiDot site) (etaChi site)

/-- Affine variation of the two-field velocity. -/
def velocityLine (velocity direction : Velocity Site) (eps : ℝ) :
    Velocity Site where
  psiDot site := c3Line (velocity.psiDot site) (direction.psiDot site) eps
  chiDot site := c3Line (velocity.chiDot site) (direction.chiDot site) eps

/-- Velocity perturbation with only a Ψ component. -/
def purePsiVelocity (etaPsi : Site → C3) : Velocity Site where
  psiDot := etaPsi
  chiDot := fun _ => c3Zero

/-- Velocity perturbation with only a χ component. -/
def pureChiVelocity (etaChi : Site → C3) : Velocity Site where
  psiDot := fun _ => c3Zero
  chiDot := etaChi

theorem density_line_hasDerivAt (u v : C3) :
    AnalyticHasDerivAt (fun eps : ℝ => density (c3Line u v eps))
      (2 * c3RealPair u v) 0 := by
  convert density_quadratic_line_hasDerivAt u v c3Zero using 1
  funext eps
  simp [c3Line, c3QuadraticLine]

/-- Directional derivative of the kinetic energy in velocity space. -/
def kineticVelocityFirstVariation [Fintype Site]
    (B : ℝ) (velocity direction : Velocity Site) : ℝ :=
  psiMomentumPair velocity direction.psiDot +
    chiMomentumPair B velocity direction.chiDot

theorem kinetic_velocity_hasDerivAt [Fintype Site]
    (B : ℝ) (velocity direction : Velocity Site) :
    AnalyticHasDerivAt
      (fun eps : ℝ => kinetic B (velocityLine velocity direction eps))
      (kineticVelocityFirstVariation B velocity direction) 0 := by
  have hPsi := HasDerivAt.fun_sum
    (u := Finset.univ)
    (fun site _ => density_line_hasDerivAt
      (velocity.psiDot site) (direction.psiDot site))
  have hChi := HasDerivAt.fun_sum
    (u := Finset.univ)
    (fun site _ => density_line_hasDerivAt
      (velocity.chiDot site) (direction.chiDot site))
  have h := (hPsi.div_const 2).add
    ((HasDerivAt.const_mul B hChi).div_const 2)
  convert h using 1
  · funext eps
    simp [kinetic, velocityLine]
  · unfold kineticVelocityFirstVariation psiMomentumPair chiMomentumPair
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring


/-- Scale a triplet field by the same real number at every site. -/
def scaleC3Field (a : ℝ) (eta : Site → C3) : Site → C3 :=
  fun site => c3ScaleReal a (eta site)

theorem c3_real_pair_scale_right (a : ℝ) (u v : C3) :
    c3RealPair u (c3ScaleReal a v) = a * c3RealPair u v := by
  simp only [c3RealPair, c3ScaleReal, star_mul', RCLike.star_def, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.conj_re, Complex.ofReal_im, Complex.conj_im,
    mul_neg, zero_mul, neg_zero, sub_zero, Complex.mul_im, add_zero, sub_neg_eq_add,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro component _
  ring

theorem psi_momentum_scale [Fintype Site]
    (a : ℝ) (velocity : Velocity Site) (etaPsi : Site → C3) :
    psiMomentumPair velocity (scaleC3Field a etaPsi) =
      a * psiMomentumPair velocity etaPsi := by
  unfold psiMomentumPair scaleC3Field
  simp_rw [c3_real_pair_scale_right]
  rw [← Finset.mul_sum]

theorem chi_momentum_scale [Fintype Site]
    (B a : ℝ) (velocity : Velocity Site) (etaChi : Site → C3) :
    chiMomentumPair B velocity (scaleC3Field a etaChi) =
      a * chiMomentumPair B velocity etaChi := by
  unfold chiMomentumPair scaleC3Field
  simp_rw [c3_real_pair_scale_right]
  rw [← Finset.mul_sum]
  ring

end
end Stage1Native


/- Source: LeanDirac.Dirac004 -/
namespace Stage1Native

noncomputable section
open BigOperators Complex

/-- Centered second time difference of three consecutive states. -/
def centeredSecondDifference (dt : ℝ)
    (previous current next : State Site) : Velocity Site where
  psiDot := fun site component =>
    (next.psi site component - 2 * current.psi site component +
      previous.psi site component) / (dt^2 : ℂ)
  chiDot := fun site component =>
    (next.chi site component - 2 * current.chi site component +
      previous.chi site component) / (dt^2 : ℂ)

end
end Stage1Native


/- Source: LeanDirac.Dirac004DiscreteAction -/
namespace Stage1Native

noncomputable section
open BigOperators Complex

/-- Two-layer forward difference divided by the timestep. -/
def stateDifferenceVelocity (dt : ℝ) (left right : State Site) : Velocity Site where
  psiDot := fun site component =>
    (right.psi site component - left.psi site component) / (dt : ℂ)
  chiDot := fun site component =>
    (right.chi site component - left.chi site component) / (dt : ℂ)

/-- State perturbation expressed in velocity units by dividing by the timestep. -/
def stateDirectionVelocity (dt : ℝ) (direction : State Site) : Velocity Site where
  psiDot := fun site component => direction.psi site component / (dt : ℂ)
  chiDot := fun site component => direction.chi site component / (dt : ℂ)

theorem difference_velocity_vary_right (dt : ℝ)
    (left right direction : State Site) (eps : ℝ) :
    stateDifferenceVelocity dt left (stateLine right direction eps) =
      velocityLine (stateDifferenceVelocity dt left right)
        (stateDirectionVelocity dt direction) eps := by
  apply congrArg₂ (fun a b => (⟨a, b⟩ : Velocity Site)) <;> funext site component <;>
    simp [stateDifferenceVelocity, stateDirectionVelocity,
      stateLine, c3Line, c3Add, c3ScaleReal] <;> ring

theorem difference_velocity_vary_left (dt : ℝ)
    (left right direction : State Site) (eps : ℝ) :
    stateDifferenceVelocity dt (stateLine left direction eps) right =
      velocityLine (stateDifferenceVelocity dt left right)
        (stateDirectionVelocity (-dt) direction) eps := by
  apply congrArg₂ (fun a b => (⟨a, b⟩ : Velocity Site)) <;> funext site component <;>
    simp [stateDifferenceVelocity, stateDirectionVelocity,
      stateLine, c3Line, c3Add, c3ScaleReal] <;> ring

/-- Single-interval discrete Lagrangian evaluated on its two endpoint states. -/
def discreteLagrangian [Fintype Site] [Fintype Edge]
    (chi0 B dt : ℝ) (left right : State Site)
    (bond : Edge → Bond Site) : ℝ :=
  dt * (kinetic B (stateDifferenceVelocity dt left right) -
    potential chi0 left bond)

/-- Sum of the discrete contributions on two consecutive intervals. -/
def discreteTwoStepAction [Fintype Site] [Fintype Edge]
    (chi0 B dt : ℝ) (previous current next : State Site)
    (bond : Edge → Bond Site) : ℝ :=
  discreteLagrangian chi0 B dt previous current bond +
    discreteLagrangian chi0 B dt current next bond

/-- Directional variation of the action with respect to the middle state. -/
def discreteActionFirstVariation [Fintype Site] [Fintype Edge]
    (chi0 B dt : ℝ) (previous current next direction : State Site)
    (bond : Edge → Bond Site) : ℝ :=
  dt * (kineticVelocityFirstVariation B
        (stateDifferenceVelocity dt previous current)
        (stateDirectionVelocity dt direction) +
      kineticVelocityFirstVariation B
        (stateDifferenceVelocity dt current next)
        (stateDirectionVelocity (-dt) direction) +
      lagrangianStateFirstVariation chi0 current direction bond)

theorem discrete_action_hasDerivAt [Fintype Site] [Fintype Edge]
    (chi0 B dt : ℝ) (previous current next direction : State Site)
    (bond : Edge → Bond Site) :
    AnalyticHasDerivAt
      (fun eps : ℝ => discreteTwoStepAction chi0 B dt previous
        (stateLine current direction eps) next bond)
      (discreteActionFirstVariation chi0 B dt previous current next direction bond) 0 := by
  have hleft := kinetic_velocity_hasDerivAt B
    (stateDifferenceVelocity dt previous current)
    (stateDirectionVelocity dt direction)
  have hright := kinetic_velocity_hasDerivAt B
    (stateDifferenceVelocity dt current next)
    (stateDirectionVelocity (-dt) direction)
  have hpotential := potential_hasDerivAt chi0 current direction bond
  have hnormalized := hleft.add hright |>.sub hpotential
  have hscaled := HasDerivAt.const_mul dt hnormalized
  have hboundary := hasDerivAt_const (𝕜 := ℝ) 0
    (dt * potential chi0 previous bond)
  have h := hscaled.sub hboundary
  convert h using 1
  · funext eps
    simp only [discreteTwoStepAction, discreteLagrangian,
      Pi.add_apply, Pi.sub_apply]
    rw [difference_velocity_vary_right, difference_velocity_vary_left]
    ring
  · simp only [discreteActionFirstVariation, lagrangianStateFirstVariation, sub_zero,
      mul_eq_mul_left_iff]
    left
    trivial

/-- Pointwise sum of two triplet fields. -/
def addC3Field (eta zeta : Site → C3) : Site → C3 :=
  fun site component => eta site component + zeta site component

/-- Add the Ψ and χ velocities componentwise. -/
def addVelocity (velocity other : Velocity Site) : Velocity Site where
  psiDot := addC3Field velocity.psiDot other.psiDot
  chiDot := addC3Field velocity.chiDot other.chiDot

/-- Apply the same real scaling to both velocity fields. -/
def scaleVelocity (a : ℝ) (velocity : Velocity Site) : Velocity Site where
  psiDot := scaleC3Field a velocity.psiDot
  chiDot := scaleC3Field a velocity.chiDot

theorem c3_real_pair_scale_left (a : ℝ) (u v : C3) :
    c3RealPair (c3ScaleReal a u) v = a * c3RealPair u v := by
  simp only [c3RealPair, c3ScaleReal, RCLike.star_def, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, conj_re, mul_im, add_zero, conj_im, mul_neg, sub_neg_eq_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro component _
  ring

theorem c3_real_pair_add_left (u v z : C3) :
    c3RealPair (fun component => u component + v component) z =
      c3RealPair u z + c3RealPair v z := by
  unfold c3RealPair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro component _
  simp
  ring

theorem psi_momentum_velocity_add [Fintype Site]
    (velocity other : Velocity Site) (eta : Site → C3) :
    psiMomentumPair (addVelocity velocity other) eta =
      psiMomentumPair velocity eta + psiMomentumPair other eta := by
  unfold psiMomentumPair addVelocity addC3Field
  simp_rw [c3_real_pair_add_left]
  rw [Finset.sum_add_distrib]

theorem chi_momentum_velocity_add [Fintype Site]
    (B : ℝ) (velocity other : Velocity Site) (eta : Site → C3) :
    chiMomentumPair B (addVelocity velocity other) eta =
      chiMomentumPair B velocity eta + chiMomentumPair B other eta := by
  unfold chiMomentumPair addVelocity addC3Field
  simp_rw [c3_real_pair_add_left]
  rw [Finset.sum_add_distrib]
  ring

theorem psi_momentum_velocity_scale [Fintype Site]
    (a : ℝ) (velocity : Velocity Site) (eta : Site → C3) :
    psiMomentumPair (scaleVelocity a velocity) eta =
      a * psiMomentumPair velocity eta := by
  unfold psiMomentumPair scaleVelocity scaleC3Field
  simp_rw [c3_real_pair_scale_left]
  rw [← Finset.mul_sum]

theorem chi_momentum_velocity_scale [Fintype Site]
    (B a : ℝ) (velocity : Velocity Site) (eta : Site → C3) :
    chiMomentumPair B (scaleVelocity a velocity) eta =
      a * chiMomentumPair B velocity eta := by
  unfold chiMomentumPair scaleVelocity scaleC3Field
  simp_rw [c3_real_pair_scale_left]
  rw [← Finset.mul_sum]
  ring

theorem centered_difference_as_velocity_difference (dt : ℝ)
    (previous current next : State Site) (hdt : dt ≠ 0) :
    centeredSecondDifference dt previous current next =
      scaleVelocity (1 / dt)
        (addVelocity (stateDifferenceVelocity dt current next)
          (scaleVelocity (-1) (stateDifferenceVelocity dt previous current))) := by
  apply congrArg₂ (fun a b => (⟨a, b⟩ : Velocity Site)) <;> funext site component <;>
    simp [scaleVelocity, addVelocity,
      stateDifferenceVelocity, scaleC3Field, addC3Field, c3ScaleReal] <;>
    field_simp [hdt] <;> ring

theorem state_direction_velocity_pure_psi (dt : ℝ) (eta : Site → C3) :
    stateDirectionVelocity dt (purePsiDirection eta) =
      purePsiVelocity (scaleC3Field (1 / dt) eta) := by
  apply congrArg₂ (fun a b => (⟨a, b⟩ : Velocity Site)) <;> funext site component
  · simp [purePsiDirection, scaleC3Field, c3ScaleReal]
    ring
  · simp [purePsiDirection, c3Zero]

theorem state_direction_velocity_pure_chi (dt : ℝ) (eta : Site → C3) :
    stateDirectionVelocity dt (pureChiDirection eta) =
      pureChiVelocity (scaleC3Field (1 / dt) eta) := by
  apply congrArg₂ (fun a b => (⟨a, b⟩ : Velocity Site)) <;> funext site component
  · simp [pureChiDirection, c3Zero]
  · simp [pureChiDirection, scaleC3Field, c3ScaleReal]
    ring

theorem discrete_psi_variation_eq_residual
    [Fintype Site] [Fintype Edge]
    (chi0 B dt : ℝ) (previous current next : State Site)
    (bond : Edge → Bond Site) (hdt : dt ≠ 0) (eta : Site → C3) :
    discreteActionFirstVariation chi0 B dt previous current next
        (purePsiDirection eta) bond =
      dt * (psiEulerLagrangeForce chi0 current bond eta -
        psiMomentumPair (centeredSecondDifference dt previous current next) eta) := by
  unfold discreteActionFirstVariation kineticVelocityFirstVariation
  rw [state_direction_velocity_pure_psi, state_direction_velocity_pure_psi]
  simp only [purePsiVelocity, one_div, chiMomentumPair, c3RealPair, c3Zero, star_zero, mul_zero,
    zero_re, Finset.sum_const_zero, add_zero, inv_neg, mul_eq_mul_left_iff]
  rw [psi_momentum_scale, psi_momentum_scale]
  rw [centered_difference_as_velocity_difference dt previous current next hdt]
  rw [psi_momentum_velocity_scale, psi_momentum_velocity_add,
    psi_momentum_velocity_scale]
  simp [lagrangianStateFirstVariation, psiEulerLagrangeForce]
  field_simp [hdt]; ring_nf; simp

theorem discrete_chi_variation_eq_residual
    [Fintype Site] [Fintype Edge]
    (chi0 B dt : ℝ) (previous current next : State Site)
    (bond : Edge → Bond Site) (hdt : dt ≠ 0) (eta : Site → C3) :
    discreteActionFirstVariation chi0 B dt previous current next
        (pureChiDirection eta) bond =
      dt * (chiEulerLagrangeForce chi0 current bond eta -
        chiMomentumPair B
          (centeredSecondDifference dt previous current next) eta) := by
  unfold discreteActionFirstVariation kineticVelocityFirstVariation
  rw [state_direction_velocity_pure_chi, state_direction_velocity_pure_chi]
  simp only [psiMomentumPair, c3RealPair, pureChiVelocity, one_div, c3Zero, star_zero, mul_zero,
    zero_re, Finset.sum_const_zero, zero_add, inv_neg, mul_eq_mul_left_iff]
  rw [chi_momentum_scale, chi_momentum_scale]
  rw [centered_difference_as_velocity_difference dt previous current next hdt]
  rw [chi_momentum_velocity_scale, chi_momentum_velocity_add,
    chi_momentum_velocity_scale]
  simp [lagrangianStateFirstVariation, chiEulerLagrangeForce]
  field_simp [hdt]; ring_nf; simp

end
end Stage1Native


/- Source: LeanEinstein.ChiSpatialVariation -/
namespace LeanEinstein

noncomputable section
open BigOperators Stage1Native

/-- Unit-normalized χ spatial energy. `C19Edge` enumerates directed bonds. -/
def chiSpatialKineticEnergy [Fintype Site] (g : C19Lattice Site) (c : Site → C3) : ℝ :=
  ∑ e : C19Edge Site, c19Weight e.2/2 *
    density (difference (c e.1) (c (g.neighbor e.1 e.2)))

/-- First variation of the quadratic energy in χ neighbor differences. -/
def chiSpatialKineticVariation [Fintype Site] (g : C19Lattice Site) (c dc : Site → C3) : ℝ :=
  ∑ e : C19Edge Site, let j := g.neighbor e.1 e.2
    c19Weight e.2 * c3RealPair (difference (c e.1) (c j)) (difference (dc e.1) (dc j))

private theorem chi_spatial_difference_line (q v p u : C3) (t : ℝ) :
    difference (c3Line q v t) (c3Line p u t) =
      c3Line (difference q p) (difference v u) t := by
  funext k
  simp [difference, c3Line, c3Add, c3ScaleReal]
  ring

/-- Both endpoints vary, with arbitrary complex directions on all sites. -/
theorem chi_spatial_kinetic_hasDerivAt [Fintype Site] (g : C19Lattice Site) (c dc : Site → C3) :
    HasDerivAt (fun t => chiSpatialKineticEnergy g (fun i => c3Line (c i) (dc i) t))
      (chiSpatialKineticVariation g c dc) 0 := by
  unfold chiSpatialKineticEnergy chiSpatialKineticVariation
  apply HasDerivAt.fun_sum
  intro e _
  dsimp only
  simp_rw [chi_spatial_difference_line]
  convert (density_line_hasDerivAt _ _).const_mul (c19Weight e.2/2) using 1
  ring

end
end LeanEinstein

/- Source: LeanEinstein.FlatClockAction -/
namespace Stage1Native.FlatV37
noncomputable section
open BigOperators

/-- Sixth power of the displacement in squared χ magnitude, with the V3.7 normalization. -/
def radialWell (R y : ℝ) := (y-R^2)^6/(4*R^8)

/-- Weighted C19 sum of squared differences of neighboring χ triplets. -/
def chiSpring [Fintype Site] (g : C19Lattice Site) (c : Site → C3) : ℝ :=
  ∑ e : C19Edge Site, c19Weight e.2/2 * density (difference (c e.1) (c (g.neighbor e.1 e.2)))

/-- V3.7 onsite energy plus exterior-area and χ neighbor-difference energies. -/
def positionEnergy [Fintype Site] (g : C19Lattice Site) (R : ℝ) (q : State Site) :=
  (∑ i, (radialWell R (density (q.chi i))+density (q.chi i)*density (q.psi i)/2
      +density (q.psi i)^2/4)) +
  (∑ e : C19Edge Site, exteriorAreaBond R q (c19Bond g e)) + chiSpring g q.chi

/-- Kinetic energy minus the V3.7 position energy. -/
def action [Fintype Site] (g : C19Lattice Site) (q : State Site) (v : Velocity Site) :=
  kinetic 1 v-positionEnergy g chi0 q

theorem exact_delta [Fintype Site] (g : C19Lattice Site) (R : ℝ) (q : State Site) :
    positionEnergy g R q = c19Potential R q g + chiSpring g q.chi -
      ∑ i, ((density (q.chi i)-R^2)^2/4-radialWell R (density (q.chi i))) := by
  unfold positionEnergy c19Potential potential sitePotential
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]; ring

end
end Stage1Native.FlatV37

/- Source: LeanEinstein.FlatClockFoundation -/
namespace LeanEinstein.FlatClock
noncomputable section
open BigOperators Stage1Native

/-- Change in the state variation due to the χ spatial energy and radial well. -/
def variationDelta [Fintype S] (g : C19Lattice S) (q d : State S) :=
  chiSpatialKineticVariation g q.chi d.chi -
    ∑ i, ((density (q.chi i)-chi0^2)-3*(density (q.chi i)-chi0^2)^5/chi0^8)*
      c3RealPair (q.chi i) (d.chi i)

/-- The exact variation of the promoted finite action. Both fields are
independent and the derivative includes every directed bond endpoint. -/
theorem positionVariation [Fintype S] (g : C19Lattice S) (q d : State S) :
    HasDerivAt (fun t => FlatV37.positionEnergy g chi0 (stateLine q d t))
      (potentialFirstVariation chi0 q d (c19Bond g)+chiSpatialKineticVariation g q.chi d.chi -
        ∑ i, ((density (q.chi i)-chi0^2)-3*(density (q.chi i)-chi0^2)^5/chi0^8)*
          c3RealPair (q.chi i) (d.chi i)) 0 := by
  have dw (i : S) := (density_line_hasDerivAt (q.chi i) (d.chi i)).sub_const (chi0^2)
  have dw2 (i : S) := ((dw i).pow 2).div_const 4
  have dw6 (i : S) := ((dw i).pow 6).div_const (4*chi0^8)
  have delta := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (dw2 i).fun_sub (dw6 i))
  have base := ((potential_hasDerivAt chi0 q d (c19Bond g)).fun_add
    (chi_spatial_kinetic_hasDerivAt g q.chi d.chi)).fun_sub delta
  convert base using 1
  · funext t; rw [FlatV37.exact_delta]; rfl
  · congr 1; apply Finset.sum_congr rfl; intro i _
    simp [c3Line,c3_zero_scale,c3_add_zero_right]; ring
/-- V3.7 action summed over two adjacent time intervals. -/
def twoStepAction [Fintype Site] (g : C19Lattice Site)
    (dt : ℝ) (p q r : State Site) : ℝ :=
  dt*FlatV37.action g p (stateDifferenceVelocity dt p q) +
  dt*FlatV37.action g q (stateDifferenceVelocity dt q r)

/-- Exact variation at an arbitrary middle layer, before imposing either equation of motion. -/
theorem middle_variation [Fintype Site] (g : C19Lattice Site)
    (dt : ℝ) (p q r u : State Site) :
    HasDerivAt (fun t => twoStepAction g dt p (stateLine q u t) r)
      (discreteActionFirstVariation chi0 (1 : ℝ) dt p q r u (c19Bond g) -
       dt * variationDelta g q u) 0 := by
  let B := (1 : ℝ)
  let corr := fun s : State Site => FlatV37.positionEnergy g chi0 s - potential chi0 s (c19Bond g)
  have hd := (positionVariation g q u).sub
    (potential_hasDerivAt chi0 q u (c19Bond g))
  have h := ((discrete_action_hasDerivAt chi0 B dt p q r u (c19Bond g)).sub_const
    (dt*corr p)).sub (hd.const_mul dt)
  convert h using 1
  · funext t
    unfold twoStepAction discreteTwoStepAction discreteLagrangian
    dsimp [B,corr,FlatV37.action]
    ring
  · unfold variationDelta; ring

/-- Stationarity independently against every Ψ and χ test is equivalent to
both centered momentum equations on a finite periodic lattice. -/
theorem centered_equations_iff [Fintype Site] (g : C19Lattice Site)
    (dt : ℝ) (hdt : dt ≠ 0) (p q r : State Site) :
    (∀ e : Site → C3,
      HasDerivAt (fun t => twoStepAction g dt p (stateLine q (purePsiDirection e) t) r) 0 0 ∧
      HasDerivAt (fun t => twoStepAction g dt p (stateLine q (pureChiDirection e) t) r) 0 0) ↔
    ∀ e : Site → C3,
      psiMomentumPair (centeredSecondDifference dt p q r) e =
        psiEulerLagrangeForce chi0 q (c19Bond g) e - variationDelta g q (purePsiDirection e) ∧
      chiMomentumPair (1 : ℝ) (centeredSecondDifference dt p q r) e =
        chiEulerLagrangeForce chi0 q (c19Bond g) e - variationDelta g q (pureChiDirection e) := by
  have hop (e : Site → C3) := middle_variation g dt p q r (purePsiDirection e)
  have hoc (e : Site → C3) := middle_variation g dt p q r (pureChiDirection e)
  simp_rw [discrete_psi_variation_eq_residual _ _ _ _ _ _ _ hdt] at hop
  simp_rw [discrete_chi_variation_eq_residual _ _ _ _ _ _ _ hdt] at hoc
  constructor
  · intro h e
    have hp := (hop e).unique (h e).1
    have hc := (hoc e).unique (h e).2
    constructor <;> apply (mul_left_cancel₀ hdt) <;> linarith only [hp,hc]
  · intro h e
    obtain ⟨hp,hc⟩ := h e
    constructor
    · convert hop e using 1
      rw [hp]
      ring
    · convert hoc e using 1
      rw [hc]
      ring

end
end LeanEinstein.FlatClock
