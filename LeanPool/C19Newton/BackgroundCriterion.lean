/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Newton.MaterialCurrent
public import LeanPool.LatticeDiracDerivation.Gauge.Noether
public import LeanPool.LatticeDiracDerivation.Core.Reversal

/-! # BackgroundCriterion -/

@[expose] public section

noncomputable section

namespace LeanNewton

open BigOperators
open LeanDirac

/-!
# A concrete phase-twisted background candidate

This is an exact algebraic screening candidate, not a claimed solution of the
v40.5 equations.  The two-site geometry makes every C19 step cross the two
sites.  The chi field is fixed and real while the psi field differs by a phase
of `I`; consequently the native area current has a definite directed moment.
The theorem below establishes the sign before any dynamical admissibility test.
-/

/-- A finite two-site geometry whose neighbor maps exchange the sites. -/
def twoSiteGeometry : C19Lattice Bool where
  neighbor := fun site _ => !site
  neighbor_reverse := by
    intro site direction
    simp

/-- The real-valued site coordinate separating the two sites. -/
def twoSiteCoordinate : Bool → ℝ := fun site => if site then 1 else 0

/-- An explicit phase-twisted two-site material and regulator configuration. -/
def twoSiteState : State Bool where
  chi := fun _ => basis 0
  psi := fun site => if site then Complex.I • basis 1 else basis 1

/-- The direction used to test the material variation at the first site. -/
def twoSitePsiScaleDirection : State Bool where
  chi := 0
  psi := fun site => if site then c3Zero else basis 1

/-- The coordinate-weighted moment of all directed native bond currents. -/
def directedCurrentMoment (geometry : C19Lattice Bool)
    (state : State Bool) (coordinate : Bool → ℝ) : ℝ :=
  ∑ site, ∑ direction : C19Neighbor,
    (coordinate (geometry.neighbor site direction) - coordinate site) *
      nativeBondCurrent (c19Bond geometry (site, direction)) state

theorem two_site_area_false :
    areaField twoSiteState false = basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSiteState, wedge, basis]

theorem two_site_area_true :
    areaField twoSiteState true = Complex.I • basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSiteState, wedge, basis, smul_eq_mul]

theorem two_site_native_current_false (direction : C19Neighbor) :
    nativeBondCurrent (c19Bond twoSiteGeometry (false, direction)) twoSiteState =
      -(2 * c19Weight direction / chi0 ^ 2) := by
  unfold nativeBondCurrent
  change -(2 * c19Weight direction / chi0 ^ 2) *
      (inner (areaField twoSiteState false)
        (areaField twoSiteState true)).im =
    -(2 * c19Weight direction / chi0 ^ 2)
  rw [two_site_area_false, two_site_area_true]
  simp [LeanDirac.inner, basis]

theorem two_site_native_current_true (direction : C19Neighbor) :
    nativeBondCurrent (c19Bond twoSiteGeometry (true, direction)) twoSiteState =
      2 * c19Weight direction / chi0 ^ 2 := by
  unfold nativeBondCurrent
  change -(2 * c19Weight direction / chi0 ^ 2) *
      (inner (areaField twoSiteState true)
        (areaField twoSiteState false)).im =
    2 * c19Weight direction / chi0 ^ 2
  rw [two_site_area_true, two_site_area_false]
  simp [LeanDirac.inner, basis]

theorem two_site_phase_twist_native_moment :
    directedCurrentMoment twoSiteGeometry twoSiteState twoSiteCoordinate =
      -(96 : ℝ) / 361 := by
  unfold directedCurrentMoment
  change (∑ site : Bool, ∑ direction : C19Neighbor,
    ((if !site then 1 else 0) - (if site then 1 else 0)) *
      nativeBondCurrent (c19Bond twoSiteGeometry (site, direction)) twoSiteState) =
    -(96 : ℝ) / 361
  rw [Fintype.sum_bool]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_sub, neg_mul, one_mul,
    Finset.sum_neg_distrib, Bool.not_false, sub_zero]
  simp_rw [two_site_native_current_false, two_site_native_current_true]
  norm_num [chi0, c19Weight, Fin.sum_univ_succ]

theorem two_site_phase_twist_native_moment_inward :
    directedCurrentMoment twoSiteGeometry twoSiteState twoSiteCoordinate < 0 := by
  rw [two_site_phase_twist_native_moment]
  norm_num

theorem two_site_phase_twist_not_stationary :
    substratePotentialFirstVariation 19 twoSiteState
      twoSitePsiScaleDirection (c19Bond twoSiteGeometry) ≠ 0 := by
  norm_num [substratePotentialFirstVariation, substrateSitePotentialFirstVariation,
    substrateRadialWellFirstVariation, exteriorAreaBondFirstVariation,
    substrateChiSpringBondFirstVariation, bondAreaDifference,
    bondAreaFirstVariation, wedgeFirstVariation, wedgeSecondVariation,
    chiBondDifference, chiBondFirstVariation, c3RealPair, c3Zero,
    twoSiteState, twoSitePsiScaleDirection, twoSiteGeometry, c19Bond,
    c19Weight, stateLine, c3Line, c3Add, c3ScaleReal, difference,
    wedge, basis, density, chi0, Fintype.sum_bool, Fintype.sum_prod_type,
    Fin.sum_univ_succ,
    Complex.normSq]

theorem two_site_phase_twist_v40_5_acceleration_nonzero :
    (LeanGauge.acceleration twoSiteState (c19Bond twoSiteGeometry)).psi false 1 ≠ 0 := by
  intro hzero
  have hreal := congrArg Complex.re hzero
  have hvariation :
      substratePotentialFirstVariation 19 twoSiteState
        twoSitePsiScaleDirection (c19Bond twoSiteGeometry) = 0 := by
    have hdir :
        ({ psi := LeanGauge.probe false 1 1, chi := 0 } : State Bool) =
          twoSitePsiScaleDirection := by
      congr 1
      · funext site component
        cases site <;> fin_cases component <;>
          simp [LeanGauge.probe, c3Zero, basis]
    simpa [LeanGauge.acceleration, LeanGauge.force, hdir] using hreal
  exact two_site_phase_twist_not_stationary hvariation

/-!
The next construction embeds the candidate in a genuinely compatible pair of
centered-update layers.  It is the native turning-point history: the previous
layer is obtained by applying the inverse centered map to the candidate, so no
external force or post-step correction is introduced.
-/

/-- An inverse-prepared previous layer for the native centered update. -/
def twoSiteTurningPrevious (h : ℝ) : State Bool :=
  LeanGauge.advance h (c19Bond twoSiteGeometry) twoSiteState twoSiteState

theorem two_site_turning_step_returns_candidate (h : ℝ) :
    LeanGauge.advance h (c19Bond twoSiteGeometry)
      (twoSiteTurningPrevious h) twoSiteState = twoSiteState := by
  exact LeanGauge.advance_reverse h (c19Bond twoSiteGeometry)
    twoSiteState twoSiteState

theorem two_site_turning_current_moment_persists (h : ℝ) :
    directedCurrentMoment twoSiteGeometry
      (LeanGauge.advance h (c19Bond twoSiteGeometry)
        (twoSiteTurningPrevious h) twoSiteState)
      twoSiteCoordinate = -(96 : ℝ) / 361 := by
  rw [two_site_turning_step_returns_candidate]
  exact two_site_phase_twist_native_moment

/-!
The phase-twisted seed belongs to a one-parameter family.  This separates the
geometric current sign from the particular quarter-turn value and gives the
mode condition needed for a later rotating-background proof.
-/

/-- The family varying the second site’s relative complex phase coefficient. -/
def twoSitePhaseState (z : ℂ) : State Bool where
  chi := fun _ => basis 0
  psi := fun site => if site then z • basis 1 else basis 1

/-!
The smallest enlargement that can represent the observed action response has
four complex scalar coordinates: one Ψ coefficient and one χ coefficient at
each site, with the fixed transverse directions retained only as a symmetry
ansatz.  This is a mode parameterization, not yet a claim that the ansatz is
closed under the update.
-/

/-- A four-complex-scalar parametrization of transverse material and regulator fields. -/
def twoSiteScalarState (a b c d : ℂ) : State Bool where
  chi := fun site => if site then d • basis 0 else c • basis 0
  psi := fun site => if site then b • basis 1 else a • basis 1

theorem two_site_scalar_area_false (a b c d : ℂ) :
    areaField (twoSiteScalarState a b c d) false = (c * a) • basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSiteScalarState, wedge, basis, smul_eq_mul]

theorem two_site_scalar_area_true (a b c d : ℂ) :
    areaField (twoSiteScalarState a b c d) true = (d * b) • basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSiteScalarState, wedge, basis, smul_eq_mul]

theorem two_site_scalar_moment_formula (a b c d : ℂ) :
    directedCurrentMoment twoSiteGeometry (twoSiteScalarState a b c d)
      twoSiteCoordinate =
      -(96 : ℝ) / 361 * (star (c * a) * (d * b)).im := by
  unfold directedCurrentMoment
  change (∑ site : Bool, ∑ direction : C19Neighbor,
    ((if !site then 1 else 0) - (if site then 1 else 0)) *
      nativeBondCurrent (c19Bond twoSiteGeometry (site, direction))
        (twoSiteScalarState a b c d)) = _
  rw [Fintype.sum_bool]
  simp [twoSiteGeometry, two_site_scalar_area_false,
    two_site_scalar_area_true, nativeBondCurrent, c19Bond, LeanDirac.inner,
    basis, chi0, c19Weight, Fin.sum_univ_succ]
  ring

theorem two_site_scalar_moment_inward_of_positive_imag
    (a b c d : ℂ) (hphase : 0 < (star (c * a) * (d * b)).im) :
    directedCurrentMoment twoSiteGeometry (twoSiteScalarState a b c d)
      twoSiteCoordinate < 0 := by
  rw [two_site_scalar_moment_formula]
  nlinarith


theorem two_site_phase_area_false (z : ℂ) :
    areaField (twoSitePhaseState z) false = basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSitePhaseState, wedge, basis]

theorem two_site_phase_area_true (z : ℂ) :
    areaField (twoSitePhaseState z) true = z • basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSitePhaseState, wedge, basis, smul_eq_mul]

theorem two_site_phase_moment_formula (z : ℂ) :
    directedCurrentMoment twoSiteGeometry (twoSitePhaseState z)
      twoSiteCoordinate = -(96 : ℝ) / 361 * z.im := by
  unfold directedCurrentMoment
  change (∑ site : Bool, ∑ direction : C19Neighbor,
    ((if !site then 1 else 0) - (if site then 1 else 0)) *
      nativeBondCurrent (c19Bond twoSiteGeometry (site, direction))
        (twoSitePhaseState z)) = _
  rw [Fintype.sum_bool]
  simp [twoSiteGeometry, two_site_phase_area_false,
    two_site_phase_area_true, nativeBondCurrent, c19Bond, LeanDirac.inner,
    basis, chi0, c19Weight, Fin.sum_univ_succ]
  ring

theorem two_site_phase_moment_inward_of_positive_imag (z : ℂ)
    (hz : 0 < z.im) :
    directedCurrentMoment twoSiteGeometry (twoSitePhaseState z)
      twoSiteCoordinate < 0 := by
  rw [two_site_phase_moment_formula]
  nlinarith

/-!
The fixed-amplitude phase family is not closed by the full centered update at
the simplest release.  With the candidate used above as both committed layers,
the false-site transverse Ψ acceleration is nonzero, while every member of the
phase family has the same false-site Ψ component.  Thus one free v40.5 update
leaves the family; the inward-current sign theorem is a kinematic result, not a
multi-step solution theorem.
-/

theorem two_site_phase_family_not_closed_one_step :
    ∀ z : ℂ,
      LeanGauge.advance 1 (c19Bond twoSiteGeometry) twoSiteState twoSiteState ≠
        twoSitePhaseState z := by
  intro z hEq
  have hcomp := congrArg (fun s : State Bool => s.psi false 1) hEq
  have hcomp' :
      2 * twoSiteState.psi false 1 - twoSiteState.psi false 1 +
          (1 : ℂ)^2 *
            (LeanGauge.acceleration twoSiteState (c19Bond twoSiteGeometry)).psi false 1 =
        (twoSitePhaseState z).psi false 1 := by
    simpa [LeanGauge.advance] using hcomp
  have hcurr : twoSiteState.psi false 1 = (1 : ℂ) := by
    simp [twoSiteState, basis]
  have hnext : (twoSitePhaseState z).psi false 1 = (1 : ℂ) := by
    simp [twoSitePhaseState, basis]
  rw [hcurr, hnext] at hcomp'
  have hzero :
      (LeanGauge.acceleration twoSiteState (c19Bond twoSiteGeometry)).psi false 1 = 0 := by
    have hsub := congrArg (fun w : ℂ => w - 1) hcomp'
    norm_num [sub_eq_add_neg, add_assoc, add_comm] at hsub
    exact hsub
  exact two_site_phase_twist_v40_5_acceleration_nonzero hzero


end LeanNewton

end
