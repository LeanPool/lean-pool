/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
ba1c66eb7764d62e64ec71a0d7cdf13090886ab1.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.CanonicalAction
public import LeanPool.LatticeDiracDerivation.FinitePeriodicTangent

/-! # First aligned interaction from the full V3.7 position variation -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate
open Stage1Native (c19Bond c3RealPair c3Zero c3Add purePsiDirection)
open BigOperators

/-- Instantaneous real data from collinearly polarized transverse
matter and χ excitations about vacuum orientation e₃. -/
def crossingState (u v : S → ℝ) : State S :=
  ⟨fun i => ![(u i : ℂ), 0, 0], fun i => ![(v i : ℂ), 0, (chi0 : ℂ)]⟩

/-- Real probe supported along the third component. -/
def axisThreeProbe (z : S → ℝ) : S → C3 :=
  fun i => ![0, 0, (z i : ℂ)]

/-- Crossing state with profiles in mutually orthogonal directions. -/
def orthogonalCrossingState (u v : S → ℝ) : State S :=
  ⟨fun i => ![(u i : ℂ), 0, 0], fun i => ![0, (v i : ℂ), (chi0 : ℂ)]⟩

/-- Neighbor value minus the originating site value on a directed bond. -/
def realBondDifference (g : C19Lattice S) (f : S → ℝ) (e : C19Edge S) : ℝ :=
  f (g.neighbor e.1 e.2) - f e.1

/-- Weighted sum of site minus neighbor differences. -/
def realSiteDifference (g : C19Lattice S) (u : S → ℝ) (i : S) : ℝ :=
  ∑ n, c19Weight n * (u i - u (g.neighbor i n))

private theorem aligned_local_pair_zero (u v z : S → ℝ) (i : S) :
    Stage1Native.sitePotentialFirstVariation chi0 (crossingState u v)
      (purePsiDirection (axisThreeProbe z)) i = 0 := by
  simp [Stage1Native.sitePotentialFirstVariation, c3RealPair, purePsiDirection,
    crossingState, axisThreeProbe, c3Zero, Fin.sum_univ_three]

private theorem aligned_delta_zero [Fintype S] (g : C19Lattice S) (u v z : S → ℝ) :
    LeanEinstein.FlatClock.variationDelta g (crossingState u v)
      (purePsiDirection (axisThreeProbe z)) = 0 := by
  simp [LeanEinstein.FlatClock.variationDelta, LeanEinstein.chiSpatialKineticVariation,
    purePsiDirection, c3RealPair, c3Zero, difference]

private theorem aligned_bond_pair (g : C19Lattice S) (u v z : S → ℝ) (e : C19Edge S) :
    Stage1Native.exteriorAreaBondFirstVariation chi0 (crossingState u v)
      (purePsiDirection (axisThreeProbe z)) (c19Bond g e) =
    -(c19Weight e.2 * realBondDifference g u e *
      realBondDifference g (fun i => v i * z i) e) / chi0 := by
  simp [Stage1Native.exteriorAreaBondFirstVariation, Stage1Native.bondAreaDifference,
    Stage1Native.bondAreaFirstVariation, Stage1Native.wedgeFirstVariation,
    crossingState, purePsiDirection, axisThreeProbe, c19Bond, c3RealPair, c3Add,
    c3Zero, difference, wedge, realBondDifference, Fin.sum_univ_three,
    Complex.mul_re, Complex.mul_im]
  have h : chi0 ≠ 0 := by norm_num [chi0]
  field_simp
  ring

/-- The exact canonical aligned force as a weak form. The flat radial well
and χ spring are included through the Stage 1 correction and give zero in
this Ψ test. Both orientations of the exterior bonds remain. -/
theorem aligned_force_bond_form [Fintype S]
    (g : C19Lattice S) (u v z : S → ℝ) :
    Stage1Native.psiEulerLagrangeForce chi0 (crossingState u v) (c19Bond g) (axisThreeProbe z) -
      LeanEinstein.FlatClock.variationDelta g (crossingState u v)
        (purePsiDirection (axisThreeProbe z)) =
    (∑ e : C19Edge S, c19Weight e.2 * realBondDifference g u e *
        realBondDifference g (fun i => v i*z i) e) / chi0 := by
  rw [aligned_delta_zero, sub_zero]
  unfold Stage1Native.psiEulerLagrangeForce Stage1Native.lagrangianStateFirstVariation
    Stage1Native.potentialFirstVariation
  simp only [aligned_local_pair_zero, Finset.sum_const_zero, zero_add, aligned_bond_pair]
  simp only [neg_div, Finset.sum_neg_distrib, neg_neg, Finset.sum_div]

private theorem real_periodic_green {L : ℕ} [NeZero L]
    (u v : PeriodicCubicSite L → ℝ) :
    (∑ e : C19Edge (PeriodicCubicSite L), c19Weight e.2 *
        realBondDifference (periodicC19Geometry L) u e *
        realBondDifference (periodicC19Geometry L) v e) =
      2 * ∑ i, realSiteDifference (periodicC19Geometry L) u i * v i := by
  have h := LeanDirac.periodic_c19_scalar_green_real_identity
    (fun i => (u i : ℂ)) (fun i => (v i : ℂ))
  have hw (n : C19Neighbor) : LeanDirac.c19Weight n = c19Weight n := rfl
  have hn (i : PeriodicCubicSite L) (n : C19Neighbor) :
      LeanDirac.periodicC19Neighbor L i n = periodicC19Neighbor L i n := rfl
  simp [LeanDirac.periodicC19ScalarDifference, LeanDirac.periodicC19ScalarLaplacian,
    Complex.mul_re, Complex.mul_im, hw, hn] at h
  simpa only [realBondDifference, realSiteDifference, periodicC19Geometry,
    mul_assoc] using h

/-- On the periodic lattice, the aligned acceleration is
2 * v * D(u) / χ₀, in weak form against every real site probe. -/
theorem aligned_force_site_form {L : ℕ} [NeZero L]
    (u v z : PeriodicCubicSite L → ℝ) :
    Stage1Native.psiEulerLagrangeForce chi0 (crossingState u v)
        (c19Bond (periodicC19Geometry L)) (axisThreeProbe z) -
      LeanEinstein.FlatClock.variationDelta (periodicC19Geometry L) (crossingState u v)
        (purePsiDirection (axisThreeProbe z)) =
    (2 * ∑ i, realSiteDifference (periodicC19Geometry L) u i * (v i*z i)) / chi0 := by
  rw [aligned_force_bond_form, real_periodic_green]

/-- A single site with nonzero light amplitude and matter curvature has
a nonzero aligned force against a localized probe. -/
theorem aligned_interaction_nonzero {L : ℕ} [NeZero L]
    (u v : PeriodicCubicSite L → ℝ) (x : PeriodicCubicSite L)
    (hv : v x ≠ 0) (hu : realSiteDifference (periodicC19Geometry L) u x ≠ 0) :
    ∃ z : PeriodicCubicSite L → ℝ,
      Stage1Native.psiEulerLagrangeForce chi0 (crossingState u v)
          (c19Bond (periodicC19Geometry L)) (axisThreeProbe z) -
        LeanEinstein.FlatClock.variationDelta (periodicC19Geometry L) (crossingState u v)
          (purePsiDirection (axisThreeProbe z)) ≠ 0 := by
  classical
  refine ⟨fun i => if i = x then 1 else 0, ?_⟩
  rw [aligned_force_site_form]
  simp [mul_ite, hv, hu, chi0]

/-- The canonical centered equations inherit the same interaction
coefficient without freezing the other field or modifying its equation. -/
theorem aligned_centered_interaction {L : ℕ} [NeZero L]
    (dt : ℝ) (hdt : dt ≠ 0) (u v z : PeriodicCubicSite L → ℝ)
    (previous next : State (PeriodicCubicSite L))
    (stationary : ∀ e : PeriodicCubicSite L → C3,
      HasDerivAt (fun t => canonicalTwoStepAction (periodicC19Geometry L) dt previous
        (Stage1Native.stateLine (crossingState u v) (purePsiDirection e) t) next) 0 0 ∧
      HasDerivAt (fun t => canonicalTwoStepAction (periodicC19Geometry L) dt previous
        (Stage1Native.stateLine (crossingState u v)
          (Stage1Native.pureChiDirection e) t) next) 0 0) :
    Stage1Native.psiMomentumPair
      (Stage1Native.centeredSecondDifference dt previous (crossingState u v) next)
      (axisThreeProbe z) =
    (2 * ∑ i, realSiteDifference (periodicC19Geometry L) u i * (v i*z i)) / chi0 := by
  exact (((lorentz_stage1 _ dt hdt previous (crossingState u v) next).mp stationary
    (axisThreeProbe z)).1).trans (aligned_force_site_form u v z)

/-- The orthogonal polarization control kills the aligned canonical force
at that layer, including the χ spring and well variations. -/
theorem orthogonal_aligned_force_zero [Fintype S] (g : C19Lattice S) (u v z : S → ℝ) :
    Stage1Native.psiEulerLagrangeForce chi0 (orthogonalCrossingState u v)
        (c19Bond g) (axisThreeProbe z) -
      LeanEinstein.FlatClock.variationDelta g (orthogonalCrossingState u v)
        (purePsiDirection (axisThreeProbe z)) = 0 := by
  simp [Stage1Native.psiEulerLagrangeForce, Stage1Native.lagrangianStateFirstVariation,
    Stage1Native.potentialFirstVariation, Stage1Native.sitePotentialFirstVariation,
    Stage1Native.exteriorAreaBondFirstVariation, Stage1Native.bondAreaDifference,
    Stage1Native.bondAreaFirstVariation, Stage1Native.wedgeFirstVariation,
    LeanEinstein.FlatClock.variationDelta, LeanEinstein.chiSpatialKineticVariation,
    orthogonalCrossingState, purePsiDirection, axisThreeProbe, c19Bond, c3RealPair, c3Add,
    c3Zero, difference, wedge, Fin.sum_univ_three]

end
end LeanLorentz
