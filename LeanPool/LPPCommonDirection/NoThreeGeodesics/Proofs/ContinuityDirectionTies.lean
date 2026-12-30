/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionDirectionMeasurability
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SelectedRayGeometry
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.SignedCocyclePaths
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionThreshold
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInitialSplit
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInterfaceLimit
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ForwardRandomDirectionNoTies
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.SignedPathSteps

/-!
# Ties at continuity directions

At a continuity direction, two ties cannot lie on different antidiagonals. The competition
direction at the later tie is measurable from future weights, so the no-tie result excludes a
tie below it. This supports Proposition 7.4(a) of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open LPP.GeodesicGeometry
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

private theorem competitionDirection_closed_future_measurable
    (x y : Lattice) (hxy : antidiagonalLevel x < antidiagonalLevel y) :
    @Measurable WeightEnvironment ClosedDirection
      (futureSigma (antidiagonalLevel x + 2)) inferInstance
      (fun ω => closedDirection (competitionDirection ω y)) := by
  have hLevels : antidiagonalLevel x + 2 ≤ antidiagonalLevel y + 1 := by omega
  have hCompetition : @Measurable WeightEnvironment Direction
      (futureSigma (antidiagonalLevel x + 2)) inferInstance
      (fun ω => competitionDirection ω y) := by
    have hFuture := futureSigma_antitone hLevels
    exact (Proof.competition_direction_forward_measurable y).mono hFuture le_rfl
  have hClosed : Measurable (fun ξ : Direction => closedDirection ξ) := by
    fun_prop [closedDirection]
  exact hClosed.comp hCompetition

/-- Proposition 7.4(a): all ties at continuity directions share one antidiagonal level. -/
theorem continuity_direction_ties_on_one_level
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2) (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∀ᵐ ω ∂weightLaw μ, ∀ ξ : Direction,
      ξ ∉ jumpDirections (fun η => P.minus η ω) (fun η => P.plus η ω) →
      ∀ x y : Lattice, HasTie (P.minus ξ ω) x → HasTie (P.minus ξ ω) y →
      antidiagonalLevel x = antidiagonalLevel y := by
  obtain ⟨E_split, hSplitMeas, hSplitFull, _hSplitSubset, hSplit⟩ :=
    exists_competition_initial_split_event μ hμ hneg hpos g hShape P
  obtain ⟨E_limit, hLimitMeas, hLimitFull, _hLimitSubset, hLimit⟩ :=
    exists_competition_interface_limit_event μ hμ hneg hpos g hShape P
  obtain ⟨E_selected, hSelectedMeas, hSelectedFull, _hSelectedShift,
      _hSelectedSubset, hSelected⟩ :=
    exists_selected_ray_geometry_event μ hμ
      (has_absolute_moment_above_two_of_part_moments μ hneg hpos)
      g hShape P
  have hSplitAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ E_split :=
    (mem_ae_iff_prob_eq_one hSplitMeas).2 hSplitFull
  have hLimitAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ E_limit :=
    (mem_ae_iff_prob_eq_one hLimitMeas).2 hLimitFull
  have hSelectedAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ E_selected :=
    (mem_ae_iff_prob_eq_one hSelectedMeas).2 hSelectedFull
  -- The interface direction at a later root is measurable above the earlier cutoff.
  have hNoLowerTie : ∀ᵐ ω ∂weightLaw μ,
      ∀ x y : Lattice, antidiagonalLevel x < antidiagonalLevel y →
        ∀ ξ : Direction,
          closedDirection ξ = closedDirection (competitionDirection ω y) →
            ∀ plus : Bool, ¬HasTie (branchField P ξ plus ω) x := by
    apply ae_all_iff.mpr
    intro x
    apply ae_all_iff.mpr
    intro y
    by_cases hxy : antidiagonalLevel x < antidiagonalLevel y
    · have hNoTie := Proof.no_tie_at_forward_random_direction μ hμ hneg hpos g hShape P x
        (fun ω => closedDirection (competitionDirection ω y))
        (competitionDirection_closed_future_measurable x y hxy)
      exact hNoTie.mono fun ω hω _ => hω
    · exact Filter.Eventually.of_forall fun ω hlt => (hxy hlt).elim
  filter_upwards [hNoLowerTie, exists_competition_thresholds μ hμ hneg hpos g hShape P,
      hSplitAE, hLimitAE, hSelectedAE]
      with ω hNoLowerTie hThresholds hωSplit hωLimit hωSelected
  intro ξ hξContinuous x y hTieX hTieY
  -- First rule out a tie strictly below another tie.
  have hLowerContradiction {x y : Lattice}
      (hxy : antidiagonalLevel x < antidiagonalLevel y)
      (hTieX : HasTie (P.minus ξ ω) x)
      (hTieY : HasTie (P.minus ξ ω) y) : False := by
    -- The split characterization identifies the direction at the later tie.
    obtain ⟨c, hThresholds⟩ := hThresholds
    rcases hThresholds y with
      ⟨hFace, hSignLeft, hSignRight, hMinusSign, hPlusSign⟩
    have hSplitAtY := hSplit ω hωSplit y (c y)
      hFace hSignLeft hSignRight hMinusSign hPlusSign
    have hLimitAtY := hLimit ω hωLimit y (c y)
      hFace hSignLeft hSignRight hMinusSign hPlusSign
    have hCompetitionDirection : competitionDirection ω y = c y := hLimitAtY.2
    have hFieldEquality : P.minus ξ ω = P.plus ξ ω := by
      change ¬ P.minus ξ ω ≠ P.plus ξ ω at hξContinuous
      by_contra hNe
      exact hξContinuous hNe
    let γNorth := selectedCocycleGeodesic (branchField P ξ false ω) false y
    let γEast := selectedCocycleGeodesic (branchField P ξ true ω) true y
    rcases hSelected ω hωSelected ξ y with
      ⟨⟨hNorthGeodesic, hNorthDirected⟩,
        ⟨hEastGeodesic, hEastDirected⟩, _hAllFieldGeodesics⟩
    have hNorthMem : γNorth ∈ faceDirectedGeodesics ω g ξ y :=
      ⟨hNorthGeodesic, hNorthDirected⟩
    have hEastMem : γEast ∈ faceDirectedGeodesics ω g ξ y :=
      ⟨hEastGeodesic, hEastDirected⟩
    -- At a continuity direction the two selected tie rules give opposite first steps.
    have hLaws := P.cocycles_on_event ω (
      show ω ∈ P.event from _hSelectedSubset hωSelected) ξ
    have hDiagonal : diagonalIncrement (P.minus ξ ω) y = 0 := by
      rw [diagonalIncrement_eq_north_sub_east _ hLaws.1]
      exact sub_eq_zero.mpr hTieY.symm
    have hNorthField : branchField P ξ false ω = P.minus ξ ω := rfl
    have hEastField : branchField P ξ true ω = P.minus ξ ω := hFieldEquality.symm
    have hNorthStep : γNorth 1 = y + e₂ := by
      change selectedCocycleGeodesic (branchField P ξ false ω) false y 1 = _
      rw [hNorthField]
      exact signedCocyclePath_north_of_diagonal_nonpos _ hLaws.1 y hDiagonal.le
    have hEastStep : γEast 1 = y + e₁ := by
      change selectedCocycleGeodesic (branchField P ξ true ω) true y 1 = _
      rw [hEastField]
      exact signedCocyclePath_east_of_diagonal_nonneg _ hLaws.1 y hDiagonal.ge
    have hInitialSplit : HasInitialSplit ω g ξ y :=
      ⟨γEast, hEastMem, γNorth, hNorthMem, hEastStep, hNorthStep⟩
    have hDirectionEq : ξ = c y := (hSplitAtY ξ).mp hInitialSplit
    have hCompetitionEq : closedDirection ξ =
        closedDirection (competitionDirection ω y) := by
      rw [hDirectionEq, hCompetitionDirection]
    have hNoTieAtX := hNoLowerTie x y hxy ξ hCompetitionEq false
    exact hNoTieAtX (by simpa [branchField] using hTieX)
  -- Apply the lower-tie exclusion in the appropriate order of the two levels.
  by_cases hxy : antidiagonalLevel x ≤ antidiagonalLevel y
  · by_cases hlevel : antidiagonalLevel x = antidiagonalLevel y
    · exact hlevel
    · exact (hLowerContradiction (lt_of_le_of_ne hxy hlevel) hTieX hTieY).elim
  · have hyx : antidiagonalLevel y < antidiagonalLevel x := by omega
    exact (hLowerContradiction hyx hTieY hTieX).elim

end LPP.NoThreeGeodesics
