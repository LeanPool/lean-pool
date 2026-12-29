/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIndexedProcess
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionThreshold
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInitialSplit
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionInterfaceLimit
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.CompetitionExceptionalDirections

/-!
# Competition directions and geodesic splits

The competition interface converges to an interior direction whose face is a singleton. At every
root this is the unique initial-split direction, and all directions with multiple geodesics
occur at descendant roots. This supports Remark 4.4 of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- Remark 4.4: every root has its limiting competition direction, singleton face, unique split
direction, and exceptional directions at descendant roots. -/
theorem competition_interface_properties
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val) :
    ∀ᵐ ω ∂weightLaw μ,
      (∀ y : Lattice,
        Tendsto (normalizedCompetitionInterface ω y) atTop
          (𝓝 (quadrantInclusion (competitionDirection ω y).val)) ∧
        𝒰[g, competitionDirection ω y] = {competitionDirection ω y} ∧
        ∀ ξ : Direction, HasInitialSplit ω g ξ y ↔ ξ = competitionDirection ω y) ∧
      (∀ u : Lattice,
        (multipleGeodesicDirections ω g u).Countable ∧
        (multipleGeodesicDirections ω g u).Infinite ∧
        multipleGeodesicDirections ω g u ⊆
          competitionDirection ω '' {z : Lattice | u ≤ z}) := by
  -- Reuse the canonical direction-indexed process constructor.
  have hAbs : HasAbsoluteMomentAbove μ 2 :=
    has_absolute_moment_above_two_of_part_moments μ hneg hpos
  obtain ⟨P⟩ := exists_direction_indexed_busemann_process μ hμ hAbs g hShape
  obtain ⟨E₁, hE₁meas, hE₁full, _, hSplit⟩ :=
    exists_competition_initial_split_event μ hμ hneg hpos g hShape P
  obtain ⟨E₂, hE₂meas, hE₂full, _, hLimit⟩ :=
    exists_competition_interface_limit_event μ hμ hneg hpos g hShape P
  have hE₁ae : ∀ᵐ ω ∂weightLaw μ, ω ∈ E₁ :=
    (mem_ae_iff_prob_eq_one hE₁meas).mpr hE₁full
  have hE₂ae : ∀ᵐ ω ∂weightLaw μ, ω ∈ E₂ :=
    (mem_ae_iff_prob_eq_one hE₂meas).mpr hE₂full
  -- Intersect all rootwise threshold, split, limit, and exceptional-direction events.
  filter_upwards
    [exists_competition_thresholds μ hμ hneg hpos g hShape P, hE₁ae, hE₂ae,
      competition_exceptional_directions μ hμ hneg hpos g hShape] with ω hThresholds hω₁ hω₂
        hExceptional
  obtain ⟨c, hc⟩ := hThresholds
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨hFace, hBelow, hAbove, hMinus, hPlus⟩ := hc y
    have hSplitAtRoot := hSplit ω hω₁ y (c y)
      hFace hBelow hAbove hMinus hPlus
    have hLimitAtRoot := hLimit ω hω₂ y (c y)
      hFace hBelow hAbove hMinus hPlus
    obtain ⟨hTendsto, hDirection⟩ := hLimitAtRoot
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hDirection] using hTendsto
    · simpa only [hDirection] using hFace
    · intro ξ
      simpa only [hDirection] using hSplitAtRoot ξ
  · intro u
    exact hExceptional u

end LPP.NoThreeGeodesics
