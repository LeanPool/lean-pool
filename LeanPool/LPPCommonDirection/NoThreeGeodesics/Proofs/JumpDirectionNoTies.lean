/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import Mathlib.Tactic
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.JumpCutDirections
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ForwardRandomDirectionNoTies
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits

/-!
# Absence of ties at jump directions

On one event of probability one, neither Busemann branch has a tie at any jump direction. The
proof combines rational cuts with the absence of ties at future-measurable random directions to
prove Lemma 7.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology NNReal LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- Lemma 7.3: neither branch has ties at any jump direction on one full event. -/
theorem no_ties_at_jump_directions
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∀ᵐ ω ∂weightLaw μ,
      ∀ ξ ∈ jumpDirections (fun η => B⁻[P, η] ω) (fun η => B⁺[P, η] ω),
        ∀ (plus : Bool) (x : Lattice), ¬HasTie (branchField P ξ plus ω) x := by
  classical
  have : Nonempty Direction := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Direction
  let D : Set Direction := Set.range q
  have hDcount : D.Countable := Set.countable_range q
  have hDdense : Dense D := hq
  obtain ⟨hCutMeas, E, hEMeas, hEfull, _, hCover⟩ :=
    Proof.jump_cut_directions_spec μ hμ hneg hpos g hShape P D hDcount hDdense
  -- At each site, all sufficiently late cuts are measurable from its future.
  have hNoTieAtAllCuts (x : Lattice) :
      ∀ᵐ ω ∂weightLaw μ, ∀ (y : Lattice) (east : Bool) (q : ℚ),
        antidiagonalLevel x + 2 ≤ antidiagonalLevel y →
        ∀ ξ : Direction,
          closedDirection ξ = jumpCutDirection D y east q ω →
          ∀ plus : Bool, ¬HasTie (branchField P ξ plus ω) x := by
    apply ae_all_iff.mpr
    intro y
    apply ae_all_iff.mpr
    intro east
    apply ae_all_iff.mpr
    intro q
    by_cases hLevel : antidiagonalLevel x + 2 ≤ antidiagonalLevel y
    · have hMeasAtY := hCutMeas y east q
      have hMeasAtX :
          @Measurable WeightEnvironment ClosedDirection
            (futureSigma (antidiagonalLevel x + 2)) inferInstance
            (jumpCutDirection D y east q) :=
        hMeasAtY.mono (futureSigma_antitone hLevel) le_rfl
      exact Proof.no_tie_at_forward_random_direction μ hμ hneg hpos g hShape P x
        (jumpCutDirection D y east q) hMeasAtX |>.mono fun ω hω _ => hω
    · exact Filter.Eventually.of_forall fun ω hNotLevel ξ hξ plus =>
        (hLevel hNotLevel).elim
  -- Countable intersections make the cut-specific conclusions simultaneous.
  have hNoTieAtEverySite :
      ∀ᵐ ω ∂weightLaw μ, ∀ x : Lattice,
        ∀ (y : Lattice) (east : Bool) (q : ℚ),
          antidiagonalLevel x + 2 ≤ antidiagonalLevel y →
          ∀ ξ : Direction,
            closedDirection ξ = jumpCutDirection D y east q ω →
            ∀ plus : Bool, ¬HasTie (branchField P ξ plus ω) x := by
    apply ae_all_iff.mpr
    exact hNoTieAtAllCuts
  -- The jump-cut specification covers each jump above the site cutoff.
  have hEventAE : ∀ᵐ ω ∂weightLaw μ, ω ∈ E :=
    (mem_ae_iff_prob_eq_one hEMeas).2 hEfull
  filter_upwards [hEventAE, hNoTieAtEverySite] with ω hω hNoTie
  intro ξ hξ plus x
  obtain ⟨y, east, q, hLevel, hCut⟩ := hCover ω hω
    (antidiagonalLevel x + 2) ξ hξ
  exact hNoTie x y east q hLevel ξ hCut.symm plus

end LPP.NoThreeGeodesics
