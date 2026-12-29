/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DefaultedPassageLimits
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FixedDirectionData
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PhysicalPassageLimitEvent
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionalTargets
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessMeasurability
import Mathlib.Tactic

/-!
# Busemann functions in a fixed direction

The fixed-direction field has gradient means and measurable versions depending only on forward
weights. On one invariant event it is the passage-difference limit along every sequence directed
into its gradient face. This supports Theorem 3.4 of *Geodesics with a common direction in the
planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics


/-- *Geodesics with a common direction*, Theorem 3.4.

In a fixed direction the Busemann field has gradient means and forward measurable versions.
On one invariant event of full probability it is the passage-difference limit along every
sequence directed into the same gradient face. -/
theorem Proof.fixed_direction_busemann
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) (ξ : Direction) :
    Measurable
      (fun p : WeightEnvironment × Lattice × Lattice =>
        fixedDirectionBusemann P ξ p.1 p.2.1 p.2.2) ∧
      (∀ x y : Lattice,
        Integrable (fun ω => fixedDirectionBusemann P ξ ω x y) (weightLaw μ) ∧
          (∫ ω, fixedDirectionBusemann P ξ ω x y ∂weightLaw μ) =
            (shapeGradient g ξ)
              ((y.1 : ℝ) - (x.1 : ℝ), (y.2 : ℝ) - (x.2 : ℝ))) ∧
      (∀ u x y : Lattice, u ≤ x → u ≤ y →
        @Measurable WeightEnvironment ℝ (forwardWeightSigma u) inferInstance
          (forwardBusemannVersion u ξ x y) ∧
        (forwardBusemannVersion u ξ x y =ᵐ[weightLaw μ]
          fun ω => fixedDirectionBusemann P ξ ω x y)) ∧
      ∃ Ωξ : Set WeightEnvironment,
        MeasurableSet Ωξ ∧ Ωξ ⊆ P.event ∧ weightLaw μ Ωξ = 1 ∧
          (∀ (z : Lattice) (ω : WeightEnvironment),
            shiftEnvironment z ω ∈ Ωξ ↔ ω ∈ Ωξ) ∧
          (∀ ω ∈ Ωξ,
            isAdditive (fixedDirectionBusemann P ξ ω) ∧
              recoversEnvironment ω (fixedDirectionBusemann P ξ ω) ∧
              (∀ x y z : Lattice,
                fixedDirectionBusemann P ξ ω (x + z) (y + z) =
                  fixedDirectionBusemann P ξ (shiftEnvironment z ω) x y) ∧
              (∀ v : ℕ → Lattice, IsFaceDirectedSequence g ξ v →
                ∀ x y : Lattice,
                  Tendsto
                    (fun n => reachablePassageDifference ω x y (v n))
                    atTop (𝓝 (fixedDirectionBusemann P ξ ω x y)))) := by
  classical
  -- Use one fixed-direction event for measurability, means, and passage limits.
  obtain ⟨Ωξ, hΩMeas, hΩSub, hΩFull, hΩInvariant, hΩLimits⟩ :=
    exists_fixed_direction_passage_limit_event μ hμ hneg hpos g hShape P ξ
  -- `eq:app-dirindex` identifies the chosen fixed field with the plus branch.
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Measurable (fun p : WeightEnvironment × Lattice × Lattice =>
      P.plus ξ p.1 p.2.1 p.2.2)
    have hArguments :
        Measurable (fun p : WeightEnvironment × Lattice × Lattice =>
          (ξ, p.1, p.2.1, p.2.2)) :=
      measurable_const.prodMk
        (measurable_fst.prodMk
          (measurable_snd.fst.prodMk measurable_snd.snd))
    have hBranch := measurable_branchField_comp P true
      (fun p : WeightEnvironment × Lattice × Lattice =>
        (ξ, p.1, p.2.1, p.2.2)) hArguments
    simpa [branchField, busemannPlus] using hBranch
  -- Apply the signed-pair mean identity for `eq:mean`.
  · intro x y
    have hPair := fixed_direction_pair_integrable_mean P ξ x y
    refine ⟨hPair.2.2.1, ?_⟩
    simpa only [Int.cast_sub] using hPair.2.2.2
  -- The defaulted forward version is measurable and agrees on the universal limit event.
  · intro u x y hux huy
    have hForward := forwardBusemannVersion_isForwardMeasurable u ξ u x y hux huy
    have hΩAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ Ωξ :=
      (mem_ae_iff_prob_eq_one hΩMeas).2 hΩFull
    have hVersionEq :
        (forwardBusemannVersion u ξ x y) =ᵐ[weightLaw μ]
          (fun ω => fixedDirectionBusemann P ξ ω x y) := by
      filter_upwards [hΩAE] with ω hω
      have hPassage := hΩLimits ω hω (fun n => directionalTarget u ξ n)
        (directionalTarget_is_face_directed_sequence g u ξ) x y
      exact (forwardBusemannVersion_eq_limitOrZero u ξ x y ω).trans
        (limitOrZero_eq_of_tendsto _ _ hPassage)
    exact ⟨hForward, hVersionEq⟩
  -- The invariant event carries both cocycle clauses and every passage limit.
  · refine ⟨Ωξ, hΩMeas, hΩSub, hΩFull, hΩInvariant, ?_⟩
    intro ω hω
    have hPω : ω ∈ P.event := hΩSub hω
    have hCocycle := P.cocycles_on_event ω hPω ξ
    refine ⟨hCocycle.2.2.1, hCocycle.2.2.2, ?_, ?_⟩
    · intro x y z
      exact (P.covariance_on_event ω hPω ξ x y z).2
    · intro v hv x y
      exact hΩLimits ω hω v hv x y

end LPP.NoThreeGeodesics
