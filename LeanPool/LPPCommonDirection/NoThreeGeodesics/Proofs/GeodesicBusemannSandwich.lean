/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBarrierBounds
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.ProcessDirectionalLimits
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DirectionIntervals
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.RecoveryRecursionLocal
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.GeodesicBusemannVersions
import LeanPool.LPPCommonDirection.GeodesicGeometry.Geometry.DenseDirectionSequences

/-!
# Bounds for the Busemann function of a ray

On one event of probability one, the Busemann function A_π of each face-directed geodesic lies
between the two process branches. When those branches agree, either branch calibrates the ray,
as in Theorem 3.5(g) of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/--
Theorem 3.5(g), `eq:Api`, `eq:sandwich`: on one measurable subset of the process event with
probability one, the passage-limit field of every face-directed geodesic lies between the two
branches. The directions and rays may depend on the environment.
-/
theorem exists_geodesic_busemann_sandwich
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    ∃ E : Set WeightEnvironment,
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      E ⊆ P.event ∧
      E ⊆ geodesicBusemannEvent μ hμ
        (has_absolute_moment_above_two_of_part_moments μ hneg hpos) ∧
      ∀ ω ∈ E,
        ∀ (ξ : Direction) (u : Lattice) (π : ℕ → Lattice),
          π ∈ 𝒢[ω,u] → IsFaceDirectedRay g ξ π →
          π ∈ geodesicBusemannDomain ω ∧
          cocycleSoutheastLE (P.minus ξ ω) (geodesicBusemannVersion ω π) ∧
          cocycleSoutheastLE (geodesicBusemannVersion ω π) (P.plus ξ ω) := by
  classical
  have hMoment := has_absolute_moment_above_two_of_part_moments μ hneg hpos
  -- Choose the dense family before fixing the environment or the target face.
  have : Nonempty Direction := ⟨⟨(1 / 2, 1 / 2), by norm_num⟩⟩
  obtain ⟨q, hDense⟩ := TopologicalSpace.exists_dense_seq Direction
  obtain ⟨faceLeft, faceRight, Ebarrier, hFace, _hDisjoint, _hSeparation,
      hBarrierMeas, hBarrierFull, hBarrierP, hBarrierA, hBarrier⟩ :=
    exists_geodesic_busemann_barrier_bounds μ hμ hneg hpos g hShape P q
  obtain ⟨Elimit, faceLeft', faceRight', hLimitMeas, hLimitFull, _hLimitP,
      hLimitFace, hLimits⟩ :=
    exists_process_directional_limits μ hμ hneg hpos g hShape P
  -- The two face definitions have the same endpoints.
  have hEndpoints (ξ : Direction) := interval_bounds_eq_of_same_set
    (gFace g ξ) (faceLeft ξ) (faceRight ξ) (faceLeft' ξ) (faceRight' ξ)
    (fun η => by rw [(hFace ξ).2.1]; rfl)
    (fun η => by rw [(hLimitFace ξ).1]; rfl) ⟨ξ, rfl⟩
  let E : Set WeightEnvironment := Ebarrier ∩ Elimit
  have hMeas : MeasurableSet E := hBarrierMeas.inter hLimitMeas
  have hBarrierAE : ∀ᵐ ω : WeightEnvironment ∂weightLaw μ, ω ∈ Ebarrier :=
    (mem_ae_iff_prob_eq_one hBarrierMeas).2 hBarrierFull
  have hFull : weightLaw μ E = 1 :=
    (Measure.measure_inter_eq_of_ae hBarrierAE).trans hLimitFull
  refine ⟨E, hMeas, hFull, (fun _ hω => hBarrierP hω.1),
    (fun _ hω => hBarrierA hω.1), ?_⟩
  intro ω hω ξ u π hπ hDirected
  -- Use the separate A_π event and interior coordinate escape for this same ray.
  have hGeometry : GeodesicGeometry.IsSemiInfiniteGeodesic ω u π := hπ
  have hEscape := faceDirectedRay_coordinates_tendsto μ hμ hMoment g hShape
    ξ u π hGeometry.1 hGeometry.2.1 hDirected
  have hDomain : π ∈ geodesicBusemannDomain ω := by
    refine ⟨?_, hEscape.1, hEscape.2⟩
    change GeodesicGeometry.IsSemiInfiniteGeodesic ω (π 0) π
    rw [hGeometry.1]
    exact hGeometry
  -- Dense directions strictly outside an endpoint have wholly exterior faces.
  obtain ⟨iLeft, hLeftSide, hLeftTendsto⟩ :=
    GeodesicGeometry.exists_dense_directions_from_left q hDense (faceLeft' ξ)
  obtain ⟨iRight, hRightSide, hRightTendsto⟩ :=
    GeodesicGeometry.exists_dense_directions_from_right q hDense (faceRight' ξ)
  have hLeftWithin : Tendsto (fun n => q (iLeft n)) atTop
      (𝓝[{ζ : Direction | ζ.val.1 < (faceLeft' ξ).val.1}] (faceLeft' ξ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hLeftTendsto, .of_forall hLeftSide⟩
  have hRightWithin : Tendsto (fun n => q (iRight n)) atTop
      (𝓝[{ζ : Direction | (faceRight' ξ).val.1 < ζ.val.1}] (faceRight' ξ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hRightTendsto, .of_forall hRightSide⟩
  have hLowerBarrier (n : ℕ) : cocycleSoutheastLE
      (P.plus (q (iLeft n)) ω) (geodesicBusemannVersion ω π) := by
    apply (hBarrier ω hω.1 (iLeft n) ξ u π hπ hDirected).1
    apply (exterior_face_separation g faceLeft faceRight
      (fun ζ => (hFace ζ).2.1) (fun ζ => (hFace ζ).2.2) ξ (q (iLeft n))).1
    rw [(hEndpoints ξ).1]
    exact hLeftSide n
  have hUpperBarrier (n : ℕ) : cocycleSoutheastLE
      (geodesicBusemannVersion ω π) (P.plus (q (iRight n)) ω) := by
    apply (hBarrier ω hω.1 (iRight n) ξ u π hπ hDirected).2
    apply (exterior_face_separation g faceLeft faceRight
      (fun ζ => (hFace ζ).2.1) (fun ζ => (hFace ζ).2.2) ξ (q (iRight n))).2
    rw [(hEndpoints ξ).2]
    exact hRightSide n
  -- Pass each outgoing-edge inequality to the process's sided limit.
  have hLeftLimit (x y : Lattice) : Tendsto
      (fun n => P.plus (q (iLeft n)) ω x y) atTop (𝓝 (P.minus ξ ω x y)) := by
    have h := hLimits ω hω.2 ξ true x y
    rw [h.2.2.2] at h
    exact h.2.2.1.comp hLeftWithin
  have hRightLimit (x y : Lattice) : Tendsto
      (fun n => P.plus (q (iRight n)) ω x y) atTop (𝓝 (P.plus ξ ω x y)) := by
    have h := hLimits ω hω.2 ξ true x y
    rw [h.2.1] at h
    exact h.1.comp hRightWithin
  have hLower : cocycleSoutheastLE (P.minus ξ ω)
      (geodesicBusemannVersion ω π) := by
    intro x
    exact ⟨ge_of_tendsto' (hLeftLimit x (x + (1, 0)))
        (fun n => (hLowerBarrier n x).1),
      le_of_tendsto' (hLeftLimit x (x + (0, 1)))
        (fun n => (hLowerBarrier n x).2)⟩
  have hUpper : cocycleSoutheastLE (geodesicBusemannVersion ω π)
      (P.plus ξ ω) := by
    intro x
    exact ⟨le_of_tendsto' (hRightLimit x (x + (1, 0)))
        (fun n => (hUpperBarrier n x).1),
      ge_of_tendsto' (hRightLimit x (x + (0, 1)))
        (fun n => (hUpperBarrier n x).2)⟩
  exact ⟨hDomain, hLower, hUpper⟩

/--
Theorem 3.5(g), `eq:Api`, `eq:sandwich`: the measurable passage-limit field equals A_π for every
face-directed geodesic on one common event of probability one. This additive field recovers the
weights, calibrates the ray, and lies between the two process branches. When the branches agree,
either branch calibrates the ray. The directions and rays may depend on the environment.
-/
theorem exists_geodesic_busemann_sandwich_and_calibration
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (P : DirectionIndexedBusemannProcess μ g) :
    let hAbs : HasAbsoluteMomentAbove μ 2 :=
      has_absolute_moment_above_two_of_part_moments μ hneg hpos
    ∃ (E : Set WeightEnvironment) (intoP : E ⊆ P.event)
      (intoA : E ⊆ geodesicBusemannEvent μ hμ hAbs),
      MeasurableSet E ∧ weightLaw μ E = 1 ∧
      ∀ (ω : WeightEnvironment) (hω : ω ∈ E),
        ∀ (ξ : Direction) (u : Lattice) (π : ℕ → Lattice),
          π ∈ 𝒢[ω,u] → IsFaceDirectedRay g ξ π →
          ∃ hπA : π ∈ geodesicBusemannDomain ω,
            let ωA : GeodesicBusemannEnvironment μ hμ hAbs := ⟨ω, intoA hω⟩
            let πA : GeodesicBusemannRay ω := ⟨π, hπA⟩
            geodesicBusemannVersion ω π = A[ωA, πA] ∧
            IsGeodesicBusemann ω π A[ωA, πA] ∧
            cocycleSoutheastLE (P.minus ξ ω) A[ωA, πA] ∧
            cocycleSoutheastLE A[ωA, πA] (P.plus ξ ω) ∧
            (P.minus ξ ω = P.plus ξ ω →
              ∀ plus : Bool, IsBusemannGeodesic ω
                (recoveringBusemannBranch P ξ plus ⟨ω, intoP hω⟩) u π) := by
  -- Use the branch bounds and coordinate escape for the same ray on the common event.
  obtain ⟨E, hMeas, hFull, intoP, intoA, hSandwich⟩ :=
    exists_geodesic_busemann_sandwich μ hμ hneg hpos g hShape P
  refine ⟨E, intoP, intoA, hMeas, hFull, ?_⟩
  intro ω hω ξ u π hπ hDirected
  obtain ⟨hDomain, hLower, hUpper⟩ := hSandwich ω hω ξ u π hπ hDirected
  have hMoment := has_absolute_moment_above_two_of_part_moments μ hneg hpos
  let ωA : GeodesicBusemannEnvironment μ hμ hMoment := ⟨ω, intoA hω⟩
  let πA : GeodesicBusemannRay ω := ⟨π, hDomain⟩
  -- The measurable field in the sandwich equals A_π.
  have hVersion : geodesicBusemannVersion ω π = A[ωA, πA] :=
    Proof.geodesicBusemannVersion_eq μ hμ hMoment ωA πA
  have hApi : IsGeodesicBusemann ω π A[ωA, πA] :=
    (Proof.geodesicBusemann_characterization μ hμ hMoment ωA πA).1
  have hLowerA : cocycleSoutheastLE (P.minus ξ ω) A[ωA, πA] := by
    rw [← hVersion]
    exact hLower
  have hUpperA : cocycleSoutheastLE A[ωA, πA] (P.plus ξ ω) := by
    rw [← hVersion]
    exact hUpper
  refine ⟨hDomain, hVersion, hApi, hLowerA, hUpperA, ?_⟩
  intro hBranches_eq plusBranch
  have hGeometry : GeodesicGeometry.IsSemiInfiniteGeodesic ω u π := hπ
  have hUpperMinus : cocycleSoutheastLE A[ωA, πA] (P.minus ξ ω) := by
    rw [hBranches_eq]
    exact hUpperA
  -- The sandwich first identifies the entire additive field (Theorem 3.5(g)).
  have hAπ_eq_minus : A[ωA, πA] = P.minus ξ ω := by
    apply additiveField_eq_of_edges_eq _ _ hApi.2.1
      (P.cocycles_on_event ω (intoP hω) ξ).1
    intro x east
    cases east with
    | false => exact le_antisymm (hUpperMinus x).2 (hLowerA x).2
    | true => exact le_antisymm (hLowerA x).1 (hUpperMinus x).1
  have hAπ_eq_plus : A[ωA, πA] = P.plus ξ ω := hAπ_eq_minus.trans hBranches_eq
  -- Calibration is then inherited from the same A_π, for either branch.
  refine ⟨hGeometry.1, hGeometry.2.1, ?_⟩
  cases plusBranch with
  | false =>
      change CalibratesRay ω (P.minus ξ ω) π
      rw [← hAπ_eq_minus]
      exact hApi.2.2.2
  | true =>
      change CalibratesRay ω (P.plus ξ ω) π
      rw [← hAπ_eq_plus]
      exact hApi.2.2.2

end LPP.NoThreeGeodesics
