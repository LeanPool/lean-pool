/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import Mathlib.Topology.ClusterPt

/-!
# At most two geodesics in each direction

The bound of two geodesics per gradient face also bounds the number in each asymptotic
direction. The two axial directions are included by excluding them from every interior gradient
face. This supports Corollary 4.3 of *Geodesics with a common direction in the planar corner
growth model*.
-/

@[expose] public section

open MeasureTheory Filter Set
open LPPDifferentiability LPPStatements LPP.Busemann
open scoped NNReal Topology LPP.NoThreeGeodesics

namespace LPP.NoThreeGeodesics

/-- *Geodesics with a common direction*, Corollary 4.3.

On Ω₃ every root has at most two semi-infinite geodesics in each asymptotic direction,
including the two axes. Atomlessness is needed to construct the multiplicity event. -/
theorem Proof.at_most_two_geodesics_in_each_direction
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : DifferentiableShape)
    (P : DirectionIndexedBusemannProcess μ g)
    (E₂ : Set WeightEnvironment) (E₃ : MultiplicityEvent P E₂)
    (ω : WeightEnvironment) (hω : ω ∈ E₃.event) :
    ∀ (u : Lattice) (ξ : ClosedDirection),
      HasAtMostTwo (directionDirectedGeodesics ω ξ u) := by
  classical
  -- On this event each face has at most two geodesics, and every nontrivial ray lies in a face.
  rcases E₃.conclusions ω hω with ⟨_, _, hFaceConclusions, hExhaustion⟩
  intro u ξ
  -- Both extremal selections are directed into a gradient face on this event.
  have hFaceOfExtremal (π : ℕ → Lattice)
      (hπ : π ∈ allExtremalGeodesics P ω u) :
      ∃ η : Direction, π ∈ faceDirectedGeodesics ω g η u := by
    rcases hπ with ⟨η, hLeft | hRight⟩
    · refine ⟨η, ?_⟩
      rw [(hFaceConclusions η u).1]
      simp [hLeft]
    · refine ⟨η, ?_⟩
      rw [(hFaceConclusions η u).1]
      simp [hRight]
  by_cases hNorth : ξ.val.1 = 0
  · -- A north-directed limit cannot belong to an interior gradient face.
    have hNorthSecond : (ξ.val.2 : ℝ) = 1 := by
      have hSum := ξ.property
      change (ξ.val.1 : ℝ) + (ξ.val.2 : ℝ) = 1 at hSum
      rw [hNorth] at hSum
      simpa using hSum
    have hNorthPoint : quadrantInclusion ξ.val = (0, 1) := by
      ext <;> simp [quadrantInclusion, hNorth, hNorthSecond]
    have hNoNorthFace (η : Direction) (π : ℕ → Lattice)
        (hπ : π ∈ faceDirectedGeodesics ω g η u)
        (hLimit : Tendsto (normalizedRay π) atTop (𝓝 ((0 : ℝ), 1))) : False := by
      change π ∈ 𝒢[ω,u] ∧
        GeodesicGeometry.IsDirectedInto π (Subtype.val '' 𝒰[g, η]) at hπ
      have hCluster : MapClusterPt ((0 : ℝ), 1) atTop (normalizedRay π) :=
        hLimit.mapClusterPt
      have hImage := hπ.2 _ hCluster
      rcases hImage with ⟨q, hq, hqLimit⟩
      rcases hq with ⟨ζ, hζ, hζq⟩
      have hζLimit : quadrantInclusion ζ.val = ((0 : ℝ), 1) := by
        calc
          quadrantInclusion ζ.val = quadrantInclusion q :=
            congrArg quadrantInclusion hζq
          _ = ((0 : ℝ), 1) := hqLimit
      have hζFirst : ζ.val.1 = 0 := by
        have h := congrArg Prod.fst hζLimit
        change (ζ.val.1 : ℝ) = 0 at h
        exact_mod_cast h
      exact (not_le_of_gt ζ.property.1) (le_of_eq hζFirst)
    have hOneOrTwo :
        HasAtMostTwo (directionDirectedGeodesics ω ξ u) := by
      refine ⟨axisRay u false, axisRay u true, ?_⟩
      intro π hπ
      change π ∈ 𝒢[ω,u] ∧
        Tendsto (normalizedRay π) atTop (𝓝 (quadrantInclusion ξ.val)) at hπ
      rcases hπ with ⟨hOrdinary, hLimit⟩
      rw [hNorthPoint] at hLimit
      have hOrdinaryCases := hExhaustion u
      rw [hOrdinaryCases] at hOrdinary
      rcases hOrdinary with hAxis | hExtremal
      · exact hAxis
      · obtain ⟨η, hFace⟩ := hFaceOfExtremal π hExtremal
        exact (hNoNorthFace η π hFace hLimit).elim
    exact hOneOrTwo
  · by_cases hEast : ξ.val.2 = 0
    · -- An east-directed limit cannot belong to an interior gradient face.
      have hEastFirst : (ξ.val.1 : ℝ) = 1 := by
        have hSum := ξ.property
        change (ξ.val.1 : ℝ) + (ξ.val.2 : ℝ) = 1 at hSum
        rw [hEast] at hSum
        simpa using hSum
      have hEastPoint : quadrantInclusion ξ.val = (1, 0) := by
        ext <;> simp [quadrantInclusion, hEast, hEastFirst]
      have hNoEastFace (η : Direction) (π : ℕ → Lattice)
          (hπ : π ∈ faceDirectedGeodesics ω g η u)
          (hLimit : Tendsto (normalizedRay π) atTop (𝓝 ((1 : ℝ), 0))) : False := by
        change π ∈ 𝒢[ω,u] ∧
          GeodesicGeometry.IsDirectedInto π (Subtype.val '' 𝒰[g, η]) at hπ
        have hCluster : MapClusterPt ((1 : ℝ), 0) atTop (normalizedRay π) :=
          hLimit.mapClusterPt
        have hImage := hπ.2 _ hCluster
        rcases hImage with ⟨q, hq, hqLimit⟩
        rcases hq with ⟨ζ, hζ, hζq⟩
        have hζLimit : quadrantInclusion ζ.val = ((1 : ℝ), 0) := by
          calc
            quadrantInclusion ζ.val = quadrantInclusion q :=
              congrArg quadrantInclusion hζq
            _ = ((1 : ℝ), 0) := hqLimit
        have hζSecond : ζ.val.2 = 0 := by
          have h := congrArg Prod.snd hζLimit
          change (ζ.val.2 : ℝ) = 0 at h
          exact_mod_cast h
        exact (not_le_of_gt ζ.property.2.1) (le_of_eq hζSecond)
      have hOneOrTwo :
          HasAtMostTwo (directionDirectedGeodesics ω ξ u) := by
        refine ⟨axisRay u false, axisRay u true, ?_⟩
        intro π hπ
        change π ∈ 𝒢[ω,u] ∧
          Tendsto (normalizedRay π) atTop (𝓝 (quadrantInclusion ξ.val)) at hπ
        rcases hπ with ⟨hOrdinary, hLimit⟩
        rw [hEastPoint] at hLimit
        have hOrdinaryCases := hExhaustion u
        rw [hOrdinaryCases] at hOrdinary
        rcases hOrdinary with hAxis | hExtremal
        · exact hAxis
        · obtain ⟨η, hFace⟩ := hFaceOfExtremal π hExtremal
          exact (hNoEastFace η π hFace hLimit).elim
      exact hOneOrTwo
    · -- An interior limit is a direction in its own gradient face.
      have hFirstPositive : 0 < ξ.val.1 := by
        apply lt_of_le_of_ne zero_le
        intro hzero
        exact hNorth hzero.symm
      have hSecondPositive : 0 < ξ.val.2 := by
        apply lt_of_le_of_ne zero_le
        intro hzero
        exact hEast hzero.symm
      let ξI : Direction := ⟨ξ.val, ⟨hFirstPositive, hSecondPositive, ξ.property⟩⟩
      have hOwnFace : ξI ∈ 𝒰[g, ξI] := by
        change shapeGradient g ξI = shapeGradient g ξI
        rfl
      rcases hFaceConclusions ξI u with ⟨_, hFaceAtMost⟩
      obtain ⟨π₁, π₂, hFaceSubset⟩ := hFaceAtMost
      have hDirectedIncluded (π : ℕ → Lattice)
          (hπ : π ∈ directionDirectedGeodesics ω ξ u) :
          π ∈ faceDirectedGeodesics ω g ξI u := by
        change π ∈ 𝒢[ω,u] ∧
          Tendsto (normalizedRay π) atTop (𝓝 (quadrantInclusion ξ.val)) at hπ
        rcases hπ with ⟨hOrdinary, hLimit⟩
        refine ⟨hOrdinary, ?_⟩
        intro η hCluster
        obtain ⟨φ, hConverges, hφTop⟩ :=
          MapClusterPt.exists_seq_tendsto hCluster
        have hConvergesToDirection :
            Tendsto (normalizedRay π ∘ φ) atTop
              (𝓝 (quadrantInclusion ξI.val)) := by
          simpa only [ξI] using hLimit.comp hφTop
        have hUnique : η = quadrantInclusion ξI.val :=
          tendsto_nhds_unique hConverges hConvergesToDirection
        rw [hUnique]
        exact ⟨ξI.val, ⟨ξI, hOwnFace, rfl⟩, rfl⟩
      refine ⟨π₁, π₂, ?_⟩
      intro π hπ
      exact hFaceSubset (hDirectedIncluded π hπ)

end LPP.NoThreeGeodesics
