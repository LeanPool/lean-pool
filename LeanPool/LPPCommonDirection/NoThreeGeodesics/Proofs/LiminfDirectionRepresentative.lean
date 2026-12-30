/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
import LeanPool.LPPCommonDirection.Busemann.Geometry.GeodesicCocycleConfinement
import LeanPool.LPPCommonDirection.Busemann.Geometry.OrdinaryGeodesicClusterBounds
import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.SplitWeightMoments
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.FaceCompactness

/-!
# A measurable representative of a geodesic face

The liminf of the normalized first coordinate gives a direction in the face of a nontrivial
directed geodesic. Its measurability is used to prove measurability of the marked events in
Proposition 6.3 of *Geodesics with a common direction in the planar corner growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPPStatements LPP.Busemann
open scoped Topology

namespace LPP.NoThreeGeodesics

private theorem liminfEastCoordinate_mem_face_core
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ω : WeightEnvironment)
    (u : Lattice) (π : ℕ → Lattice) (hπ : π ∈ 𝒢[ω,u])
    (ξ : Direction) (hdir : IsFaceDirected g ξ π) :
    ∃ left right : Direction → Direction, ∃ ζ : Direction,
      (∀ η : Direction, IsCompact (gFace g η)) ∧
      (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1 ∧
      (ζ.val.1 : ℝ) = liminfEastCoordinate π ∧ ζ ∈ 𝒰[g, ξ] := by
  -- The absolute-moment assumption makes each face a compact interval with interior endpoints.
  obtain ⟨left, right, hCompact, hInterval⟩ :=
    gFace_compact_endpoint_maps μ hμ hmoment g hShape
  -- A geodesic is an up-right ray, so its normalized displacement is bounded.
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπ
  obtain ⟨hStart, hRay, _hGeodesic⟩ := hπ
  have hRayBounds := Busemann.ordinary_ray_normalized_cluster_bounds
    u π hStart hRay
  let a : ℕ → ℝ := fun n => ((π n).1 : ℝ) / (n : ℝ)
  let b : ℕ → ℝ := fun n => (((π n).1 - u.1 : ℤ) : ℝ) / (n : ℝ)
  let c : ℕ → ℝ := fun n => (u.1 : ℝ) / (n : ℝ)
  have hRelation (n : ℕ) : a n = b n + c n := by
    dsimp only [a, b, c]
    rw [Int.cast_sub, sub_div]
    ring
  have hRoot : Tendsto c atTop (𝓝 0) := by
    simpa only [c] using tendsto_const_div_atTop_nhds_zero_nat (u.1 : ℝ)
  have hRootBound : ∀ᶠ n : ℕ in atTop, c n ∈ Set.Icc (-1) 1 :=
    hRoot.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  -- The translated coordinate ratios are bounded, so their real liminf is attained.
  have hLower : ∀ᶠ n : ℕ in atTop, (-1 : ℝ) ≤ a n := by
    filter_upwards [hRootBound] with n hn
    rw [hRelation]
    have hb := (hRayBounds.1 n).1
    linarith [hn.1, hb]
  have hUpper : ∀ᶠ n : ℕ in atTop, a n ≤ 2 := by
    filter_upwards [hRootBound] with n hn
    rw [hRelation]
    have hb := (hRayBounds.1 n).2
    linarith [hb, hn.2]
  have hBelow : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) a :=
    isBoundedUnder_of_eventually_ge hLower
  have hAbove : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) a :=
    isBoundedUnder_of_eventually_le hUpper
  have hInfCluster : MapClusterPt (liminf a atTop) atTop a :=
    MapClusterPt.liminf hAbove.isCoboundedUnder_ge hBelow
  obtain ⟨φ, hφ, hConverges⟩ := MapClusterPt.tendsto_subseq hInfCluster
  have hφTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hAConverges : Tendsto (fun k => a (φ k)) atTop
      (𝓝 (liminf a atTop)) := by
    simpa only [Function.comp_def] using hConverges
  have hCConverges : Tendsto (fun k => c (φ k)) atTop (𝓝 0) :=
    hRoot.comp hφTop
  -- Subtracting the vanishing root offset gives a cluster point of the displacement ratio.
  have hBConverges : Tendsto (fun k => b (φ k)) atTop
      (𝓝 (liminf a atTop)) := by
    have hSub := hAConverges.sub hCConverges
    have hEq (k : ℕ) : a (φ k) - c (φ k) = b (φ k) := by
      rw [hRelation]
      ring
    have hRewritten := hSub.congr' (Filter.Eventually.of_forall hEq)
    simpa only [sub_zero] using hRewritten
  have hBCluster : MapClusterPt (liminf a atTop) atTop b :=
    MapClusterPt.of_comp hφTop hBConverges.mapClusterPt
  -- The second coordinate is one minus the first, giving a cluster direction on the unit segment.
  have hNormalizedCluster :=
    Busemann.normalized_ray_cluster_of_horizontal_ratio_cluster
      u π hStart hRay (liminf a atTop) hBCluster
  change GeodesicGeometry.IsDirectedInto π
      (Subtype.val '' 𝒰[g, ξ]) at hdir
  obtain ⟨q, hq, hqEq⟩ := hdir (liminf a atTop, 1 - liminf a atTop)
    hNormalizedCluster
  obtain ⟨ζ, hζ, hζq⟩ := hq
  have hCoordinate : (ζ.val.1 : ℝ) = liminf a atTop := by
    have h := congrArg Prod.fst hqEq
    rw [← hζq] at h
    simpa only [quadrantInclusion, Prod.fst] using h
  have hBounds := (hInterval ξ ζ).mp hζ
  refine ⟨left, right, ζ, hCompact, hBounds.1, hBounds.2, ?_, hζ⟩
  simpa only [a, liminfEastCoordinate] using hCoordinate

/--
A liminf representative and compact face bounds for any directed ordinary ray (Proposition 6.3,
`eq:mark`).
-/
theorem liminfEastCoordinate_mem_face_of_directed
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ) (hmoment : HasAbsoluteMomentAbove μ 2)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ω : WeightEnvironment)
    (u : Lattice) (π : ℕ → Lattice) (hπ : π ∈ 𝒢[ω,u])
    (ξ : Direction) (hdir : IsFaceDirected g ξ π) :
    ∃ left right : Direction → Direction, ∃ ζ : Direction,
      (∀ η : Direction, IsCompact (gFace g η)) ∧
      (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1 ∧
      (ζ.val.1 : ℝ) = liminfEastCoordinate π ∧ ζ ∈ 𝒰[g, ξ] :=
  liminfEastCoordinate_mem_face_core μ hμ hmoment g hShape ω u π hπ ξ hdir

/--
On the process event, the liminf direction of each nontrivial geodesic belongs to its directing
face (Proposition 6.3, `eq:mark`).
-/
theorem liminfEastCoordinate_mem_face_on_event
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : DifferentiableShape) (hμ : NotAPointMass μ)
    (hmoment : HasAbsoluteMomentAbove μ 2)
    (hShape : IsShapeFunction μ g.val)
    (Q : GeodesicBusemannProcess μ g hμ hmoment)
    (ω : WeightEnvironment) (hω : ω ∈ Q.event)
    (u : Lattice) (π : ℕ → Lattice) (hπ : π ∈ 𝒢[ω,u])
    (hNontrivial : IsNontrivialRay π) :
    ∃ ξ : Direction, ∃ left right : Direction → Direction, ∃ ζ : Direction,
      IsFaceDirected g ξ π ∧
      (∀ η : Direction, IsCompact (gFace g η)) ∧
      (left ξ).val.1 ≤ ζ.val.1 ∧ ζ.val.1 ≤ (right ξ).val.1 ∧
      (ζ.val.1 : ℝ) = liminfEastCoordinate π ∧ ζ ∈ 𝒰[g, ξ] := by
  -- Every nontrivial ray is face-directed on the given process event.
  obtain ⟨ξ, hdir⟩ := Q.nontrivial_directed ω hω u π hπ hNontrivial
  obtain ⟨left, right, ζ, hCompact, hLower, hUpper, hCoordinate, hFace⟩ :=
    liminfEastCoordinate_mem_face_of_directed μ hμ hmoment g hShape
      ω u π hπ ξ hdir
  exact ⟨ξ, left, right, ζ, hdir, hCompact, hLower, hUpper,
    hCoordinate, hFace⟩

/--
The real liminf coordinate used in the measurability argument of Proposition 6.3 is measurable
for any measurable ray selection.
-/
theorem Proof.measurable_liminfEastCoordinate
    {α : Type*} [MeasurableSpace α]
    (π : α → (ℕ → Lattice)) (hπ : Measurable π) :
    Measurable (fun a => liminfEastCoordinate (π a)) := by
  change Measurable (fun a => liminf
    (fun n : ℕ => ((π a n).1 : ℝ) / (n : ℝ)) atTop)
  apply Measurable.liminf
  intro n
  have hCoordinate : Measurable (fun a => ((π a n).1 : ℝ)) := by
    have hEval : Measurable (fun a => π a n) :=
      (measurable_pi_apply n).comp hπ
    fun_prop
  exact hCoordinate.div_const (n : ℝ)

/--
The representative direction in the measurability proof of Proposition 6.3 belongs to the same
face as the original face-directed ordinary ray.
-/
theorem Proof.liminfEastCoordinate_mem_face
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : NotAPointMass μ)
    (hneg : HasNegativePartMomentAbove μ 2)
    (hpos : HasPositivePartMomentAbove μ 4)
    (g : DifferentiableShape) (hShape : IsShapeFunction μ g.val)
    (ω : WeightEnvironment) (u : Lattice) (π : ℕ → Lattice)
    (ξ : Direction) (hπ : π ∈ 𝒢[ω,u])
    (hdir : IsFaceDirected g ξ π) :
    ∃ ζ : Direction,
      (ζ.val.1 : ℝ) = liminfEastCoordinate π ∧ ζ ∈ 𝒰[g, ξ] := by
  -- The positive- and negative-part moments imply the absolute moment needed for compact faces.
  have hmoment : HasAbsoluteMomentAbove μ 2 :=
    has_absolute_moment_above_two_of_part_moments μ hneg hpos
  obtain ⟨_left, _right, ζ, _hCompact, _hLower, _hUpper, hCoordinate, hFace⟩ :=
    liminfEastCoordinate_mem_face_of_directed μ hμ hmoment g hShape
      ω u π hπ ξ hdir
  exact ⟨ζ, hCoordinate, hFace⟩

end LPP.NoThreeGeodesics
