/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendriteRetractions
public import LeanPool.TopologyByExample.Theorems.UniformSmallPaths

/-!
# Finite arc hulls and uniform first-point approximation

Joining finitely many points to a fixed root gives a compact connected finite
union of arcs. First-point retractions onto these hulls approximate the identity
uniformly as the chosen finite sets become dense. Adding one new endpoint adds
exactly the arc between that endpoint and its first point on the old hull.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology Metric

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [TopologicalSpace X]

/-- The finite arc hull rooted at a point, including the root for an empty set of endpoints. -/
def finiteArcHull (a : X) (F : Finset X) : Set X := {a} ∪ ⋃ x ∈ F, arcHull a x

/-- The root belongs to every finite arc hull. -/
theorem root_mem_finiteArcHull (a : X) (F : Finset X) : a ∈ finiteArcHull a F := Or.inl rfl

/-- Each chosen endpoint belongs to the finite arc hull. -/
theorem mem_finiteArcHull {a x : X} {F : Finset X} (hx : x ∈ F) :
    x ∈ finiteArcHull a F := Or.inr (mem_iUnion.mpr ⟨x,
      mem_iUnion.mpr ⟨hx, right_mem_arcHull a x⟩⟩)

/-- The finite hull with no chosen endpoints is the root alone. -/
theorem finiteArcHull_empty (a : X) : finiteArcHull a ∅ = {a} := by
  simp [finiteArcHull]

/-- Adding an endpoint adds its arc from the root. -/
theorem finiteArcHull_insert [DecidableEq X] (a b : X) (F : Finset X) :
    finiteArcHull a (insert b F) = arcHull a b ∪ finiteArcHull a F := by
  ext x
  simp only [finiteArcHull, mem_union, mem_singleton_iff, mem_iUnion,
    Finset.mem_insert]
  aesop

/-- Finite arc hulls increase with their endpoint sets. -/
theorem finiteArcHull_mono (a : X) {F G : Finset X} (hFG : F ⊆ G) :
    finiteArcHull a F ⊆ finiteArcHull a G := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion₂.mpr ⟨y, hFG hy, hxy⟩)

variable [T2Space X] [LocallyPathConnectedSpace X] [ArcConnectedSpace X]
variable (hX : NoSimpleClosedCurve X)

include hX in
/-- A finite arc hull is compact. -/
theorem isCompact_finiteArcHull (a : X) (F : Finset X) : IsCompact (finiteArcHull a F) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [finiteArcHull_empty]; exact isCompact_singleton
  | @insert b F _ ih =>
    rw [finiteArcHull_insert]
    exact (isCompact_arcHull hX a b).union ih

include hX in
/-- A finite arc hull is connected. -/
theorem isPreconnected_finiteArcHull (a : X) (F : Finset X) :
    IsPreconnected (finiteArcHull a F) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [finiteArcHull_empty]; exact isPreconnected_singleton
  | @insert b F _ ih =>
    rw [finiteArcHull_insert]
    exact (isPreconnected_arcHull hX a b).union a (left_mem_arcHull a b)
      (root_mem_finiteArcHull a F) ih

include hX in
/-- Adjoining an arc from a target to a new point adds only the final gate arc. -/
theorem arcHull_union_eq_gateArc_union {K : Set X} (hK : IsClosed K) (hne : K.Nonempty)
    (hconn : IsPreconnected K) {a : X} (ha : a ∈ K) (x : X) :
    arcHull a x ∪ K = arcHull (gateMap K hK hne x) x ∪ K := by
  let p := gateMap K hK hne x
  have hpK := (gateMap_isGate hK hne x).1
  have hp : p ∈ arcHull a x := by
    rw [arcHull_comm]
    exact gateMap_mem_arcHull hX hK hne hconn x ha
  apply Subset.antisymm
  · rintro z (hz | hz)
    · rcases arcHull_triangle_subset hX a p x hz with hz | hz
      · exact Or.inr (arcHull_subset hconn ha hpK hz)
      · exact Or.inl hz
    · exact Or.inr hz
  · rintro z (hz | hz)
    · exact Or.inl (arcHull_subset_arcHull hX hp (right_mem_arcHull a x) hz)
    · exact Or.inr hz

/-- The actual retraction onto a rooted finite arc hull. -/
def finiteTreeRetraction (a : X) (F : Finset X) : C(X, finiteArcHull a F) :=
  firstPointRetraction hX _ (isCompact_finiteArcHull hX a F).isClosed
    ⟨a, root_mem_finiteArcHull a F⟩ (isPreconnected_finiteArcHull hX a F)

/-- Finite-tree retractions fix every point of the finite hull. -/
theorem finiteTreeRetraction_apply (a : X) (F : Finset X) (x : finiteArcHull a F) :
    finiteTreeRetraction hX a F x.val = x := firstPointRetraction_apply hX _ _ _ x

/-- Each finite-tree retraction is onto. -/
theorem surjective_finiteTreeRetraction (a : X) (F : Finset X) :
    Function.Surjective (finiteTreeRetraction hX a F) :=
  surjective_firstPointRetraction hX _ _ _

/-- Finite-tree retractions commute when the endpoint sets are nested. -/
theorem finiteTreeRetraction_comp (a : X) {F G : Finset X} (hFG : F ⊆ G) (x : X) :
    finiteTreeRetraction hX a F (finiteTreeRetraction hX a G x).val =
      finiteTreeRetraction hX a F x := by
  apply Subtype.ext
  exact gateMap_comp_of_subset hX (isCompact_finiteArcHull hX a F).isClosed
    ⟨a, root_mem_finiteArcHull a F⟩ (isPreconnected_finiteArcHull hX a F)
    (isCompact_finiteArcHull hX a G).isClosed ⟨a, root_mem_finiteArcHull a G⟩
    (isPreconnected_finiteArcHull hX a G) (finiteArcHull_mono a hFG) x

end DendriteTheory

namespace DendriteTheory

variable {X : Type*} [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
variable [ArcConnectedSpace X] (hX : NoSimpleClosedCurve X)

include hX in
/-- A sufficiently dense target has a uniformly small first-point retraction. -/
theorem exists_small_gate_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (K : Set X) (hK : IsClosed K) (hne : K.Nonempty),
      IsPreconnected K → (∀ x : X, ∃ y ∈ K, dist x y < δ) →
        ∀ x : X, dist (gateMap K hK hne x) x < ε := by
  obtain ⟨δ, hδ, hsmall⟩ := Peano.exists_uniform_small_paths (X := X) hε
  refine ⟨δ, hδ, ?_⟩
  intro K hK hne hconn hdense x
  obtain ⟨y, hy, hxy⟩ := hdense x
  obtain ⟨p, hp⟩ := hsmall x y hxy
  have hsub : arcHull x y ⊆ range p := arcHull_subset
    (isPreconnected_range p.continuous) p.source_mem_range p.target_mem_range
  obtain ⟨t, ht⟩ := hsub (gateMap_mem_arcHull hX hK hne hconn x hy)
  rw [← ht]
  exact hp t

/-- Finite arc hulls admit first-point retractions arbitrarily close to the identity. -/
theorem exists_finiteTreeRetraction_close (a : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, ∀ G : Finset X, F ⊆ G →
      ∀ x : X, dist (finiteTreeRetraction hX a G x).val x < ε := by
  classical
  obtain ⟨δ, hδ, hgate⟩ := exists_small_gate_radius hX hε
  obtain ⟨S, hSf, hSc⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ : IsCompact (univ : Set X)).totallyBounded δ hδ
  refine ⟨hSf.toFinset, ?_⟩
  intro G hFG x
  apply hgate _ (isCompact_finiteArcHull hX a G).isClosed
    ⟨a, root_mem_finiteArcHull a G⟩ (isPreconnected_finiteArcHull hX a G) ?_ x
  intro z
  obtain ⟨y, hyS, hzy⟩ := mem_iUnion₂.mp (hSc (mem_univ z))
  exact ⟨y, mem_finiteArcHull (hFG (hSf.mem_toFinset.mpr hyS)), hzy⟩

end DendriteTheory
end TopologyByExample
