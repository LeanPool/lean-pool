/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.IndecomposableInverseLimits
/-!
# Restricting inverse systems and hereditary unicoherence

Compatible coordinate subsets give a genuine restricted inverse system.
Its inclusion identifies the limit with the coordinate conditions. In
particular, intersections of compact subsets are represented using the
intersections of all their coordinate images.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set

namespace TopologyByExample

/-- Intersections of compact connected subsets are connected. -/
def HereditarilyUnicoherentSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsCompact A → IsPreconnected A → IsCompact B → IsPreconnected B →
    IsPreconnected (A ∩ B)

namespace SequentialInverseLimit

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
variable (f : ∀ n, C(X (n + 1), X n))
variable (S : ∀ n, Set (X n)) (hS : ∀ n, MapsTo (f n) (S (n + 1)) (S n))

/-- Restrict the bonding maps to compatible coordinate subsets. -/
def restrictBonding (n : ℕ) : C(S (n + 1), S n) where
  toFun x := ⟨f n x, hS n x.property⟩
  continuous_toFun := ((f n).continuous.comp continuous_subtype_val).subtype_mk _

/-- Include the restricted inverse limit into the original one. -/
def restrictInclusion : C(Limit (X := fun n ↦ S n) (restrictBonding f S hS), Limit f) where
  toFun x := ⟨fun n ↦ (x.val n).val, fun n ↦ congrArg Subtype.val (x.property n)⟩
  continuous_toFun := (continuous_pi fun n ↦ continuous_subtype_val.comp
    ((projection (X := fun n ↦ S n) (restrictBonding f S hS) n).continuous)).subtype_mk _

/-- The inclusion of a restricted system is injective. -/
theorem injective_restrictInclusion : Function.Injective (restrictInclusion f S hS) := by
  intro x y he
  apply Subtype.ext
  funext n
  exact Subtype.ext (congrArg (fun z : Limit f ↦ z.val n) he)

/-- A point is in the restricted limit exactly when all its coordinates are in the restrictions. -/
theorem range_restrictInclusion :
    range (restrictInclusion f S hS) = {x : Limit f | ∀ n, projection f n x ∈ S n} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ n
    exact (y.val n).property
  · intro hx
    refine ⟨⟨fun n ↦ ⟨x.val n, hx n⟩, fun n ↦ ?_⟩, rfl⟩
    exact Subtype.ext (x.property n)

include hS in
/-- Compact connected coordinate restrictions give a connected restricted part of the limit. -/
theorem isPreconnected_coordinate_conditions [∀ n, T2Space (X n)]
    (hc : ∀ n, IsCompact (S n)) (hconn : ∀ n, IsPreconnected (S n)) :
    IsPreconnected {x : Limit f | ∀ n, projection f n x ∈ S n} := by
  classical
  by_cases hempty : ∃ n, S n = ∅
  · obtain ⟨n, hn⟩ := hempty
    have he : {x : Limit f | ∀ n, projection f n x ∈ S n} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      simpa only [hn, mem_empty_iff_false] using hx n
    rw [he]
    exact isPreconnected_empty
  · have hne : ∀ n, (S n).Nonempty := by
      intro n
      exact Set.nonempty_iff_ne_empty.mpr (fun hn ↦ hempty ⟨n, hn⟩)
    let : ∀ n, CompactSpace (S n) := fun n ↦ isCompact_iff_compactSpace.mp (hc n)
    let : ∀ n, ConnectedSpace (S n) := fun n ↦
      isConnected_iff_connectedSpace.mp ⟨hne n, hconn n⟩
    rw [← range_restrictInclusion f S hS]
    exact isPreconnected_range (restrictInclusion f S hS).continuous

variable [∀ n, T2Space (X n)]

/-- Intersections of compact subsets are determined by intersections of their coordinate images. -/
theorem inter_eq_coordinate_conditions {A B : Set (Limit f)} (hA : IsCompact A)
    (hB : IsCompact B) :
    A ∩ B = {x : Limit f | ∀ n, projection f n x ∈ projection f n '' A ∩ projection f n '' B} := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_compact_iff_projections f hA x,
    mem_compact_iff_projections f hB x, forall_and]

omit [∀ n, T2Space (X n)] in
/-- Intersections of coordinate images are compatible with the bonding maps. -/
theorem mapsTo_inter_projection_images (A B : Set (Limit f)) (n : ℕ) :
    MapsTo (f n) (projection f (n + 1) '' A ∩ projection f (n + 1) '' B)
      (projection f n '' A ∩ projection f n '' B) := by
  rintro z ⟨⟨a, ha, rfl⟩, b, hb, he⟩
  exact ⟨⟨a, ha, (bonding_projection f n a).symm⟩,
    ⟨b, hb, (bonding_projection f n b).symm.trans (congrArg (f n) he)⟩⟩

/-- Hereditary unicoherence is preserved by inverse limits, without onto bonding maps. -/
theorem hereditarilyUnicoherentSpace
    (hX : ∀ n, HereditarilyUnicoherentSpace (X n)) : HereditarilyUnicoherentSpace (Limit f) := by
  intro A B hAc hA hBc hB
  rw [inter_eq_coordinate_conditions f hAc hBc]
  apply isPreconnected_coordinate_conditions f
    (fun n ↦ projection f n '' A ∩ projection f n '' B)
    (mapsTo_inter_projection_images f A B)
  · intro n
    exact (hAc.image (projection f n).continuous).inter
      (hBc.image (projection f n).continuous)
  · intro n
    exact hX n _ _ (hAc.image (projection f n).continuous)
      (hA.image _ (projection f n).continuous.continuousOn)
      (hBc.image (projection f n).continuous)
      (hB.image _ (projection f n).continuous.continuousOn)

end SequentialInverseLimit
end TopologyByExample
