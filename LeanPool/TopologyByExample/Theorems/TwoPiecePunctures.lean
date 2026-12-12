/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.FiniteArcCovers

/-!
# Punctures covered by at most two connected pieces

An interval with one point removed has two connected pieces, allowing either
piece to be empty. Closed maps with connected fibers preserve such covers
under inverse image. In an actual interval attachment this controls every
new interior point and every old point other than the attachment center.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace unitInterval

namespace TopologyByExample.DendriteTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set is the union of two connected pieces, either of which may be empty. -/
def TwoPreconnectedCover (S : Set X) : Prop :=
  ∃ A B : Set X, IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B = S

/-- A closed surjection with connected fibers pulls back two-piece connected covers. -/
theorem TwoPreconnectedCover.preimage {S : Set Y} (hS : TwoPreconnectedCover S)
    {f : X → Y} (hf : IsClosedMap f) (hconn : HasConnectedFibers f)
    (honto : Function.Surjective f) : TwoPreconnectedCover (f ⁻¹' S) := by
  obtain ⟨A, B, hA, hB, he⟩ := hS
  refine ⟨f ⁻¹' A, f ⁻¹' B,
    isPreconnected_preimage_of_connectedFibers hf hconn hA (by
      rw [honto.range_eq]; exact subset_univ _),
    isPreconnected_preimage_of_connectedFibers hf hconn hB (by
      rw [honto.range_eq]; exact subset_univ _), ?_⟩
  rw [← preimage_union, he]

/-- An interval puncture is covered by its lower and upper intervals. -/
theorem twoPreconnectedCover_interval_puncture (t : I) :
    TwoPreconnectedCover ({t}ᶜ : Set I) := by
  refine ⟨Iio t, Ioi t, isPreconnected_Iio, isPreconnected_Ioi, ?_⟩
  ext u
  simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
  change (u < t ∨ t < u) ↔ u ≠ t
  exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩

/-- Among any three puncture components, at least two coincide. -/
def AtMostTwoPunctureComponents (c : X) : Prop :=
  ∀ a b d : ConnectedComponents ({c}ᶜ : Set X), a = b ∨ a = d ∨ b = d

/-- Two preconnected pieces cannot meet three distinct puncture components. -/
theorem TwoPreconnectedCover.atMostTwo {c : X} (h : TwoPreconnectedCover ({c}ᶜ : Set X)) :
    AtMostTwoPunctureComponents c := by
  obtain ⟨A, B, hA, hB, he⟩ := h
  have hAc : c ∉ A := by
    intro hc
    have hm : c ∈ A ∪ B := Or.inl hc
    rw [he] at hm
    exact hm rfl
  have hBc : c ∉ B := by
    intro hc
    have hm : c ∈ A ∪ B := Or.inr hc
    rw [he] at hm
    exact hm rfl
  have hsameA {x y : ({c}ᶜ : Set X)} (hx : x.val ∈ A) (hy : y.val ∈ A) :
      ConnectedComponents.mk x = ConnectedComponents.mk y :=
    subsingleton_componentTrace c hA hAc ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hsameB {x y : ({c}ᶜ : Set X)} (hx : x.val ∈ B) (hy : y.val ∈ B) :
      ConnectedComponents.mk x = ConnectedComponents.mk y :=
    subsingleton_componentTrace c hB hBc ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  intro a b d
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe d
  have hx : x.val ∈ A ∪ B := he.symm ▸ x.property
  have hy : y.val ∈ A ∪ B := he.symm ▸ y.property
  have hz : z.val ∈ A ∪ B := he.symm ▸ z.property
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  all_goals first
    | exact Or.inl (hsameA hx hy)
    | exact Or.inl (hsameB hx hy)
    | exact Or.inr (Or.inl (hsameA hx hz))
    | exact Or.inr (Or.inl (hsameB hx hz))
    | exact Or.inr (Or.inr (hsameA hy hz))
    | exact Or.inr (Or.inr (hsameB hy hz))

namespace ArcAttachment

variable (p : X)

/-- Height zero is exactly the original base copy. -/
theorem height_fiber_zero : height p ⁻¹' {0} = range (base p) := by
  ext z
  constructor
  · intro hz
    exact ⟨projection p z, Subtype.ext (Prod.ext rfl (mem_singleton_iff.mp hz).symm)⟩
  · rintro ⟨x, rfl⟩
    rfl

/-- Every nonzero height fiber is a single point of the new interval. -/
theorem height_fiber_other {t : I} (ht : t ≠ 0) :
    height p ⁻¹' {t} = {arm p t} := by
  ext z
  constructor
  · intro hz
    have hz' : height p z = t := hz
    have hp : projection p z = p := z.property.resolve_left (fun h0 ↦ ht (hz'.symm.trans h0))
    exact mem_singleton_iff.mpr (Subtype.ext (Prod.ext hp hz'))
  · rintro rfl
    rfl

/-- Height is a surjection onto the full new interval. -/
theorem surjective_height : Function.Surjective (height p) := fun t ↦ ⟨arm p t, rfl⟩

/-- Height has connected fibers whenever the old space is connected. -/
theorem hasConnectedFibers_height [PreconnectedSpace X] : HasConnectedFibers (height p) := by
  intro t
  by_cases ht : t = 0
  · subst t
    rw [height_fiber_zero]
    exact isPreconnected_range (base p).continuous
  · rw [height_fiber_other p ht]
    exact isPreconnected_singleton

variable [T2Space X] [CompactSpace X]

/-- Attaching an interval does not create a third branch at an old point away from its center. -/
theorem twoPreconnectedCover_base_puncture {q : X} (hqp : q ≠ p)
    (hq : TwoPreconnectedCover ({q}ᶜ : Set X)) :
    TwoPreconnectedCover ({base p q}ᶜ : Set (Space p)) := by
  have h := hq.preimage (projection p).continuous.isClosedMap
    (hasConnectedFibers_projection p) (surjective_projection p)
  rwa [preimage_compl, projection_fiber_other p hqp] at h

/-- A newly attached noncentral point has at most two connected complementary pieces. -/
theorem twoPreconnectedCover_arm_puncture [PreconnectedSpace X] {t : I} (ht : t ≠ 0) :
    TwoPreconnectedCover ({arm p t}ᶜ : Set (Space p)) := by
  have h := (twoPreconnectedCover_interval_puncture t).preimage (height p).continuous.isClosedMap
    (hasConnectedFibers_height p) (surjective_height p)
  rwa [preimage_compl, height_fiber_other p ht] at h

end ArcAttachment
end TopologyByExample.DendriteTheory
