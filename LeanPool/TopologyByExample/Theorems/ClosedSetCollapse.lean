/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PSets
public import LeanPool.TopologyByExample.Operators.OnePoint

/-!
# Collapsing a closed subset of a compact Hausdorff space

The quotient is the one-point compactification of the open complement.
The collapse map is continuous and closed; its exceptional fibre is exactly
the chosen closed set. A P-set becomes a P-point of this quotient.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace OnePoint
namespace TopologyByExample.ClosedSetCollapse

variable {X : Type*}

/-- The quotient carrier obtained by compactifying the complement. -/
abbrev Space (F : Set X) := OnePoint ↥(Fᶜ)

/-- Collapse the chosen set to the added point. -/
def collapse (F : Set X) (x : X) : Space F := by
  classical
  exact if hx : x ∈ F then ∞ else (⟨x, hx⟩ : ↥(Fᶜ))

/-- A point of the complement is unchanged by the collapse map. -/
theorem collapse_compl (F : Set X) (x : ↥(Fᶜ)) : collapse F x.val = (x : Space F) := by
  simp only [collapse, dite_eq_right x.property]

/-- The exceptional fibre is exactly the chosen set. -/
theorem preimage_infty (F : Set X) : collapse F ⁻¹' {∞} = F := by
  ext x
  by_cases hx : x ∈ F <;> simp [collapse, hx]

/-- Each ordinary point has a singleton fibre. -/
theorem collapse_eq_coe_iff (F : Set X) (x : X) (y : ↥(Fᶜ)) :
    collapse F x = (y : Space F) ↔ x = y.val := by
  by_cases hx : x ∈ F
  · simp only [collapse, dite_eq_left hx, OnePoint.infty_ne_coe, false_iff]
    exact fun he ↦ y.property (he ▸ hx)
  · simp only [collapse, dite_eq_right hx, OnePoint.coe_injective.eq_iff, Subtype.ext_iff]

/-- A nonempty exceptional set makes the collapse onto. -/
theorem surjective {F : Set X} (hF : F.Nonempty) : Function.Surjective (collapse F) := by
  intro y
  induction y using OnePoint.rec with
  | infty =>
    obtain ⟨x, hx⟩ := hF
    exact ⟨x, by simp [collapse, hx]⟩
  | coe y => exact ⟨y.val, collapse_compl F y⟩

/-- Away from infinity inverse images are images under the open subspace inclusion. -/
theorem preimage_of_not_mem {F : Set X} {U : Set (Space F)} (hu : ∞ ∉ U) :
    collapse F ⁻¹' U = Subtype.val '' (((↑) : ↥(Fᶜ) → Space F) ⁻¹' U) := by
  ext x
  constructor
  · intro hx
    by_cases hxF : x ∈ F
    · exact (hu (by simpa [collapse, hxF] using hx)).elim
    · exact ⟨⟨x, hxF⟩, by simpa [collapse, hxF] using hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_preimage, collapse_compl] using hy

variable [TopologicalSpace X]

/-- Collapsing a closed subset of a compact Hausdorff space is continuous. -/
theorem continuous [T2Space X] {F : Set X} (hF : IsClosed F) :
    Continuous (collapse F) := by
  apply continuous_def.mpr
  intro U hU
  by_cases hi : ∞ ∈ U
  · have hn : ∞ ∉ Uᶜ := fun h ↦ h hi
    have hcomp := (OnePoint.isOpen_iff_of_mem hi).mp hU
    have he : collapse F ⁻¹' U =
        (Subtype.val '' (((↑) : ↥(Fᶜ) → Space F) ⁻¹' Uᶜ))ᶜ := by
      rw [← preimage_of_not_mem hn, preimage_compl, compl_compl]
    rw [he]
    exact (hcomp.2.image continuous_subtype_val).isClosed.isOpen_compl
  · rw [preimage_of_not_mem hi]
    exact hF.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _
      (hU.preimage OnePoint.continuous_coe)

/-- The complement is locally compact. -/
theorem locallyCompact_compl [CompactSpace X] [T2Space X] {F : Set X} (hF : IsClosed F) :
    LocallyCompactSpace ↥(Fᶜ) := hF.isOpen_compl.locallyCompactSpace

/-- The collapse is a closed map. -/
theorem isClosedMap [CompactSpace X] [T2Space X] {F : Set X} (hF : IsClosed F) :
    IsClosedMap (collapse F) := by
  let := locallyCompact_compl hF
  exact (continuous hF).isClosedMap

/-- Collapsing a nonempty closed P-set produces a P-point. -/
theorem isPPoint_infty [CompactSpace X] [T2Space X] {F : Set X}
    (hF : IsClosed F) (hn : F.Nonempty) (hp : SpecialPoints.IsPSet F) :
    SpecialPoints.IsPPoint (∞ : Space F) := by
  apply SpecialPoints.IsPSet.isPPoint_image (continuous hF) (isClosedMap hF) (surjective hn)
  rwa [preimage_infty]

end TopologyByExample.ClosedSetCollapse
