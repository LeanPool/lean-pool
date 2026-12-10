/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountableClopenSeparation

/-!
# Countable clopen envelopes and normality

A countable closed set contained in a countable clopen subspace can be separated
from any disjoint closed set in a locally compact zero-dimensional Hausdorff
space. If disjoint closed sets cannot both be uncountable, this proves normality.
A further clopen decomposition shows that deleting a countable closed set
preserves normality under the same envelope hypothesis.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Every countable closed set lies in a countable clopen set. -/
def HasCountableClopenEnvelopes (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsClosed F → F.Countable → ∃ Z, IsClopen Z ∧ Z.Countable ∧ F ⊆ Z

/-- Countable clopen envelopes yield clopen separation of countable closed sets. -/
theorem HasCountableClopenEnvelopes.exists_clopen_separator
    [T2Space X] [WeaklyLocallyCompactSpace X] [ZeroDimensionalSpace X]
    (h : HasCountableClopenEnvelopes X) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hc : A.Countable) (hd : Disjoint A B) :
    ∃ C, IsClopen C ∧ A ⊆ C ∧ Disjoint C B := by
  obtain ⟨Z, hZ, hcZ, hAZ⟩ := h A hA hc
  let : Countable Z := hcZ.to_subtype
  let : LocallyCompactSpace Z := hZ.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨C, hC, hAC, hCB⟩ := exists_clopen_separator_of_countable_locallyCompact
    (hA.preimage (continuous_subtype_val (p := (· ∈ Z))))
    (hB.isOpen_compl.preimage continuous_subtype_val)
    (fun x hx ↦ disjoint_left.1 hd hx)
  refine ⟨Subtype.val '' C, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hZ.isClosed.isClosedMap_subtype_val C hC.isClosed
  · exact hZ.isOpen.isOpenEmbedding_subtypeVal.isOpenMap C hC.isOpen
  · exact fun x hx ↦ ⟨⟨x, hAZ hx⟩, hAC hx, rfl⟩
  · apply disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ hxB
    exact hCB hx hxB

/-- If disjoint closed sets have a countable member, countable clopen envelopes
    imply normality. -/
theorem normalSpace_of_countable_clopen_envelopes
    [T2Space X] [WeaklyLocallyCompactSpace X] [ZeroDimensionalSpace X]
    (h : HasCountableClopenEnvelopes X)
    (hc : ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      A.Countable ∨ B.Countable) : NormalSpace X := by
  have sep {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
      (hAc : A.Countable) (hd : Disjoint A B) : SeparatedNhds A B := by
    obtain ⟨C, hC, hAC, hCB⟩ := h.exists_clopen_separator hA hB hAc hd
    exact ⟨C, Cᶜ, hC.isOpen, hC.compl.isOpen, hAC,
      fun _ hb hc ↦ disjoint_left.1 hCB hc hb, disjoint_compl_right⟩
  constructor
  intro A B hA hB hd
  rcases hc A B hA hB hd with hAc | hBc
  · exact sep hA hB hAc hd
  · exact (sep hB hA hBc hd.symm).symm

/-- Normality is preserved by a decomposition into two clopen subspaces. -/
theorem normalSpace_of_isClopen {Z : Set X} (hZ : IsClopen Z)
    [NormalSpace Z] [NormalSpace (Zᶜ : Set X)] : NormalSpace X := by
  constructor
  intro A B hA hB hd
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation
    (hA.preimage (continuous_subtype_val (p := (· ∈ Z))))
    (hB.preimage continuous_subtype_val) (hd.preimage Subtype.val)
  obtain ⟨U', V', hU', hV', hAU', hBV', hUV'⟩ := normal_separation
    (hA.preimage (continuous_subtype_val (p := (· ∈ Zᶜ))))
    (hB.preimage continuous_subtype_val) (hd.preimage Subtype.val)
  refine ⟨Subtype.val '' U ∪ Subtype.val '' U', Subtype.val '' V ∪ Subtype.val '' V',
    (hZ.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U hU).union
      (hZ.compl.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U' hU'),
    (hZ.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV).union
      (hZ.compl.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V' hV'), ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxZ : x ∈ Z
    · exact Or.inl ⟨⟨x, hxZ⟩, hAU hx, rfl⟩
    · exact Or.inr ⟨⟨x, hxZ⟩, hAU' hx, rfl⟩
  · intro x hx
    by_cases hxZ : x ∈ Z
    · exact Or.inl ⟨⟨x, hxZ⟩, hBV hx, rfl⟩
    · exact Or.inr ⟨⟨x, hxZ⟩, hBV' hx, rfl⟩
  · apply disjoint_left.2
    intro x hx hy
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
      rcases hy with ⟨v, hv, he⟩ | ⟨v, hv, he⟩
    · exact disjoint_left.1 hUV hu (Subtype.ext he ▸ hv)
    · exact v.property (he.symm ▸ u.property)
    · exact u.property (he ▸ v.property)
    · exact disjoint_left.1 hUV' hu (Subtype.ext he ▸ hv)

/-- A co-countable open subspace remains normal when countable closed sets have
    countable clopen envelopes. -/
theorem normalSpace_of_open_countable_compl
    [T2Space X] [WeaklyLocallyCompactSpace X] [NormalSpace X]
    (h : HasCountableClopenEnvelopes X) {U : Set X}
    (hU : IsOpen U) (hc : Uᶜ.Countable) : NormalSpace U := by
  obtain ⟨Z, hZ, hcZ, hUZ⟩ := h Uᶜ hU.isClosed_compl hc
  let V : Set U := Subtype.val ⁻¹' Z
  have hV : IsClopen V := hZ.preimage continuous_subtype_val
  let : Countable Z := hcZ.to_subtype
  let : Countable V := by
    have hf : Function.Injective (fun x : V ↦ (⟨x.val.val, x.property⟩ : Z)) := by
      intro x y he
      exact Subtype.ext (Subtype.ext (congrArg (fun z : Z ↦ z.val) he))
    exact hf.countable
  let : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace V := hV.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : SigmaCompactSpace V := sigmaCompactSpace_of_countable
  let : NormalSpace V := inferInstance
  let f : (Vᶜ : Set U) → X := fun x ↦ x.val.val
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hr : Set.range f = Zᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      have hxU : x ∈ U := by by_contra hn; exact hx (hUZ hn)
      exact ⟨⟨⟨x, hxU⟩, hx⟩, rfl⟩
  let : NormalSpace (Vᶜ : Set U) := (show IsClosedEmbedding f from
    ⟨hf, by rw [hr]; exact hZ.compl.isClosed⟩).normalSpace
  exact normalSpace_of_isClopen hV

end TopologyByExample
