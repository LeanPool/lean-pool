/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Spectral.Prespectral
public import LeanPool.TopologyByExample.Operators.ClosedExtension
public import LeanPool.TopologyByExample.Operators.OnePoint
public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Operators.Product
public import LeanPool.TopologyByExample.Operators.ProductTransfers
public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Theorems.Category
public import LeanPool.TopologyByExample.Theorems.DomainTheoryCore
public import LeanPool.TopologyByExample.Theorems.DomainTheoryProperties
public import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits

/-!
# Operator transfer theorems for non-Hausdorff topology and domain theory

This file proves transfer theorems across disjoint sums (`X ⊕ Y`), open extensions
(`OpenExtension X`, domain lifting $X_\bot$), closed extensions (`ClosedExtension X`, top
extension $X^\top$), binary products (`X × Y`), and one-point compactifications (`OnePoint X`)
for the properties of the non-Hausdorff topology and domain theory study that are not already
covered in `Operators/Sum.lean`, `Operators/OpenExtension.lean`, `Operators/ClosedExtension.lean`,
`Operators/Product.lean`, `Operators/ProductTransfers.lean`, `Operators/OnePoint.lean`,
`Theorems/Compactness.lean`, or `Theorems/EngelkingIntegration.lean`.

## Main statements

* **Disjoint sums (`X ⊕ Y`)**: exact `↔` transfers `tdSpace_sum_iff`, `dSpace_sum_iff`,
  `wellFilteredSpace_sum_iff`, `soberSpace_sum_iff`, `scottTopologySpace_sum_iff`,
  `bSpace_sum_iff`, `cSpace_sum_iff`, `coreCompactSpace_sum_iff`, `prespectralSpace_sum_iff`,
  `coherentSpace_sum_iff`, `noetherianSpace_sum_iff`, `kcSpace_sum_iff`,
  `locallyCompactSpace_sum_iff`, `alexandrovDiscrete_sum_iff`, `finite_sum_iff`, and
  `countable_sum_iff`.
* **Open extensions (`OpenExtension X`)**: exact `↔` transfers `OpenExtension.tdSpace_iff`,
  `dSpace_iff`, `wellFilteredSpace_iff`, `soberSpace_iff`, `scottTopologySpace_iff`,
  `bSpace_iff`, `cSpace_iff`, `coreCompactSpace_iff`, `prespectralSpace_iff`, `coherentSpace_iff`,
  `noetherianSpace_iff`, `locallyCompactSpace_iff`, `baireSpace_iff`, `finite_iff`, together with
  `OpenExtension.not_kcSpace`.
* **Closed extensions (`ClosedExtension X`)**: `ClosedExtension.baireSpace`,
  `ClosedExtension.not_kcSpace`, exact `↔` transfers `ClosedExtension.tdSpace_iff`, `dSpace_iff`,
  `wellFilteredSpace_iff`, `soberSpace_iff`, `bSpace_iff`, `cSpace_iff`, `coreCompactSpace_iff`,
  `prespectralSpace_iff`, `coherentSpace_iff`, `noetherianSpace_iff`, `locallyCompactSpace_iff`,
  `finite_iff`, `countable_iff`, `alexandrovDiscrete_iff`, and Scott transfers
  `ClosedExtension.scottTopologySpace_of_dSpace` and
  `ClosedExtension.scottTopologySpace_of_closedExtension`.
* **Products (`X × Y`)**: exact `↔` transfers (for nonempty factors) `tdSpace_prod_iff`,
  `dSpace_prod_iff`, `soberSpace_prod_iff`, `bSpace_prod_iff`, `cSpace_prod_iff`,
  `coreCompactSpace_prod_iff`, `prespectralSpace_prod_iff`, `noetherianSpace_prod_iff`,
  `locallyCompactSpace_prod_iff`, `alexandrovDiscrete_prod_iff`, `finite_prod_iff`,
  `firstCountableTopology_prod_iff`, `secondCountableTopology_prod_iff`, plus factor reflections
  and conditional preservation theorems for coherence, well-filteredness, Baireness, Scott
  topology, and KCness.
* **One-point compactifications (`OnePoint X`)**: `OnePoint.soberSpace_of_t2`,
  `OnePoint.wellFilteredSpace_of_t2`, `OnePoint.coherentSpace_of_t2`,
  `OnePoint.kcSpace_of_t2_of_firstCountable`, `OnePoint.locallyCompactSpace_of_onePoint`,
  `OnePoint.not_locallyCompactSpace_of_not_locallyCompact`, `OnePoint.baireSpace_of_onePoint`,
  `OnePoint.not_baireSpace_of_not_baire`, and `OnePoint.finite_iff`.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

universe u v

/-! ### Disjoint sums (`X ⊕ Y`) -/

section Sum

variable {X : Type u} {Y : Type v}

/-- A disjoint sum is finite if and only if both summands are finite. -/
theorem finite_sum_iff : Finite (X ⊕ Y) ↔ Finite X ∧ Finite Y :=
  ⟨fun _ ↦ ⟨Finite.of_injective (Sum.inl : X → X ⊕ Y) Sum.inl_injective,
      Finite.of_injective (Sum.inr : Y → X ⊕ Y) Sum.inr_injective⟩,
    fun ⟨_, _⟩ ↦ by
      let _ := Fintype.ofFinite X
      let _ := Fintype.ofFinite Y
      exact inferInstance⟩

/-- A disjoint sum is countable if and only if both summands are countable. -/
theorem countable_sum_iff : Countable (X ⊕ Y) ↔ Countable X ∧ Countable Y :=
  ⟨fun _ ↦ ⟨(Sum.inl_injective (α := X) (β := Y)).countable,
      (Sum.inr_injective (α := X) (β := Y)).countable⟩,
    by rintro ⟨hX, hY⟩; exact inferInstance⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

private theorem isOpenEmbedding_image_interior {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hf : IsOpenEmbedding f) (s : Set A) :
    f '' interior s = interior (f '' s) := by
  refine subset_antisymm
    (interior_maximal (image_mono interior_subset) (hf.isOpenMap _ isOpen_interior)) fun y hy ↦ ?_
  have hyimg : y ∈ f '' s := interior_subset hy
  obtain ⟨x, _, rfl⟩ := hyimg
  refine ⟨x, ?_, rfl⟩
  have hpre := hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous (f '' s)
  rw [preimage_image_eq s hf.injective] at hpre
  exact hpre ▸ hy

private theorem specLE_inl_inl_iff {x₁ x₂ : X} :
    SpecLE (Sum.inl x₁ : X ⊕ Y) (Sum.inl x₂) ↔ SpecLE x₁ x₂ := by
  rw [specLE_iff_specializes, specLE_iff_specializes]
  exact IsEmbedding.inl.isInducing.specializes_iff

private theorem specLE_inr_inr_iff {y₁ y₂ : Y} :
    SpecLE (Sum.inr y₁ : X ⊕ Y) (Sum.inr y₂) ↔ SpecLE y₁ y₂ := by
  rw [specLE_iff_specializes, specLE_iff_specializes]
  exact IsEmbedding.inr.isInducing.specializes_iff

private theorem not_specLE_inl_inr (x : X) (y : Y) : ¬SpecLE (Sum.inl x : X ⊕ Y) (Sum.inr y) := by
  rw [specLE_iff_specializes]
  exact not_specializes_inr_inl x y

private theorem not_specLE_inr_inl (x : X) (y : Y) : ¬SpecLE (Sum.inr y : X ⊕ Y) (Sum.inl x) := by
  rw [specLE_iff_specializes]
  exact not_specializes_inl_inr x y

private theorem saturation_inl_singleton (x : X) :
    saturation ({Sum.inl x} : Set (X ⊕ Y)) = Sum.inl '' saturation ({x} : Set X) := by
  ext z
  simp only [saturation_singleton_eq, mem_ofPred_eq, mem_image]
  cases z with
  | inl x' =>
    simp [specLE_inl_inl_iff]
  | inr y =>
    exact ⟨fun h ↦ (not_specLE_inl_inr x y h).elim,
      by rintro ⟨_, _, h⟩; exact (Sum.inl_ne_inr h).elim⟩

private theorem saturation_inr_singleton (y : Y) :
    saturation ({Sum.inr y} : Set (X ⊕ Y)) = Sum.inr '' saturation ({y} : Set Y) := by
  ext z
  simp only [saturation_singleton_eq, mem_ofPred_eq, mem_image]
  cases z with
  | inl x =>
    exact ⟨fun h ↦ (not_specLE_inr_inl x y h).elim,
      by rintro ⟨_, _, h⟩; exact (Sum.inr_ne_inl h).elim⟩
  | inr y' =>
    simp [specLE_inr_inr_iff]

private theorem isSaturated_sum_iff {S : Set (X ⊕ Y)} :
    IsSaturated S ↔ IsSaturated (Sum.inl ⁻¹' S) ∧ IsSaturated (Sum.inr ⁻¹' S) := by
  simp only [isSaturated_iff_forall_specLE]
  constructor
  · intro h
    refine ⟨fun x hx x' hxx' ↦ h (Sum.inl x) hx (Sum.inl x') (specLE_inl_inl_iff.2 hxx'),
      fun y hy y' hyy' ↦ h (Sum.inr y) hy (Sum.inr y') (specLE_inr_inr_iff.2 hyy')⟩
  · rintro ⟨hL, hR⟩ a ha b hab
    cases a with
    | inl x =>
      cases b with
      | inl x' => exact hL x ha x' (specLE_inl_inl_iff.1 hab)
      | inr y => exact (not_specLE_inl_inr x y hab).elim
    | inr y =>
      cases b with
      | inl x => exact (not_specLE_inr_inl x y hab).elim
      | inr y' => exact hR y ha y' (specLE_inr_inr_iff.1 hab)

private theorem isCompact_sum_iff {K : Set (X ⊕ Y)} :
    IsCompact K ↔ IsCompact (Sum.inl ⁻¹' K) ∧ IsCompact (Sum.inr ⁻¹' K) := by
  constructor
  · intro hK
    refine ⟨?_, ?_⟩
    · have h1 : IsCompact (K ∩ range (Sum.inl : X → X ⊕ Y)) :=
        hK.inter_right IsClosedEmbedding.inl.isClosed_range
      have hEq : Sum.inl '' (Sum.inl ⁻¹' K) = K ∩ range (Sum.inl : X → X ⊕ Y) :=
        image_preimage_eq_inter_range
      exact IsEmbedding.inl.isInducing.isCompact_iff.2 (hEq.symm ▸ h1)
    · have h2 : IsCompact (K ∩ range (Sum.inr : Y → X ⊕ Y)) :=
        hK.inter_right IsClosedEmbedding.inr.isClosed_range
      have hEq : Sum.inr '' (Sum.inr ⁻¹' K) = K ∩ range (Sum.inr : Y → X ⊕ Y) :=
        image_preimage_eq_inter_range
      exact IsEmbedding.inr.isInducing.isCompact_iff.2 (hEq.symm ▸ h2)
  · rintro ⟨hL, hR⟩
    have hEq : K = Sum.inl '' (Sum.inl ⁻¹' K) ∪ Sum.inr '' (Sum.inr ⁻¹' K) := by
      ext (x | y) <;> simp
    rw [hEq]
    exact (hL.image continuous_inl).union (hR.image continuous_inr)

private theorem isSaturated_image_inl {S : Set X} (hS : IsSaturated S) :
    IsSaturated (Sum.inl '' S : Set (X ⊕ Y)) := by
  rw [isSaturated_sum_iff, preimage_image_eq _ Sum.inl_injective, preimage_inr_image_inl]
  exact ⟨hS, IsOpen.isSaturated isOpen_empty⟩

private theorem isSaturated_image_inr {S : Set Y} (hS : IsSaturated S) :
    IsSaturated (Sum.inr '' S : Set (X ⊕ Y)) := by
  rw [isSaturated_sum_iff, preimage_inl_image_inr, preimage_image_eq _ Sum.inr_injective]
  exact ⟨IsOpen.isSaturated isOpen_empty, hS⟩

private theorem directedOn_sum_cases {D : Set (X ⊕ Y)} (hDne : D.Nonempty)
    (hDdir : DirectedOn SpecLE D) :
    (∃ D₁ : Set X, D₁.Nonempty ∧ DirectedOn SpecLE D₁ ∧ D = Sum.inl '' D₁) ∨
    (∃ D₂ : Set Y, D₂.Nonempty ∧ DirectedOn SpecLE D₂ ∧ D = Sum.inr '' D₂) := by
  obtain ⟨z₀, hz₀⟩ := hDne
  cases z₀ with
  | inl x₀ =>
    refine Or.inl ⟨Sum.inl ⁻¹' D, ⟨x₀, hz₀⟩, ?_, ?_⟩
    · intro a ha b hb
      obtain ⟨c, hc, hac, hbc⟩ := hDdir _ ha _ hb
      cases c with
      | inl c₀ => exact ⟨c₀, hc, specLE_inl_inl_iff.1 hac, specLE_inl_inl_iff.1 hbc⟩
      | inr y => exact (not_specLE_inl_inr a y hac).elim
    · ext z
      cases z with
      | inl x => simp
      | inr y =>
        simp only [mem_image, Sum.inl_ne_inr, and_false, exists_false, iff_false]
        intro hy
        obtain ⟨c, _, hx₀c, hyc⟩ := hDdir _ hz₀ _ hy
        cases c with
        | inl c₀ => exact not_specLE_inr_inl c₀ y hyc
        | inr c₀ => exact not_specLE_inl_inr x₀ c₀ hx₀c
  | inr y₀ =>
    refine Or.inr ⟨Sum.inr ⁻¹' D, ⟨y₀, hz₀⟩, ?_, ?_⟩
    · intro a ha b hb
      obtain ⟨c, hc, hac, hbc⟩ := hDdir _ ha _ hb
      cases c with
      | inl x => exact (not_specLE_inr_inl x a hac).elim
      | inr c₀ => exact ⟨c₀, hc, specLE_inr_inr_iff.1 hac, specLE_inr_inr_iff.1 hbc⟩
    · ext z
      cases z with
      | inl x =>
        simp only [mem_image, Sum.inr_ne_inl, and_false, exists_false, iff_false]
        intro hx
        obtain ⟨c, _, hy₀c, hxc⟩ := hDdir _ hz₀ _ hx
        cases c with
        | inl c₀ => exact not_specLE_inr_inl c₀ y₀ hy₀c
        | inr c₀ => exact not_specLE_inl_inr x c₀ hxc
      | inr y => simp

/-- The disjoint sum of two $T_D$ spaces is $T_D$. -/
instance [TDSpace X] [TDSpace Y] : TDSpace (X ⊕ Y) where
  isLocallyClosed_singleton
    | .inl x => by
      obtain ⟨U, F, hU, hF, hEq⟩ := TDSpace.isLocallyClosed_singleton x
      refine ⟨Sum.inl '' U, Sum.inl '' F, IsOpenEmbedding.inl.isOpenMap U hU,
        IsClosedEmbedding.inl.isClosedMap F hF, ?_⟩
      rw [← image_inter Sum.inl_injective, ← hEq, image_singleton]
    | .inr y => by
      obtain ⟨U, F, hU, hF, hEq⟩ := TDSpace.isLocallyClosed_singleton y
      refine ⟨Sum.inr '' U, Sum.inr '' F, IsOpenEmbedding.inr.isOpenMap U hU,
        IsClosedEmbedding.inr.isClosedMap F hF, ?_⟩
      rw [← image_inter Sum.inr_injective, ← hEq, image_singleton]

/-- A disjoint sum is $T_D$ if and only if both summands are. -/
theorem tdSpace_sum_iff : TDSpace (X ⊕ Y) ↔ TDSpace X ∧ TDSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun x ↦ ?_⟩, ⟨fun y ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have hpre := (h.isLocallyClosed_singleton (Sum.inl x)).preimage continuous_inl
    convert hpre using 1
    ext x'; simp
  · have hpre := (h.isLocallyClosed_singleton (Sum.inr y)).preimage continuous_inr
    convert hpre using 1
    ext y'; simp

/-- The disjoint sum of two $d$-spaces is a $d$-space. -/
instance [DSpace X] [DSpace Y] : DSpace (X ⊕ Y) := by
  have : T0Space X := DSpace.t0
  have : T0Space Y := DSpace.t0
  refine ⟨inferInstance, fun D hDne hDdir ↦ ?_⟩
  rcases directedOn_sum_cases hDne hDdir with ⟨D₁, hD₁ne, hD₁dir, rfl⟩ | ⟨D₂, hD₂ne, hD₂dir, rfl⟩
  · obtain ⟨s, hs, hscl⟩ := DSpace.exists_lub_and_mem_closure D₁ hD₁ne hD₁dir
    refine ⟨Sum.inl s, ⟨?_, ?_⟩, image_closure_subset_closure_image continuous_inl ⟨s, hscl, rfl⟩⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact specLE_inl_inl_iff.2 (hs.1 d hd)
    · intro u hu
      cases u with
      | inl u₀ => exact specLE_inl_inl_iff.2 (hs.2 u₀ fun d hd ↦
          specLE_inl_inl_iff.1 (hu (Sum.inl d) ⟨d, hd, rfl⟩))
      | inr y =>
        obtain ⟨d₀, hd₀⟩ := hD₁ne
        exact (not_specLE_inl_inr d₀ y (hu (Sum.inl d₀) ⟨d₀, hd₀, rfl⟩)).elim
  · obtain ⟨s, hs, hscl⟩ := DSpace.exists_lub_and_mem_closure D₂ hD₂ne hD₂dir
    refine ⟨Sum.inr s, ⟨?_, ?_⟩, image_closure_subset_closure_image continuous_inr ⟨s, hscl, rfl⟩⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact specLE_inr_inr_iff.2 (hs.1 d hd)
    · intro u hu
      cases u with
      | inl x =>
        obtain ⟨d₀, hd₀⟩ := hD₂ne
        exact (not_specLE_inr_inl x d₀ (hu (Sum.inr d₀) ⟨d₀, hd₀, rfl⟩)).elim
      | inr u₀ => exact specLE_inr_inr_iff.2 (hs.2 u₀ fun d hd ↦
          specLE_inr_inr_iff.1 (hu (Sum.inr d) ⟨d, hd, rfl⟩))

/-- A disjoint sum is a $d$-space if and only if both summands are. -/
theorem dSpace_sum_iff : DSpace (X ⊕ Y) ↔ DSpace X ∧ DSpace Y := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have ⟨hT0X, hT0Y⟩ := t0Space_sum_iff.1 h.t0
  refine ⟨⟨hT0X, fun D hDne hDdir ↦ ?_⟩, ⟨hT0Y, fun D hDne hDdir ↦ ?_⟩⟩
  · have hD'dir : DirectedOn SpecLE (Sum.inl '' D : Set (X ⊕ Y)) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨Sum.inl c, ⟨c, hc, rfl⟩, specLE_inl_inl_iff.2 hac, specLE_inl_inl_iff.2 hbc⟩
    obtain ⟨s, hs, hscl⟩ := h.exists_lub_and_mem_closure (Sum.inl '' D) (hDne.image _) hD'dir
    have hsrange : s ∈ range (Sum.inl : X → X ⊕ Y) :=
      closure_minimal (image_subset_range _ _) IsClosedEmbedding.inl.isClosed_range hscl
    obtain ⟨s₀, rfl⟩ := hsrange
    refine ⟨s₀, ⟨fun d hd ↦ specLE_inl_inl_iff.1 (hs.1 _ ⟨d, hd, rfl⟩), fun u hu ↦ ?_⟩, ?_⟩
    · exact specLE_inl_inl_iff.1 (hs.2 (Sum.inl u) fun z hz ↦ by
        obtain ⟨d, hd, rfl⟩ := hz
        exact specLE_inl_inl_iff.2 (hu d hd))
    · have hcl := IsClosedEmbedding.inl (Y := Y).closure_image_eq D
      rw [hcl] at hscl
      obtain ⟨x, hx, hEq⟩ := hscl
      exact Sum.inl_injective hEq ▸ hx
  · have hD'dir : DirectedOn SpecLE (Sum.inr '' D : Set (X ⊕ Y)) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨Sum.inr c, ⟨c, hc, rfl⟩, specLE_inr_inr_iff.2 hac, specLE_inr_inr_iff.2 hbc⟩
    obtain ⟨s, hs, hscl⟩ := h.exists_lub_and_mem_closure (Sum.inr '' D) (hDne.image _) hD'dir
    have hsrange : s ∈ range (Sum.inr : Y → X ⊕ Y) :=
      closure_minimal (image_subset_range _ _) IsClosedEmbedding.inr.isClosed_range hscl
    obtain ⟨s₀, rfl⟩ := hsrange
    refine ⟨s₀, ⟨fun d hd ↦ specLE_inr_inr_iff.1 (hs.1 _ ⟨d, hd, rfl⟩), fun u hu ↦ ?_⟩, ?_⟩
    · exact specLE_inr_inr_iff.1 (hs.2 (Sum.inr u) fun z hz ↦ by
        obtain ⟨d, hd, rfl⟩ := hz
        exact specLE_inr_inr_iff.2 (hu d hd))
    · have hcl := IsClosedEmbedding.inr (X := X).closure_image_eq D
      rw [hcl] at hscl
      obtain ⟨y, hy, hEq⟩ := hscl
      exact Sum.inr_injective hEq ▸ hy

/-- The disjoint sum of two well-filtered spaces is well-filtered. -/
instance [WellFilteredSpace X] [WellFilteredSpace Y] : WellFilteredSpace (X ⊕ Y) where
  exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub := by
    let 𝒦L : Set (Set X) := (preimage Sum.inl) '' 𝒦
    let 𝒦R : Set (Set Y) := (preimage Sum.inr) '' 𝒦
    have hLdir : DirectedOn (· ⊇ ·) 𝒦L := by
      rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
      obtain ⟨K₃, hK₃, h1, h2⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
      exact ⟨Sum.inl ⁻¹' K₃, ⟨K₃, hK₃, rfl⟩, preimage_mono h1, preimage_mono h2⟩
    have hRdir : DirectedOn (· ⊇ ·) 𝒦R := by
      rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
      obtain ⟨K₃, hK₃, h1, h2⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
      exact ⟨Sum.inr ⁻¹' K₃, ⟨K₃, hK₃, rfl⟩, preimage_mono h1, preimage_mono h2⟩
    have hLprop : ∀ K' ∈ 𝒦L, IsCompact K' ∧ IsSaturated K' := by
      rintro _ ⟨K, hK, rfl⟩
      exact ⟨(isCompact_sum_iff.1 (h𝒦 K hK).1).1, (isSaturated_sum_iff.1 (h𝒦 K hK).2).1⟩
    have hRprop : ∀ K' ∈ 𝒦R, IsCompact K' ∧ IsSaturated K' := by
      rintro _ ⟨K, hK, rfl⟩
      exact ⟨(isCompact_sum_iff.1 (h𝒦 K hK).1).2, (isSaturated_sum_iff.1 (h𝒦 K hK).2).2⟩
    have hLsub : ⋂₀ 𝒦L ⊆ Sum.inl ⁻¹' U := fun x hx ↦
      hsub fun K hK ↦ hx (Sum.inl ⁻¹' K) ⟨K, hK, rfl⟩
    have hRsub : ⋂₀ 𝒦R ⊆ Sum.inr ⁻¹' U := fun y hy ↦
      hsub fun K hK ↦ hy (Sum.inr ⁻¹' K) ⟨K, hK, rfl⟩
    obtain ⟨_, ⟨K₁, hK₁, rfl⟩, hK₁U⟩ := WellFilteredSpace.exists_subset_of_sInter_subset
      𝒦L (h𝒦ne.image _) hLdir hLprop (Sum.inl ⁻¹' U) (hU.preimage continuous_inl) hLsub
    obtain ⟨_, ⟨K₂, hK₂, rfl⟩, hK₂U⟩ := WellFilteredSpace.exists_subset_of_sInter_subset
      𝒦R (h𝒦ne.image _) hRdir hRprop (Sum.inr ⁻¹' U) (hU.preimage continuous_inr) hRsub
    obtain ⟨K₃, hK₃, h31, h32⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
    refine ⟨K₃, hK₃, fun z hz ↦ ?_⟩
    cases z with
    | inl x => exact hK₁U (h31 hz)
    | inr y => exact hK₂U (h32 hz)

/-- A disjoint sum is well-filtered if and only if both summands are. -/
theorem wellFilteredSpace_sum_iff :
    WellFilteredSpace (X ⊕ Y) ↔ WellFilteredSpace X ∧ WellFilteredSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub ↦ ?_⟩,
      ⟨fun 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · let 𝒦' : Set (Set (X ⊕ Y)) := (image Sum.inl) '' 𝒦
    have hdir' : DirectedOn (· ⊇ ·) 𝒦' := by
      rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
      obtain ⟨K₃, hK₃, h1, h2⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
      exact ⟨Sum.inl '' K₃, ⟨K₃, hK₃, rfl⟩, image_mono h1, image_mono h2⟩
    have hprop' : ∀ K' ∈ 𝒦', IsCompact K' ∧ IsSaturated K' := by
      rintro _ ⟨K, hK, rfl⟩
      exact ⟨(h𝒦 K hK).1.image continuous_inl, isSaturated_image_inl (h𝒦 K hK).2⟩
    have hsub' : ⋂₀ 𝒦' ⊆ Sum.inl '' U := by
      intro z hz
      obtain ⟨K₀, hK₀⟩ := h𝒦ne
      obtain ⟨x, _, rfl⟩ := hz (Sum.inl '' K₀) ⟨K₀, hK₀, rfl⟩
      refine ⟨x, hsub fun K hK ↦ ?_, rfl⟩
      obtain ⟨x', hx', hEq⟩ := hz (Sum.inl '' K) ⟨K, hK, rfl⟩
      exact Sum.inl_injective hEq ▸ hx'
    obtain ⟨_, ⟨K, hK, rfl⟩, hKU⟩ := h.exists_subset_of_sInter_subset 𝒦' (h𝒦ne.image _) hdir'
      hprop' (Sum.inl '' U) (IsOpenEmbedding.inl.isOpenMap U hU) hsub'
    exact ⟨K, hK, (image_subset_image_iff Sum.inl_injective).1 hKU⟩
  · let 𝒦' : Set (Set (X ⊕ Y)) := (image Sum.inr) '' 𝒦
    have hdir' : DirectedOn (· ⊇ ·) 𝒦' := by
      rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
      obtain ⟨K₃, hK₃, h1, h2⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
      exact ⟨Sum.inr '' K₃, ⟨K₃, hK₃, rfl⟩, image_mono h1, image_mono h2⟩
    have hprop' : ∀ K' ∈ 𝒦', IsCompact K' ∧ IsSaturated K' := by
      rintro _ ⟨K, hK, rfl⟩
      exact ⟨(h𝒦 K hK).1.image continuous_inr, isSaturated_image_inr (h𝒦 K hK).2⟩
    have hsub' : ⋂₀ 𝒦' ⊆ Sum.inr '' U := by
      intro z hz
      obtain ⟨K₀, hK₀⟩ := h𝒦ne
      obtain ⟨y, _, rfl⟩ := hz (Sum.inr '' K₀) ⟨K₀, hK₀, rfl⟩
      refine ⟨y, hsub fun K hK ↦ ?_, rfl⟩
      obtain ⟨y', hy', hEq⟩ := hz (Sum.inr '' K) ⟨K, hK, rfl⟩
      exact Sum.inr_injective hEq ▸ hy'
    obtain ⟨_, ⟨K, hK, rfl⟩, hKU⟩ := h.exists_subset_of_sInter_subset 𝒦' (h𝒦ne.image _) hdir'
      hprop' (Sum.inr '' U) (IsOpenEmbedding.inr.isOpenMap U hU) hsub'
    exact ⟨K, hK, (image_subset_image_iff Sum.inr_injective).1 hKU⟩

/-- The disjoint sum of two sober spaces is sober. -/
instance [SoberSpace X] [SoberSpace Y] : SoberSpace (X ⊕ Y) where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    have hcov : F ⊆ range (Sum.inl : X → X ⊕ Y) ∪ range (Sum.inr : Y → X ⊕ Y) := by
      rw [range_inl_union_range_inr]; exact subset_univ _
    rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible) _ _
        IsClosedEmbedding.inl.isClosed_range IsClosedEmbedding.inr.isClosed_range hcov with
        hL | hR
    · have hEq : Sum.inl '' (Sum.inl ⁻¹' F) = F := by
        rw [image_preimage_eq_inter_range, inter_eq_left.2 hL]
      have hF₀irr : IsIrreducible (Sum.inl ⁻¹' F) := by
        refine ⟨?_, ?_⟩
        · obtain ⟨z, hz⟩ := hFirr.nonempty
          obtain ⟨x, rfl⟩ := hL hz
          exact ⟨x, hz⟩
        · rw [isPreirreducible_iff_isClosed_union_isClosed]
          intro Z₁ Z₂ hZ₁ hZ₂ hZcov
          have hcov' : F ⊆ Sum.inl '' Z₁ ∪ Sum.inl '' Z₂ := by
            rw [← hEq, ← image_union]; exact image_mono hZcov
          rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible) _ _
              (IsClosedEmbedding.inl.isClosedMap _ hZ₁) (IsClosedEmbedding.inl.isClosedMap _ hZ₂)
              hcov' with h1 | h2
          · exact Or.inl fun x hx ↦ by
              obtain ⟨x', hx', hEq'⟩ := h1 hx; exact Sum.inl_injective hEq' ▸ hx'
          · exact Or.inr fun x hx ↦ by
              obtain ⟨x', hx', hEq'⟩ := h2 hx; exact Sum.inl_injective hEq' ▸ hx'
      obtain ⟨x, hxgen⟩ := QuasiSober.sober hF₀irr (hFcl.preimage continuous_inl)
      refine ⟨Sum.inl x, ?_⟩
      rw [IsGenericPoint, ← image_singleton, IsClosedEmbedding.inl.closure_image_eq, hxgen.def, hEq]
    · have hEq : Sum.inr '' (Sum.inr ⁻¹' F) = F := by
        rw [image_preimage_eq_inter_range, inter_eq_left.2 hR]
      have hF₀irr : IsIrreducible (Sum.inr ⁻¹' F) := by
        refine ⟨?_, ?_⟩
        · obtain ⟨z, hz⟩ := hFirr.nonempty
          obtain ⟨y, rfl⟩ := hR hz
          exact ⟨y, hz⟩
        · rw [isPreirreducible_iff_isClosed_union_isClosed]
          intro Z₁ Z₂ hZ₁ hZ₂ hZcov
          have hcov' : F ⊆ Sum.inr '' Z₁ ∪ Sum.inr '' Z₂ := by
            rw [← hEq, ← image_union]; exact image_mono hZcov
          rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible) _ _
              (IsClosedEmbedding.inr.isClosedMap _ hZ₁) (IsClosedEmbedding.inr.isClosedMap _ hZ₂)
              hcov' with h1 | h2
          · exact Or.inl fun y hy ↦ by
              obtain ⟨y', hy', hEq'⟩ := h1 hy; exact Sum.inr_injective hEq' ▸ hy'
          · exact Or.inr fun y hy ↦ by
              obtain ⟨y', hy', hEq'⟩ := h2 hy; exact Sum.inr_injective hEq' ▸ hy'
      obtain ⟨y, hygen⟩ := QuasiSober.sober hF₀irr (hFcl.preimage continuous_inr)
      refine ⟨Sum.inr y, ?_⟩
      rw [IsGenericPoint, ← image_singleton, IsClosedEmbedding.inr.closure_image_eq, hygen.def, hEq]

/-- A disjoint sum is sober if and only if both summands are. -/
theorem soberSpace_sum_iff : SoberSpace (X ⊕ Y) ↔ SoberSpace X ∧ SoberSpace Y := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have := h.toQuasiSober
  have ⟨hT0X, hT0Y⟩ := t0Space_sum_iff.1 h.toT0Space
  exact ⟨{ toQuasiSober := (IsClosedEmbedding.inl (X := X) (Y := Y)).quasiSober,
           toT0Space := hT0X },
    { toQuasiSober := (IsClosedEmbedding.inr (X := X) (Y := Y)).quasiSober,
      toT0Space := hT0Y }⟩

private theorem isScottOpenSpec_sum_iff {U : Set (X ⊕ Y)} :
    IsScottOpenSpec U ↔ IsScottOpenSpec (Sum.inl ⁻¹' U) ∧ IsScottOpenSpec (Sum.inr ⁻¹' U) := by
  constructor
  · rintro ⟨hsat, hdir⟩
    have ⟨hsatL, hsatR⟩ := isSaturated_sum_iff.1 hsat
    refine ⟨⟨hsatL, fun D hDne hDdir s hs hsU ↦ ?_⟩, ⟨hsatR, fun D hDne hDdir s hs hsU ↦ ?_⟩⟩
    · have hD'dir : DirectedOn SpecLE (Sum.inl '' D : Set (X ⊕ Y)) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
        exact ⟨Sum.inl c, ⟨c, hc, rfl⟩, specLE_inl_inl_iff.2 hac, specLE_inl_inl_iff.2 hbc⟩
      have hlub : IsSpecLUB (Sum.inl '' D : Set (X ⊕ Y)) (Sum.inl s) :=
        ⟨by rintro _ ⟨d, hd, rfl⟩; exact specLE_inl_inl_iff.2 (hs.1 d hd),
          fun u hu ↦ by
            cases u with
            | inl u₀ => exact specLE_inl_inl_iff.2 (hs.2 u₀ fun d hd ↦
                specLE_inl_inl_iff.1 (hu _ ⟨d, hd, rfl⟩))
            | inr y =>
              obtain ⟨d₀, hd₀⟩ := hDne
              exact (not_specLE_inl_inr d₀ y (hu _ ⟨d₀, hd₀, rfl⟩)).elim⟩
      obtain ⟨_, ⟨d, hd, rfl⟩, hdU⟩ := hdir _ (hDne.image _) hD'dir (Sum.inl s) hlub hsU
      exact ⟨d, hd, hdU⟩
    · have hD'dir : DirectedOn SpecLE (Sum.inr '' D : Set (X ⊕ Y)) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
        exact ⟨Sum.inr c, ⟨c, hc, rfl⟩, specLE_inr_inr_iff.2 hac, specLE_inr_inr_iff.2 hbc⟩
      have hlub : IsSpecLUB (Sum.inr '' D : Set (X ⊕ Y)) (Sum.inr s) :=
        ⟨by rintro _ ⟨d, hd, rfl⟩; exact specLE_inr_inr_iff.2 (hs.1 d hd),
          fun u hu ↦ by
            cases u with
            | inl x =>
              obtain ⟨d₀, hd₀⟩ := hDne
              exact (not_specLE_inr_inl x d₀ (hu _ ⟨d₀, hd₀, rfl⟩)).elim
            | inr u₀ => exact specLE_inr_inr_iff.2 (hs.2 u₀ fun d hd ↦
                specLE_inr_inr_iff.1 (hu _ ⟨d, hd, rfl⟩))⟩
      obtain ⟨_, ⟨d, hd, rfl⟩, hdU⟩ := hdir _ (hDne.image _) hD'dir (Sum.inr s) hlub hsU
      exact ⟨d, hd, hdU⟩
  · rintro ⟨⟨hsatL, hdirL⟩, ⟨hsatR, hdirR⟩⟩
    refine ⟨isSaturated_sum_iff.2 ⟨hsatL, hsatR⟩, fun D hDne hDdir s hs hsU ↦ ?_⟩
    rcases directedOn_sum_cases hDne hDdir with
      ⟨D₁, hD₁ne, hD₁dir, rfl⟩ | ⟨D₂, hD₂ne, hD₂dir, rfl⟩
    · cases s with
      | inl s₀ =>
        have hlub : IsSpecLUB D₁ s₀ :=
          ⟨fun d hd ↦ specLE_inl_inl_iff.1 (hs.1 _ ⟨d, hd, rfl⟩),
            fun u hu ↦ specLE_inl_inl_iff.1 (hs.2 (Sum.inl u) fun z hz ↦ by
              obtain ⟨d, hd, rfl⟩ := hz; exact specLE_inl_inl_iff.2 (hu d hd))⟩
        obtain ⟨d, hd, hdU⟩ := hdirL D₁ hD₁ne hD₁dir s₀ hlub hsU
        exact ⟨Sum.inl d, ⟨d, hd, rfl⟩, hdU⟩
      | inr y =>
        obtain ⟨d₀, hd₀⟩ := hD₁ne
        exact (not_specLE_inl_inr d₀ y (hs.1 _ ⟨d₀, hd₀, rfl⟩)).elim
    · cases s with
      | inl x =>
        obtain ⟨d₀, hd₀⟩ := hD₂ne
        exact (not_specLE_inr_inl x d₀ (hs.1 _ ⟨d₀, hd₀, rfl⟩)).elim
      | inr s₀ =>
        have hlub : IsSpecLUB D₂ s₀ :=
          ⟨fun d hd ↦ specLE_inr_inr_iff.1 (hs.1 _ ⟨d, hd, rfl⟩),
            fun u hu ↦ specLE_inr_inr_iff.1 (hs.2 (Sum.inr u) fun z hz ↦ by
              obtain ⟨d, hd, rfl⟩ := hz; exact specLE_inr_inr_iff.2 (hu d hd))⟩
        obtain ⟨d, hd, hdU⟩ := hdirR D₂ hD₂ne hD₂dir s₀ hlub hsU
        exact ⟨Sum.inr d, ⟨d, hd, rfl⟩, hdU⟩

/-- The disjoint sum of two spaces with the Scott topology has the Scott topology. -/
instance [ScottTopologySpace X] [ScottTopologySpace Y] : ScottTopologySpace (X ⊕ Y) where
  isOpen_iff_isScottOpenSpec U := by
    rw [isOpen_sum_iff, isScottOpenSpec_sum_iff, ScottTopologySpace.isOpen_iff_isScottOpenSpec,
      ScottTopologySpace.isOpen_iff_isScottOpenSpec]

/-- A disjoint sum has the Scott topology if and only if both summands do. -/
theorem scottTopologySpace_sum_iff :
    ScottTopologySpace (X ⊕ Y) ↔ ScottTopologySpace X ∧ ScottTopologySpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun U ↦ ?_⟩, ⟨fun U ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have hopen : IsOpen U ↔ IsOpen (Sum.inl '' U : Set (X ⊕ Y)) :=
      ⟨IsOpenEmbedding.inl.isOpenMap U, fun hU ↦ by
        simpa [preimage_image_eq _ Sum.inl_injective] using hU.preimage continuous_inl⟩
    rw [hopen, h.isOpen_iff_isScottOpenSpec, isScottOpenSpec_sum_iff,
      preimage_image_eq _ Sum.inl_injective, preimage_inr_image_inl]
    exact ⟨And.left, fun hU ↦ ⟨hU, IsOpen.isSaturated isOpen_empty, fun _ _ _ _ _ h ↦ h.elim⟩⟩
  · have hopen : IsOpen U ↔ IsOpen (Sum.inr '' U : Set (X ⊕ Y)) :=
      ⟨IsOpenEmbedding.inr.isOpenMap U, fun hU ↦ by
        simpa [preimage_image_eq _ Sum.inr_injective] using hU.preimage continuous_inr⟩
    rw [hopen, h.isOpen_iff_isScottOpenSpec, isScottOpenSpec_sum_iff,
      preimage_inl_image_inr, preimage_image_eq _ Sum.inr_injective]
    exact ⟨And.right, fun hU ↦ ⟨⟨IsOpen.isSaturated isOpen_empty, fun _ _ _ _ _ h ↦ h.elim⟩, hU⟩⟩

/-- The disjoint sum of two $B$-spaces is a $B$-space. -/
instance [BSpace X] [BSpace Y] : BSpace (X ⊕ Y) where
  exists_open_saturation U hU z hz := by
    cases z with
    | inl x =>
      obtain ⟨y, hyU, hopen, hxy⟩ :=
        BSpace.exists_open_saturation (Sum.inl ⁻¹' U) (hU.preimage continuous_inl) x hz
      refine ⟨Sum.inl y, hyU, ?_, ?_⟩
      · rw [saturation_inl_singleton]; exact IsOpenEmbedding.inl.isOpenMap _ hopen
      · rw [saturation_inl_singleton]; exact ⟨x, hxy, rfl⟩
    | inr y =>
      obtain ⟨w, hwU, hopen, hyw⟩ :=
        BSpace.exists_open_saturation (Sum.inr ⁻¹' U) (hU.preimage continuous_inr) y hz
      refine ⟨Sum.inr w, hwU, ?_, ?_⟩
      · rw [saturation_inr_singleton]; exact IsOpenEmbedding.inr.isOpenMap _ hopen
      · rw [saturation_inr_singleton]; exact ⟨y, hyw, rfl⟩

/-- A disjoint sum is a $B$-space if and only if both summands are. -/
theorem bSpace_sum_iff : BSpace (X ⊕ Y) ↔ BSpace X ∧ BSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun U hU x hx ↦ ?_⟩, ⟨fun U hU y hy ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨z, hz, hopen, hxz⟩ :=
      h.exists_open_saturation (Sum.inl '' U) (IsOpenEmbedding.inl.isOpenMap U hU)
        (Sum.inl x) ⟨x, hx, rfl⟩
    obtain ⟨y, hyU, rfl⟩ := hz
    rw [saturation_inl_singleton] at hopen hxz
    obtain ⟨x', hx', hEq⟩ := hxz
    refine ⟨y, hyU, ?_, Sum.inl_injective hEq ▸ hx'⟩
    simpa [preimage_image_eq _ Sum.inl_injective] using hopen.preimage continuous_inl
  · obtain ⟨z, hz, hopen, hyz⟩ :=
      h.exists_open_saturation (Sum.inr '' U) (IsOpenEmbedding.inr.isOpenMap U hU)
        (Sum.inr y) ⟨y, hy, rfl⟩
    obtain ⟨w, hwU, rfl⟩ := hz
    rw [saturation_inr_singleton] at hopen hyz
    obtain ⟨y', hy', hEq⟩ := hyz
    refine ⟨w, hwU, ?_, Sum.inr_injective hEq ▸ hy'⟩
    simpa [preimage_image_eq _ Sum.inr_injective] using hopen.preimage continuous_inr

/-- The disjoint sum of two $C$-spaces is a $C$-space. -/
instance [CSpace X] [CSpace Y] : CSpace (X ⊕ Y) where
  exists_mem_interior_saturation U hU z hz := by
    cases z with
    | inl x =>
      obtain ⟨y, hyU, hxint⟩ :=
        CSpace.exists_mem_interior_saturation (Sum.inl ⁻¹' U) (hU.preimage continuous_inl) x hz
      refine ⟨Sum.inl y, hyU, ?_⟩
      rw [saturation_inl_singleton, ← isOpenEmbedding_image_interior IsOpenEmbedding.inl]
      exact ⟨x, hxint, rfl⟩
    | inr y =>
      obtain ⟨w, hwU, hyint⟩ :=
        CSpace.exists_mem_interior_saturation (Sum.inr ⁻¹' U) (hU.preimage continuous_inr) y hz
      refine ⟨Sum.inr w, hwU, ?_⟩
      rw [saturation_inr_singleton, ← isOpenEmbedding_image_interior IsOpenEmbedding.inr]
      exact ⟨y, hyint, rfl⟩

/-- A disjoint sum is a $C$-space if and only if both summands are. -/
theorem cSpace_sum_iff : CSpace (X ⊕ Y) ↔ CSpace X ∧ CSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun U hU x hx ↦ ?_⟩, ⟨fun U hU y hy ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨z, hz, hxint⟩ :=
      h.exists_mem_interior_saturation (Sum.inl '' U) (IsOpenEmbedding.inl.isOpenMap U hU)
        (Sum.inl x) ⟨x, hx, rfl⟩
    obtain ⟨y, hyU, rfl⟩ := hz
    rw [saturation_inl_singleton, ← isOpenEmbedding_image_interior IsOpenEmbedding.inl] at hxint
    obtain ⟨x', hx', hEq⟩ := hxint
    exact ⟨y, hyU, Sum.inl_injective hEq ▸ hx'⟩
  · obtain ⟨z, hz, hyint⟩ :=
      h.exists_mem_interior_saturation (Sum.inr '' U) (IsOpenEmbedding.inr.isOpenMap U hU)
        (Sum.inr y) ⟨y, hy, rfl⟩
    obtain ⟨w, hwU, rfl⟩ := hz
    rw [saturation_inr_singleton, ← isOpenEmbedding_image_interior IsOpenEmbedding.inr] at hyint
    obtain ⟨y', hy', hEq⟩ := hyint
    exact ⟨w, hwU, Sum.inr_injective hEq ▸ hy'⟩

/-- The disjoint sum of two core-compact spaces is core-compact. -/
instance [CoreCompactSpace X] [CoreCompactSpace Y] : CoreCompactSpace (X ⊕ Y) where
  exists_wayBelowOpen U hU z hz := by
    cases z with
    | inl x =>
      obtain ⟨V, hV, hxV, hVU, hwb⟩ :=
        CoreCompactSpace.exists_wayBelowOpen (Sum.inl ⁻¹' U) (hU.preimage continuous_inl) x hz
      refine ⟨Sum.inl '' V, IsOpenEmbedding.inl.isOpenMap V hV, ⟨x, hxV, rfl⟩,
        image_subset_iff.2 hVU, fun 𝒰 h𝒰 hcov ↦ ?_⟩
      let 𝒰' : Set (Set X) := (preimage Sum.inl) '' 𝒰
      have hcov' : Sum.inl ⁻¹' U ⊆ ⋃₀ 𝒰' := fun a ha ↦ by
        obtain ⟨W, hW, haW⟩ := mem_sUnion.1 (hcov ha)
        exact mem_sUnion.2 ⟨Sum.inl ⁻¹' W, ⟨W, hW, rfl⟩, haW⟩
      obtain ⟨ℱ', hℱ'sub, hℱ'fin, hVcov⟩ :=
        hwb 𝒰' (by rintro _ ⟨W, hW, rfl⟩; exact (h𝒰 W hW).preimage continuous_inl) hcov'
      have hchoose : ∀ A : ℱ', ∃ W ∈ 𝒰, Sum.inl ⁻¹' W = A.val := fun A ↦ hℱ'sub A.property
      choose W hW𝒰 hWeq using hchoose
      have : Finite ℱ' := hℱ'fin.to_subtype
      refine ⟨range W, by rintro _ ⟨A, rfl⟩; exact hW𝒰 A, finite_range W, ?_⟩
      rintro _ ⟨a, haV, rfl⟩
      obtain ⟨A, hAℱ, haA⟩ := mem_sUnion.1 (hVcov haV)
      refine mem_sUnion.2 ⟨W ⟨A, hAℱ⟩, mem_range_self _, ?_⟩
      change a ∈ Sum.inl ⁻¹' W ⟨A, hAℱ⟩
      rwa [hWeq ⟨A, hAℱ⟩]
    | inr y =>
      obtain ⟨V, hV, hyV, hVU, hwb⟩ :=
        CoreCompactSpace.exists_wayBelowOpen (Sum.inr ⁻¹' U) (hU.preimage continuous_inr) y hz
      refine ⟨Sum.inr '' V, IsOpenEmbedding.inr.isOpenMap V hV, ⟨y, hyV, rfl⟩,
        image_subset_iff.2 hVU, fun 𝒰 h𝒰 hcov ↦ ?_⟩
      let 𝒰' : Set (Set Y) := (preimage Sum.inr) '' 𝒰
      have hcov' : Sum.inr ⁻¹' U ⊆ ⋃₀ 𝒰' := fun a ha ↦ by
        obtain ⟨W, hW, haW⟩ := mem_sUnion.1 (hcov ha)
        exact mem_sUnion.2 ⟨Sum.inr ⁻¹' W, ⟨W, hW, rfl⟩, haW⟩
      obtain ⟨ℱ', hℱ'sub, hℱ'fin, hVcov⟩ :=
        hwb 𝒰' (by rintro _ ⟨W, hW, rfl⟩; exact (h𝒰 W hW).preimage continuous_inr) hcov'
      have hchoose : ∀ A : ℱ', ∃ W ∈ 𝒰, Sum.inr ⁻¹' W = A.val := fun A ↦ hℱ'sub A.property
      choose W hW𝒰 hWeq using hchoose
      have : Finite ℱ' := hℱ'fin.to_subtype
      refine ⟨range W, by rintro _ ⟨A, rfl⟩; exact hW𝒰 A, finite_range W, ?_⟩
      rintro _ ⟨a, haV, rfl⟩
      obtain ⟨A, hAℱ, haA⟩ := mem_sUnion.1 (hVcov haV)
      refine mem_sUnion.2 ⟨W ⟨A, hAℱ⟩, mem_range_self _, ?_⟩
      change a ∈ Sum.inr ⁻¹' W ⟨A, hAℱ⟩
      rwa [hWeq ⟨A, hAℱ⟩]

/-- A disjoint sum is core-compact if and only if both summands are. -/
theorem coreCompactSpace_sum_iff :
    CoreCompactSpace (X ⊕ Y) ↔ CoreCompactSpace X ∧ CoreCompactSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun U hU x hx ↦ ?_⟩, ⟨fun U hU y hy ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · obtain ⟨V, hV, hxV, hVU, hwb⟩ :=
      h.exists_wayBelowOpen (Sum.inl '' U) (IsOpenEmbedding.inl.isOpenMap U hU)
        (Sum.inl x) ⟨x, hx, rfl⟩
    refine ⟨Sum.inl ⁻¹' V, hV.preimage continuous_inl, hxV, ?_, fun 𝒰 h𝒰 hcov ↦ ?_⟩
    · intro a ha; obtain ⟨a', ha', hEq⟩ := hVU ha; exact Sum.inl_injective hEq ▸ ha'
    · let 𝒰' : Set (Set (X ⊕ Y)) := (image Sum.inl) '' 𝒰
      have hcov' : Sum.inl '' U ⊆ ⋃₀ 𝒰' := by
        rintro _ ⟨a, haU, rfl⟩
        obtain ⟨W, hW𝒰, haW⟩ := mem_sUnion.1 (hcov haU)
        exact mem_sUnion.2 ⟨Sum.inl '' W, ⟨W, hW𝒰, rfl⟩, ⟨a, haW, rfl⟩⟩
      obtain ⟨ℱ', hℱ'sub, hℱ'fin, hVcov⟩ :=
        hwb 𝒰' (by rintro _ ⟨W, hW, rfl⟩; exact IsOpenEmbedding.inl.isOpenMap W (h𝒰 W hW)) hcov'
      refine ⟨(preimage Sum.inl) '' ℱ', ?_, hℱ'fin.image _, fun a haV ↦ ?_⟩
      · rintro _ ⟨A, hA, rfl⟩
        obtain ⟨W, hW, rfl⟩ := hℱ'sub hA
        simpa [preimage_image_eq _ Sum.inl_injective] using hW
      · obtain ⟨A, hAℱ, haA⟩ := mem_sUnion.1 (hVcov haV)
        exact mem_sUnion.2 ⟨Sum.inl ⁻¹' A, ⟨A, hAℱ, rfl⟩, haA⟩
  · obtain ⟨V, hV, hyV, hVU, hwb⟩ :=
      h.exists_wayBelowOpen (Sum.inr '' U) (IsOpenEmbedding.inr.isOpenMap U hU)
        (Sum.inr y) ⟨y, hy, rfl⟩
    refine ⟨Sum.inr ⁻¹' V, hV.preimage continuous_inr, hyV, ?_, fun 𝒰 h𝒰 hcov ↦ ?_⟩
    · intro a ha; obtain ⟨a', ha', hEq⟩ := hVU ha; exact Sum.inr_injective hEq ▸ ha'
    · let 𝒰' : Set (Set (X ⊕ Y)) := (image Sum.inr) '' 𝒰
      have hcov' : Sum.inr '' U ⊆ ⋃₀ 𝒰' := by
        rintro _ ⟨a, haU, rfl⟩
        obtain ⟨W, hW𝒰, haW⟩ := mem_sUnion.1 (hcov haU)
        exact mem_sUnion.2 ⟨Sum.inr '' W, ⟨W, hW𝒰, rfl⟩, ⟨a, haW, rfl⟩⟩
      obtain ⟨ℱ', hℱ'sub, hℱ'fin, hVcov⟩ :=
        hwb 𝒰' (by rintro _ ⟨W, hW, rfl⟩; exact IsOpenEmbedding.inr.isOpenMap W (h𝒰 W hW)) hcov'
      refine ⟨(preimage Sum.inr) '' ℱ', ?_, hℱ'fin.image _, fun a haV ↦ ?_⟩
      · rintro _ ⟨A, hA, rfl⟩
        obtain ⟨W, hW, rfl⟩ := hℱ'sub hA
        simpa [preimage_image_eq _ Sum.inr_injective] using hW
      · obtain ⟨A, hAℱ, haA⟩ := mem_sUnion.1 (hVcov haV)
        exact mem_sUnion.2 ⟨Sum.inr ⁻¹' A, ⟨A, hAℱ, rfl⟩, haA⟩

/-- The disjoint sum of two spaces with a basis of compact open sets has one. -/
instance [PrespectralSpace X] [PrespectralSpace Y] : PrespectralSpace (X ⊕ Y) where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun z U hz hU ↦ ?_
    cases z with
    | inl x =>
      obtain ⟨K, ⟨hKo, hKc⟩, hxK, hKU⟩ :=
        (PrespectralSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
          (show x ∈ Sum.inl ⁻¹' U from hz) (hU.preimage continuous_inl)
      exact ⟨Sum.inl '' K, ⟨IsOpenEmbedding.inl.isOpenMap K hKo, hKc.image continuous_inl⟩,
        ⟨x, hxK, rfl⟩, image_subset_iff.2 hKU⟩
    | inr y =>
      obtain ⟨K, ⟨hKo, hKc⟩, hyK, hKU⟩ :=
        (PrespectralSpace.isTopologicalBasis (X := Y)).exists_subset_of_mem_open
          (show y ∈ Sum.inr ⁻¹' U from hz) (hU.preimage continuous_inr)
      exact ⟨Sum.inr '' K, ⟨IsOpenEmbedding.inr.isOpenMap K hKo, hKc.image continuous_inr⟩,
        ⟨y, hyK, rfl⟩, image_subset_iff.2 hKU⟩

/-- A disjoint sum has a basis of compact open sets if and only if both summands do. -/
theorem prespectralSpace_sum_iff :
    PrespectralSpace (X ⊕ Y) ↔ PrespectralSpace X ∧ PrespectralSpace Y :=
  ⟨fun _ ↦ ⟨PrespectralSpace.of_isClosedEmbedding _ (IsClosedEmbedding.inl (X := X) (Y := Y)),
      PrespectralSpace.of_isClosedEmbedding _ (IsClosedEmbedding.inr (X := X) (Y := Y))⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- The disjoint sum of two coherent spaces is coherent. -/
instance [CoherentSpace X] [CoherentSpace Y] : CoherentSpace (X ⊕ Y) where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    rw [isCompact_sum_iff] at hK₁ hK₂ ⊢
    rw [isSaturated_sum_iff] at hS₁ hS₂
    exact ⟨CoherentSpace.isCompact_inter _ _ hK₁.1 hS₁.1 hK₂.1 hS₂.1,
      CoherentSpace.isCompact_inter _ _ hK₁.2 hS₁.2 hK₂.2 hS₂.2⟩

/-- A disjoint sum is coherent if and only if both summands are. -/
theorem coherentSpace_sum_iff : CoherentSpace (X ⊕ Y) ↔ CoherentSpace X ∧ CoherentSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun K₁ K₂ hK₁ hS₁ hK₂ hS₂ ↦ ?_⟩, ⟨fun K₁ K₂ hK₁ hS₁ hK₂ hS₂ ↦ ?_⟩⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
  · have hc := h.isCompact_inter (Sum.inl '' K₁) (Sum.inl '' K₂) (hK₁.image continuous_inl)
      (isSaturated_image_inl hS₁) (hK₂.image continuous_inl) (isSaturated_image_inl hS₂)
    rw [← image_inter Sum.inl_injective] at hc
    exact IsEmbedding.inl.isInducing.isCompact_iff.2 hc
  · have hc := h.isCompact_inter (Sum.inr '' K₁) (Sum.inr '' K₂) (hK₁.image continuous_inr)
      (isSaturated_image_inr hS₁) (hK₂.image continuous_inr) (isSaturated_image_inr hS₂)
    rw [← image_inter Sum.inr_injective] at hc
    exact IsEmbedding.inr.isInducing.isCompact_iff.2 hc

/-- The disjoint sum of two Noetherian spaces is Noetherian. -/
instance [NoetherianSpace X] [NoetherianSpace Y] : NoetherianSpace (X ⊕ Y) :=
  noetherianSpace_iff_isCompact.2 fun _ ↦
    isCompact_sum_iff.2 ⟨NoetherianSpace.isCompact _, NoetherianSpace.isCompact _⟩

/-- A disjoint sum is Noetherian if and only if both summands are. -/
theorem noetherianSpace_sum_iff :
    NoetherianSpace (X ⊕ Y) ↔ NoetherianSpace X ∧ NoetherianSpace Y :=
  ⟨fun _ ↦ ⟨(IsEmbedding.inl (Y := Y)).isInducing.noetherianSpace,
      (IsEmbedding.inr (X := X)).isInducing.noetherianSpace⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- The disjoint sum of two KC spaces is KC. -/
instance [KCSpace X] [KCSpace Y] : KCSpace (X ⊕ Y) where
  isClosed_of_isCompact K hK := by
    rw [isCompact_sum_iff] at hK
    rw [isClosed_sum_iff]
    exact ⟨KCSpace.isClosed_of_isCompact _ hK.1, KCSpace.isClosed_of_isCompact _ hK.2⟩

/-- A disjoint sum is KC if and only if both summands are. -/
theorem kcSpace_sum_iff : KCSpace (X ⊕ Y) ↔ KCSpace X ∧ KCSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun K hK ↦ ?_⟩, ⟨fun K hK ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have hcl := h.isClosed_of_isCompact (Sum.inl '' K) (hK.image continuous_inl)
    simpa [preimage_image_eq _ Sum.inl_injective] using hcl.preimage continuous_inl
  · have hcl := h.isClosed_of_isCompact (Sum.inr '' K) (hK.image continuous_inr)
    simpa [preimage_image_eq _ Sum.inr_injective] using hcl.preimage continuous_inr

/-- The disjoint sum of two locally compact spaces is locally compact. -/
instance [LocallyCompactSpace X] [LocallyCompactSpace Y] : LocallyCompactSpace (X ⊕ Y) where
  local_compact_nhds z n hn := by
    cases z with
    | inl x =>
      rw [nhds_inl, mem_map] at hn
      obtain ⟨K, hKx, hKn, hKc⟩ := LocallyCompactSpace.local_compact_nhds x _ hn
      exact ⟨Sum.inl '' K, by rw [nhds_inl]; exact image_mem_map hKx, image_subset_iff.2 hKn,
        hKc.image continuous_inl⟩
    | inr y =>
      rw [nhds_inr, mem_map] at hn
      obtain ⟨K, hKy, hKn, hKc⟩ := LocallyCompactSpace.local_compact_nhds y _ hn
      exact ⟨Sum.inr '' K, by rw [nhds_inr]; exact image_mem_map hKy, image_subset_iff.2 hKn,
        hKc.image continuous_inr⟩

/-- A disjoint sum is locally compact if and only if both summands are. -/
theorem locallyCompactSpace_sum_iff :
    LocallyCompactSpace (X ⊕ Y) ↔ LocallyCompactSpace X ∧ LocallyCompactSpace Y :=
  ⟨fun _ ↦ ⟨(IsOpenEmbedding.inl (Y := Y)).locallyCompactSpace,
      (IsOpenEmbedding.inr (X := X)).locallyCompactSpace⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A disjoint sum is Alexandrov if and only if both summands are. -/
theorem alexandrovDiscrete_sum_iff :
    AlexandrovDiscrete (X ⊕ Y) ↔ AlexandrovDiscrete X ∧ AlexandrovDiscrete Y :=
  ⟨fun _ ↦ ⟨(IsEmbedding.inl (Y := Y)).isInducing.alexandrovDiscrete,
      (IsEmbedding.inr (X := X)).isInducing.alexandrovDiscrete⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

end Sum

/-! ### Open extensions (`OpenExtension X`) -/

namespace OpenExtension

section Counting

variable {X : Type u}

/-- The open extension of a finite type is finite. -/
instance [Finite X] : Finite (OpenExtension X) :=
  inferInstanceAs (Finite (Option X))

/-- The open extension of `X` is finite if and only if `X` is finite. -/
theorem finite_iff : Finite (OpenExtension X) ↔ Finite X :=
  ⟨fun _ ↦ Finite.of_injective some some_injective, fun _ ↦ inferInstance⟩

end Counting

section Transfers

variable {X : Type u} [TopologicalSpace X]

private theorem specLE_point (z : OpenExtension X) : SpecLE point z :=
  specLE_iff_specializes.2 (specializes_point z)

private theorem not_specLE_some_point (x : X) : ¬SpecLE (some x) point := by
  rw [specLE_iff_specializes, point_specializes_iff]
  exact some_ne_point x

private theorem specLE_some_some_iff {x y : X} : SpecLE (some x) (some y) ↔ SpecLE x y := by
  rw [specLE_iff_specializes, specLE_iff_specializes]
  exact some_specializes_some_iff

private theorem saturation_singleton_point :
    saturation ({point} : Set (OpenExtension X)) = univ := by
  ext z
  simp [saturation_singleton_eq, specLE_point]

omit [TopologicalSpace X] in
private theorem preimage_some_insert_point (s : Set (OpenExtension X)) :
    some ⁻¹' insert point s = some ⁻¹' s := by
  ext; simp

private theorem saturation_singleton_some (x : X) :
    saturation ({some x} : Set (OpenExtension X)) = some '' saturation ({x} : Set X) := by
  ext z
  simp only [saturation_singleton_eq, mem_ofPred_eq, mem_image]
  cases z with
  | point =>
    exact ⟨fun h ↦ (not_specLE_some_point x h).elim,
      by rintro ⟨_, _, h⟩; exact (some_ne_point _ h).elim⟩
  | coe y =>
    simp [specLE_some_some_iff]

private theorem isSaturated_iff {S : Set (OpenExtension X)} :
    IsSaturated S ↔ (point ∈ S → S = univ) ∧ IsSaturated (some ⁻¹' S) := by
  simp only [isSaturated_iff_forall_specLE]
  constructor
  · intro h
    refine ⟨fun hp ↦ eq_univ_of_forall fun z ↦ h point hp z (specLE_point z),
      fun x hx y hxy ↦ h (some x) hx (some y) (specLE_some_some_iff.2 hxy)⟩
  · rintro ⟨hp, hX⟩ a ha b hab
    cases a with
    | point => rw [hp ha]; trivial
    | coe x =>
      cases b with
      | point => exact (not_specLE_some_point x hab).elim
      | coe y => exact hX x ha y (specLE_some_some_iff.1 hab)

private theorem isCompact_of_point_mem {K : Set (OpenExtension X)} (hp : point ∈ K) :
    IsCompact K := by
  refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hp)
  refine ⟨{i}, fun z _ ↦ mem_biUnion (Finset.mem_singleton_self i) ?_⟩
  rw [eq_univ_of_isOpen_of_point_mem (hU i) hi]
  trivial

private theorem isCompact_iff_of_point_notMem {K : Set (OpenExtension X)} (hp : point ∉ K) :
    IsCompact K ↔ IsCompact (some ⁻¹' K) := by
  conv_lhs => rw [← image_some_preimage_some hp]
  exact (isEmbedding_some.isInducing.isCompact_iff).symm

/-- The open extension of a $T_D$ space is $T_D$. -/
instance [TDSpace X] : TDSpace (OpenExtension X) where
  isLocallyClosed_singleton
    | .point => (isClosed_singleton_point (X := X)).isLocallyClosed
    | (x : X) => by
      obtain ⟨U, F, hU, hF, hEq⟩ := TDSpace.isLocallyClosed_singleton x
      refine ⟨some '' U, insert point (some '' F), isOpen_image_some hU,
        isClosed_iff.2 ⟨by rw [preimage_some_insert_point, preimage_some_image_some]; exact hF,
          fun _ ↦ mem_insert _ _⟩, ?_⟩
      ext z
      cases z with
      | point => simp
      | coe y =>
        simp only [mem_inter_iff, mem_image, some_inj, exists_eq_right, mem_insert_iff,
          some_ne_point, false_or, mem_singleton_iff]
        have := Set.ext_iff.1 hEq y
        simpa only [mem_inter_iff, mem_singleton_iff] using this

/-- The open extension of `X` is $T_D$ if and only if `X` is $T_D$. -/
theorem tdSpace_iff : TDSpace (OpenExtension X) ↔ TDSpace X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hpre := (h.isLocallyClosed_singleton (some x)).preimage continuous_some
  convert hpre using 1
  ext y; simp

/-- The open extension of a $d$-space is a $d$-space. -/
instance [DSpace X] : DSpace (OpenExtension X) := by
  have : T0Space X := DSpace.t0
  refine ⟨inferInstance, fun D hDne hDdir ↦ ?_⟩
  by_cases hX : (some ⁻¹' D).Nonempty
  · have hD₀dir : DirectedOn SpecLE (some ⁻¹' D) := by
      intro a ha b hb
      obtain ⟨c, hc, hac, hbc⟩ := hDdir _ ha _ hb
      cases c with
      | point => exact (not_specLE_some_point a hac).elim
      | coe c₀ => exact ⟨c₀, hc, specLE_some_some_iff.1 hac, specLE_some_some_iff.1 hbc⟩
    obtain ⟨s, hs, hscl⟩ := DSpace.exists_lub_and_mem_closure (some ⁻¹' D) hX hD₀dir
    refine ⟨some s, ⟨fun d hd ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
    · cases d with
      | point => exact specLE_point _
      | coe x => exact specLE_some_some_iff.2 (hs.1 x hd)
    · cases u with
      | point =>
        obtain ⟨x₀, hx₀⟩ := hX
        exact (not_specLE_some_point x₀ (hu (some x₀) hx₀)).elim
      | coe u₀ =>
        exact specLE_some_some_iff.2 (hs.2 u₀ fun x hx ↦ specLE_some_some_iff.1 (hu (some x) hx))
    · have h1 := image_closure_subset_closure_image continuous_some ⟨s, hscl, rfl⟩
      exact closure_mono (image_preimage_subset some D) h1
  · rw [Set.not_nonempty_iff_eq_empty] at hX
    have hDpt : D = {point} := by
      ext z
      cases z with
      | point =>
        simp only [mem_singleton_iff, iff_true]
        obtain ⟨w, hw⟩ := hDne
        cases w with
        | point => exact hw
        | coe x => exact ((eq_empty_iff_forall_notMem.1 hX x) hw).elim
      | coe x =>
        simp only [mem_singleton_iff, some_ne_point, iff_false]
        exact eq_empty_iff_forall_notMem.1 hX x
    subst hDpt
    exact ⟨point, ⟨fun d hd ↦ (mem_singleton_iff.1 hd) ▸ specLE_point _, fun u _ ↦ specLE_point u⟩,
      subset_closure rfl⟩

/-- The open extension of `X` is a $d$-space if and only if `X` is a $d$-space. -/
theorem dSpace_iff : DSpace (OpenExtension X) ↔ DSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hT0X : T0Space X := t0Space_iff.1 h.t0
  refine ⟨hT0X, fun D hDne hDdir ↦ ?_⟩
  have hD'dir : DirectedOn SpecLE (some '' D) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
    exact ⟨some c, ⟨c, hc, rfl⟩, specLE_some_some_iff.2 hac, specLE_some_some_iff.2 hbc⟩
  obtain ⟨s, hs, hscl⟩ := h.exists_lub_and_mem_closure (some '' D) (hDne.image _) hD'dir
  cases s with
  | point =>
    obtain ⟨d₀, hd₀⟩ := hDne
    exact (not_specLE_some_point d₀ (hs.1 _ ⟨d₀, hd₀, rfl⟩)).elim
  | coe s₀ =>
    refine ⟨s₀, ⟨fun d hd ↦ specLE_some_some_iff.1 (hs.1 _ ⟨d, hd, rfl⟩), fun u hu ↦ ?_⟩, ?_⟩
    · exact specLE_some_some_iff.1 (hs.2 (some u) fun z hz ↦ by
        obtain ⟨d, hd, rfl⟩ := hz; exact specLE_some_some_iff.2 (hu d hd))
    · have hcl := isOpenMap_some.preimage_closure_eq_closure_preimage continuous_some (some '' D)
      rw [preimage_some_image_some] at hcl
      exact hcl ▸ hscl

/-- The open extension of a well-filtered space is well-filtered. -/
instance [WellFilteredSpace X] : WellFilteredSpace (OpenExtension X) where
  exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub := by
    by_cases hpU : point ∈ U
    · obtain ⟨K₀, hK₀⟩ := h𝒦ne
      exact ⟨K₀, hK₀, (eq_univ_of_isOpen_of_point_mem hU hpU).symm ▸ subset_univ K₀⟩
    · have hnotall : ¬(∀ K ∈ 𝒦, point ∈ K) := fun hall ↦ hpU (hsub hall)
      push Not at hnotall
      obtain ⟨K₀, hK₀, hpK₀⟩ := hnotall
      let 𝒦' : Set (Set (OpenExtension X)) := {K ∈ 𝒦 | K ⊆ K₀}
      have h𝒦'ne : 𝒦'.Nonempty := ⟨K₀, hK₀, subset_rfl⟩
      have h𝒦'dir : DirectedOn (· ⊇ ·) 𝒦' := by
        intro K₁ hK₁ K₂ hK₂
        obtain ⟨K₃, hK₃, h31, h32⟩ := h𝒦dir K₁ hK₁.1 K₂ hK₂.1
        exact ⟨K₃, ⟨hK₃, h31.trans hK₁.2⟩, h31, h32⟩
      have hInterEq : ⋂₀ 𝒦' = ⋂₀ 𝒦 := by
        refine subset_antisymm (fun z hz K hK ↦ ?_) (sInter_subset_sInter fun _ h ↦ h.1)
        obtain ⟨K', hK', h'K, h'K₀⟩ := h𝒦dir K hK K₀ hK₀
        exact h'K (hz K' ⟨hK', h'K₀⟩)
      let 𝒦₀ : Set (Set X) := (preimage some) '' 𝒦'
      have h𝒦₀dir : DirectedOn (· ⊇ ·) 𝒦₀ := by
        rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
        obtain ⟨K₃, hK₃, h31, h32⟩ := h𝒦'dir K₁ hK₁ K₂ hK₂
        exact ⟨some ⁻¹' K₃, ⟨K₃, hK₃, rfl⟩, preimage_mono h31, preimage_mono h32⟩
      have h𝒦₀prop : ∀ C ∈ 𝒦₀, IsCompact C ∧ IsSaturated C := by
        rintro _ ⟨K, hK, rfl⟩
        have hpK : point ∉ K := fun hp ↦ hpK₀ (hK.2 hp)
        exact ⟨(isCompact_iff_of_point_notMem hpK).1 (h𝒦 K hK.1).1,
          (isSaturated_iff.1 (h𝒦 K hK.1).2).2⟩
      have hsub₀ : ⋂₀ 𝒦₀ ⊆ some ⁻¹' U := fun x hx ↦ by
        have hx' : some x ∈ ⋂₀ 𝒦' := fun K hK ↦ hx (some ⁻¹' K) ⟨K, hK, rfl⟩
        rw [hInterEq] at hx'
        exact hsub hx'
      obtain ⟨_, ⟨K, hK, rfl⟩, hKU⟩ := WellFilteredSpace.exists_subset_of_sInter_subset
        𝒦₀ (h𝒦'ne.image _) h𝒦₀dir h𝒦₀prop (some ⁻¹' U) hU.1 hsub₀
      have hpK : point ∉ K := fun hp ↦ hpK₀ (hK.2 hp)
      refine ⟨K, hK.1, ?_⟩
      rw [← image_some_preimage_some hpK]
      exact image_subset_iff.2 hKU

/-- The open extension of `X` is well-filtered if and only if `X` is well-filtered. -/
theorem wellFilteredSpace_iff : WellFilteredSpace (OpenExtension X) ↔ WellFilteredSpace X := by
  refine ⟨fun h ↦ ⟨fun 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub ↦ ?_⟩, fun _ ↦ inferInstance⟩
  let 𝒦' : Set (Set (OpenExtension X)) := (image some) '' 𝒦
  have hdir' : DirectedOn (· ⊇ ·) 𝒦' := by
    rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
    obtain ⟨K₃, hK₃, h1, h2⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
    exact ⟨some '' K₃, ⟨K₃, hK₃, rfl⟩, image_mono h1, image_mono h2⟩
  have hprop' : ∀ K' ∈ 𝒦', IsCompact K' ∧ IsSaturated K' := by
    rintro _ ⟨K, hK, rfl⟩
    exact ⟨(h𝒦 K hK).1.image continuous_some,
      isSaturated_iff.2 ⟨fun hp ↦ by simp at hp, by simpa using (h𝒦 K hK).2⟩⟩
  have hsub' : ⋂₀ 𝒦' ⊆ some '' U := by
    intro z hz
    obtain ⟨K₀, hK₀⟩ := h𝒦ne
    obtain ⟨x, _, rfl⟩ := hz (some '' K₀) ⟨K₀, hK₀, rfl⟩
    refine ⟨x, hsub fun K hK ↦ ?_, rfl⟩
    obtain ⟨x', hx', hEq⟩ := hz (some '' K) ⟨K, hK, rfl⟩
    exact some_injective hEq ▸ hx'
  obtain ⟨_, ⟨K, hK, rfl⟩, hKU⟩ := h.exists_subset_of_sInter_subset 𝒦' (h𝒦ne.image _) hdir'
    hprop' (some '' U) (isOpen_image_some hU) hsub'
  exact ⟨K, hK, (image_subset_image_iff some_injective).1 hKU⟩

/-- The open extension of a sober space is sober. -/
instance [SoberSpace X] : SoberSpace (OpenExtension X) where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    by_cases hX : (some ⁻¹' F).Nonempty
    · have hF₀irr : IsIrreducible (some ⁻¹' F) := by
        refine ⟨hX, ?_⟩
        rw [isPreirreducible_iff_isClosed_union_isClosed]
        intro Z₁ Z₂ hZ₁ hZ₂ hZcov
        have hcov : F ⊆ insert point (some '' Z₁) ∪ insert point (some '' Z₂) := by
          intro z hz
          cases z with
          | point => exact Or.inl (mem_insert _ _)
          | coe x =>
            rcases hZcov hz with h1 | h2
            · exact Or.inl (mem_insert_of_mem _ ⟨x, h1, rfl⟩)
            · exact Or.inr (mem_insert_of_mem _ ⟨x, h2, rfl⟩)
        have hcl1 : IsClosed (insert point (some '' Z₁)) :=
          isClosed_iff.2 ⟨by rw [preimage_some_insert_point, preimage_some_image_some]; exact hZ₁,
            fun _ ↦ mem_insert _ _⟩
        have hcl2 : IsClosed (insert point (some '' Z₂)) :=
          isClosed_iff.2 ⟨by rw [preimage_some_insert_point, preimage_some_image_some]; exact hZ₂,
            fun _ ↦ mem_insert _ _⟩
        rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible) _ _
            hcl1 hcl2 hcov with h1 | h2
        · exact Or.inl fun x hx ↦ by simpa using h1 hx
        · exact Or.inr fun x hx ↦ by simpa using h2 hx
      obtain ⟨x, hxgen⟩ := QuasiSober.sober hF₀irr (isClosed_iff.1 hFcl).1
      refine ⟨some x, ?_⟩
      rw [IsGenericPoint]
      have hcl : some ⁻¹' closure ({some x} : Set (OpenExtension X)) = closure ({x} : Set X) := by
        rw [isOpenMap_some.preimage_closure_eq_closure_preimage continuous_some]
        congr 1; ext y; simp
      ext z
      cases z with
      | point =>
        exact ⟨fun _ ↦ point_mem_of_isClosed hFcl hFirr.nonempty,
          fun _ ↦ point_mem_closure (singleton_nonempty _)⟩
      | coe y =>
        change y ∈ some ⁻¹' closure ({some x} : Set (OpenExtension X)) ↔ y ∈ some ⁻¹' F
        rw [hcl, hxgen.def]
    · rw [Set.not_nonempty_iff_eq_empty] at hX
      have hFpt : F = {point} := by
        ext z
        cases z with
        | point =>
          simp only [mem_singleton_iff, iff_true]
          exact point_mem_of_isClosed hFcl hFirr.nonempty
        | coe x =>
          simp only [mem_singleton_iff, some_ne_point, iff_false]
          exact eq_empty_iff_forall_notMem.1 hX x
      exact ⟨point, by rw [IsGenericPoint, hFpt, closure_singleton_point]⟩

/-- The open extension of `X` is sober if and only if `X` is sober. -/
theorem soberSpace_iff : SoberSpace (OpenExtension X) ↔ SoberSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have := h.toQuasiSober
  have hT0X : T0Space X := t0Space_iff.1 h.toT0Space
  refine { toT0Space := hT0X, sober := fun {F} hFirr hFcl ↦ ?_ }
  have hclF' : IsClosed (insert point (some '' F)) :=
    isClosed_iff.2 ⟨by rw [preimage_some_insert_point, preimage_some_image_some]; exact hFcl,
      fun _ ↦ mem_insert _ _⟩
  have hclEq : closure (some '' F) = insert point (some '' F) := by
    refine subset_antisymm (closure_minimal (subset_insert _ _) hclF') ?_
    intro z hz
    rcases mem_insert_iff.1 hz with rfl | hmem
    · exact point_mem_closure (hFirr.nonempty.image some)
    · exact subset_closure hmem
  have hF'irr : IsIrreducible (insert point (some '' F)) := by
    rw [← hclEq]
    exact (hFirr.image some continuous_some.continuousOn).closure
  obtain ⟨z, hzgen⟩ := QuasiSober.sober hF'irr hclF'
  cases z with
  | point =>
    obtain ⟨x, hxF⟩ := hFirr.nonempty
    have hmem : some x ∈ closure ({point} : Set (OpenExtension X)) :=
      hzgen.def.symm ▸ mem_insert_of_mem _ ⟨x, hxF, rfl⟩
    rw [closure_singleton_point, mem_singleton_iff] at hmem
    exact (some_ne_point x hmem).elim
  | coe x =>
    refine ⟨x, ?_⟩
    rw [IsGenericPoint]
    have h1 := congrArg (preimage some) hzgen.def
    have hcl : some ⁻¹' closure ({some x} : Set (OpenExtension X)) = closure ({x} : Set X) := by
      rw [isOpenMap_some.preimage_closure_eq_closure_preimage continuous_some]
      congr 1; ext y; simp
    rw [hcl, preimage_some_insert_point, preimage_some_image_some] at h1
    exact h1

private theorem isScottOpenSpec_image_some_iff {U : Set X} :
    IsScottOpenSpec (some '' U) ↔ IsScottOpenSpec U := by
  constructor
  · rintro ⟨hsat, hdir⟩
    refine ⟨by simpa using (isSaturated_iff.1 hsat).2, fun D hDne hDdir s hs hsU ↦ ?_⟩
    have hD'dir : DirectedOn SpecLE (some '' D) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨some c, ⟨c, hc, rfl⟩, specLE_some_some_iff.2 hac, specLE_some_some_iff.2 hbc⟩
    have hlub : IsSpecLUB (some '' D) (some s) :=
      ⟨by rintro _ ⟨d, hd, rfl⟩; exact specLE_some_some_iff.2 (hs.1 d hd),
        fun u hu ↦ by
          cases u with
          | point =>
            obtain ⟨d₀, hd₀⟩ := hDne
            exact (not_specLE_some_point d₀ (hu _ ⟨d₀, hd₀, rfl⟩)).elim
          | coe u₀ =>
            exact specLE_some_some_iff.2 (hs.2 u₀ fun d hd ↦
              specLE_some_some_iff.1 (hu _ ⟨d, hd, rfl⟩))⟩
    obtain ⟨_, ⟨d, hd, rfl⟩, hdU⟩ := hdir (some '' D) (hDne.image _) hD'dir (some s) hlub
      ⟨s, hsU, rfl⟩
    exact ⟨d, hd, by simpa using hdU⟩
  · rintro ⟨hsat, hdir⟩
    refine ⟨isSaturated_iff.2 ⟨fun hp ↦ by simp at hp, by simpa using hsat⟩,
      fun D hDne hDdir s hs hsU ↦ ?_⟩
    obtain ⟨s₀, hs₀U, rfl⟩ := hsU
    have hX : (some ⁻¹' D).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hle : SpecLE (some s₀) point := hs.2 point fun d hd ↦ by
        cases d with
        | point => exact specLE_point point
        | coe x => exact ((eq_empty_iff_forall_notMem.1 hempty x) hd).elim
      exact not_specLE_some_point s₀ hle
    have hD₀dir : DirectedOn SpecLE (some ⁻¹' D) := by
      intro a ha b hb
      obtain ⟨c, hc, hac, hbc⟩ := hDdir _ ha _ hb
      cases c with
      | point => exact (not_specLE_some_point a hac).elim
      | coe c₀ => exact ⟨c₀, hc, specLE_some_some_iff.1 hac, specLE_some_some_iff.1 hbc⟩
    have hlub : IsSpecLUB (some ⁻¹' D) s₀ :=
      ⟨fun d hd ↦ specLE_some_some_iff.1 (hs.1 (some d) hd),
        fun u hu ↦ specLE_some_some_iff.1 (hs.2 (some u) fun d hd ↦ by
          cases d with
          | point => exact specLE_point _
          | coe x => exact specLE_some_some_iff.2 (hu x hd))⟩
    obtain ⟨d, hd, hdU⟩ := hdir (some ⁻¹' D) hX hD₀dir s₀ hlub hs₀U
    exact ⟨some d, hd, ⟨d, hdU, rfl⟩⟩

/-- The open extension of a space with the Scott topology has the Scott topology. -/
instance [ScottTopologySpace X] : ScottTopologySpace (OpenExtension X) where
  isOpen_iff_isScottOpenSpec U := by
    by_cases hp : point ∈ U
    · constructor
      · intro hU
        rw [eq_univ_of_isOpen_of_point_mem hU hp]
        exact ⟨IsOpen.isSaturated isOpen_univ, fun D ⟨d, hd⟩ _ _ _ _ ↦ ⟨d, hd, trivial⟩⟩
      · intro hU
        rw [(isSaturated_iff.1 hU.1).1 hp]
        exact isOpen_univ
    · rw [← image_some_preimage_some hp, isScottOpenSpec_image_some_iff,
        ← ScottTopologySpace.isOpen_iff_isScottOpenSpec]
      exact ⟨fun h ↦ by simpa using h.1, isOpen_image_some⟩

/-- The open extension of `X` has the Scott topology if and only if `X` does. -/
theorem scottTopologySpace_iff : ScottTopologySpace (OpenExtension X) ↔ ScottTopologySpace X := by
  refine ⟨fun h ↦ ⟨fun U ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hopen : IsOpen U ↔ IsOpen (some '' U) :=
    ⟨isOpen_image_some, fun hU ↦ by simpa using hU.1⟩
  rw [hopen, h.isOpen_iff_isScottOpenSpec, isScottOpenSpec_image_some_iff]

/-- The open extension of a $B$-space is a $B$-space. -/
instance [BSpace X] : BSpace (OpenExtension X) where
  exists_open_saturation U hU z hz := by
    by_cases hp : point ∈ U
    · rw [eq_univ_of_isOpen_of_point_mem hU hp]
      exact ⟨point, trivial, (saturation_singleton_point (X := X)).symm ▸ isOpen_univ,
        (saturation_singleton_point (X := X)).symm ▸ trivial⟩
    · cases z with
      | point => exact (hp hz).elim
      | coe x =>
        obtain ⟨y, hyU, hopen, hxy⟩ := BSpace.exists_open_saturation (some ⁻¹' U) hU.1 x hz
        refine ⟨some y, hyU, ?_, ?_⟩
        · rw [saturation_singleton_some]; exact isOpen_image_some hopen
        · rw [saturation_singleton_some]; exact ⟨x, hxy, rfl⟩

/-- The open extension of `X` is a $B$-space if and only if `X` is a $B$-space. -/
theorem bSpace_iff : BSpace (OpenExtension X) ↔ BSpace X := by
  refine ⟨fun h ↦ ⟨fun U hU x hx ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨z, hz, hopen, hxz⟩ := h.exists_open_saturation (some '' U) (isOpen_image_some hU)
    (some x) ⟨x, hx, rfl⟩
  obtain ⟨y, hyU, rfl⟩ := hz
  rw [saturation_singleton_some] at hopen hxz
  obtain ⟨x', hx', hEq⟩ := hxz
  exact ⟨y, hyU, by simpa using hopen.1, some_injective hEq ▸ hx'⟩

/-- The open extension of a $C$-space is a $C$-space. -/
instance [CSpace X] : CSpace (OpenExtension X) where
  exists_mem_interior_saturation U hU z hz := by
    by_cases hp : point ∈ U
    · rw [eq_univ_of_isOpen_of_point_mem hU hp]
      refine ⟨point, trivial, ?_⟩
      rw [saturation_singleton_point, interior_univ]; trivial
    · cases z with
      | point => exact (hp hz).elim
      | coe x =>
        obtain ⟨y, hyU, hxint⟩ := CSpace.exists_mem_interior_saturation (some ⁻¹' U) hU.1 x hz
        refine ⟨some y, hyU, ?_⟩
        rw [saturation_singleton_some, ← isOpenEmbedding_image_interior isOpenEmbedding_some]
        exact ⟨x, hxint, rfl⟩

/-- The open extension of `X` is a $C$-space if and only if `X` is a $C$-space. -/
theorem cSpace_iff : CSpace (OpenExtension X) ↔ CSpace X := by
  refine ⟨fun h ↦ ⟨fun U hU x hx ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨z, hz, hxint⟩ := h.exists_mem_interior_saturation (some '' U) (isOpen_image_some hU)
    (some x) ⟨x, hx, rfl⟩
  obtain ⟨y, hyU, rfl⟩ := hz
  rw [saturation_singleton_some, ← isOpenEmbedding_image_interior isOpenEmbedding_some] at hxint
  obtain ⟨x', hx', hEq⟩ := hxint
  exact ⟨y, hyU, some_injective hEq ▸ hx'⟩

/-- The open extension of a core-compact space is core-compact. -/
instance [CoreCompactSpace X] : CoreCompactSpace (OpenExtension X) where
  exists_wayBelowOpen U hU z hz := by
    by_cases hp : point ∈ U
    · rw [eq_univ_of_isOpen_of_point_mem hU hp]
      refine ⟨univ, isOpen_univ, trivial, subset_rfl, fun 𝒰 h𝒰 hcov ↦ ?_⟩
      obtain ⟨W, hW𝒰, hpW⟩ := mem_sUnion.1 (hcov (mem_univ point))
      refine ⟨{W}, singleton_subset_iff.2 hW𝒰, finite_singleton W, ?_⟩
      rw [sUnion_singleton, eq_univ_of_isOpen_of_point_mem (h𝒰 W hW𝒰) hpW]
    · cases z with
      | point => exact (hp hz).elim
      | coe x =>
        obtain ⟨V, hV, hxV, hVU, hwb⟩ := CoreCompactSpace.exists_wayBelowOpen (some ⁻¹' U) hU.1 x hz
        refine ⟨some '' V, isOpen_image_some hV, ⟨x, hxV, rfl⟩, image_subset_iff.2 hVU,
          fun 𝒰 h𝒰 hcov ↦ ?_⟩
        let 𝒰' : Set (Set X) := (preimage some) '' 𝒰
        have hcov' : some ⁻¹' U ⊆ ⋃₀ 𝒰' := fun a ha ↦ by
          obtain ⟨W, hW, haW⟩ := mem_sUnion.1 (hcov ha)
          exact mem_sUnion.2 ⟨some ⁻¹' W, ⟨W, hW, rfl⟩, haW⟩
        obtain ⟨ℱ', hℱ'sub, hℱ'fin, hVcov⟩ :=
          hwb 𝒰' (by rintro _ ⟨W, hW, rfl⟩; exact (h𝒰 W hW).1) hcov'
        have hchoose : ∀ A : ℱ', ∃ W ∈ 𝒰, some ⁻¹' W = A.val := fun A ↦ hℱ'sub A.property
        choose W hW𝒰 hWeq using hchoose
        have : Finite ℱ' := hℱ'fin.to_subtype
        refine ⟨range W, by rintro _ ⟨A, rfl⟩; exact hW𝒰 A, finite_range W, ?_⟩
        rintro _ ⟨a, haV, rfl⟩
        obtain ⟨A, hAℱ, haA⟩ := mem_sUnion.1 (hVcov haV)
        refine mem_sUnion.2 ⟨W ⟨A, hAℱ⟩, mem_range_self _, ?_⟩
        change a ∈ some ⁻¹' W ⟨A, hAℱ⟩
        rwa [hWeq ⟨A, hAℱ⟩]

/-- The open extension of `X` is core-compact if and only if `X` is core-compact. -/
theorem coreCompactSpace_iff : CoreCompactSpace (OpenExtension X) ↔ CoreCompactSpace X := by
  refine ⟨fun h ↦ ⟨fun U hU x hx ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨V, hV, hxV, hVU, hwb⟩ := h.exists_wayBelowOpen (some '' U) (isOpen_image_some hU)
    (some x) ⟨x, hx, rfl⟩
  refine ⟨some ⁻¹' V, hV.1, hxV, ?_, fun 𝒰 h𝒰 hcov ↦ ?_⟩
  · intro a ha; obtain ⟨a', ha', hEq⟩ := hVU ha; exact some_injective hEq ▸ ha'
  · let 𝒰' : Set (Set (OpenExtension X)) := (image some) '' 𝒰
    have hcov' : some '' U ⊆ ⋃₀ 𝒰' := by
      rintro _ ⟨a, haU, rfl⟩
      obtain ⟨W, hW𝒰, haW⟩ := mem_sUnion.1 (hcov haU)
      exact mem_sUnion.2 ⟨some '' W, ⟨W, hW𝒰, rfl⟩, ⟨a, haW, rfl⟩⟩
    obtain ⟨ℱ', hℱ'sub, hℱ'fin, hVcov⟩ :=
      hwb 𝒰' (by rintro _ ⟨W, hW, rfl⟩; exact isOpen_image_some (h𝒰 W hW)) hcov'
    refine ⟨(preimage some) '' ℱ', ?_, hℱ'fin.image _, fun a haV ↦ ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨W, hW, rfl⟩ := hℱ'sub hA
      simpa using hW
    · obtain ⟨A, hAℱ, haA⟩ := mem_sUnion.1 (hVcov haV)
      exact mem_sUnion.2 ⟨some ⁻¹' A, ⟨A, hAℱ, rfl⟩, haA⟩

/-- The open extension of a space with a basis of compact open sets has one. -/
instance [PrespectralSpace X] : PrespectralSpace (OpenExtension X) where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun z U hz hU ↦ ?_
    by_cases hp : point ∈ U
    · rw [eq_univ_of_isOpen_of_point_mem hU hp]
      exact ⟨univ, ⟨isOpen_univ, isCompact_univ⟩, trivial, subset_rfl⟩
    · cases z with
      | point => exact (hp hz).elim
      | coe x =>
        obtain ⟨K, ⟨hKo, hKc⟩, hxK, hKU⟩ :=
          (PrespectralSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
            (show x ∈ some ⁻¹' U from hz) hU.1
        exact ⟨some '' K, ⟨isOpen_image_some hKo, hKc.image continuous_some⟩,
          ⟨x, hxK, rfl⟩, image_subset_iff.2 hKU⟩

/-- The open extension of `X` has a basis of compact open sets if and only if `X` does. -/
theorem prespectralSpace_iff : PrespectralSpace (OpenExtension X) ↔ PrespectralSpace X := by
  refine ⟨fun h ↦ ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ hK ↦ hK.1) fun x U hx hU ↦ ?_⟩,
    fun _ ↦ inferInstance⟩
  obtain ⟨K, ⟨hKo, hKc⟩, hxK, hKU⟩ :=
    h.isTopologicalBasis.exists_subset_of_mem_open (show some x ∈ some '' U from ⟨x, hx, rfl⟩)
      (isOpen_image_some hU)
  have hpK : point ∉ K := fun hp ↦ by simpa using hKU hp
  refine ⟨some ⁻¹' K, ⟨hKo.1, (isCompact_iff_of_point_notMem hpK).1 hKc⟩, hxK, ?_⟩
  intro y hy
  obtain ⟨y', hy', hEq⟩ := hKU hy
  exact some_injective hEq ▸ hy'

/-- The open extension of a coherent space is coherent. -/
instance [CoherentSpace X] : CoherentSpace (OpenExtension X) where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    by_cases hp1 : point ∈ K₁
    · rw [(isSaturated_iff.1 hS₁).1 hp1, univ_inter]; exact hK₂
    · by_cases hp2 : point ∈ K₂
      · rw [(isSaturated_iff.1 hS₂).1 hp2, inter_univ]; exact hK₁
      · refine (isCompact_iff_of_point_notMem (fun (h : point ∈ K₁ ∩ K₂) ↦ hp1 h.1)).2 ?_
        exact CoherentSpace.isCompact_inter _ _ ((isCompact_iff_of_point_notMem hp1).1 hK₁)
          (isSaturated_iff.1 hS₁).2 ((isCompact_iff_of_point_notMem hp2).1 hK₂)
          (isSaturated_iff.1 hS₂).2

/-- The open extension of `X` is coherent if and only if `X` is coherent. -/
theorem coherentSpace_iff : CoherentSpace (OpenExtension X) ↔ CoherentSpace X := by
  refine ⟨fun h ↦ ⟨fun K₁ K₂ hK₁ hS₁ hK₂ hS₂ ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have h1 : IsSaturated (some '' K₁) :=
    isSaturated_iff.2 ⟨fun hp ↦ by simp at hp, by simpa using hS₁⟩
  have h2 : IsSaturated (some '' K₂) :=
    isSaturated_iff.2 ⟨fun hp ↦ by simp at hp, by simpa using hS₂⟩
  have hc := h.isCompact_inter (some '' K₁) (some '' K₂) (hK₁.image continuous_some) h1
    (hK₂.image continuous_some) h2
  rw [← image_inter some_injective] at hc
  exact isEmbedding_some.isInducing.isCompact_iff.2 hc

/-- The open extension of a Noetherian space is Noetherian. -/
instance [NoetherianSpace X] : NoetherianSpace (OpenExtension X) :=
  noetherianSpace_iff_isCompact.2 fun S ↦ by
    by_cases hp : point ∈ S
    · exact isCompact_of_point_mem hp
    · exact (isCompact_iff_of_point_notMem hp).2 (NoetherianSpace.isCompact _)

/-- The open extension of `X` is Noetherian if and only if `X` is Noetherian. -/
theorem noetherianSpace_iff : NoetherianSpace (OpenExtension X) ↔ NoetherianSpace X :=
  ⟨fun _ ↦ isEmbedding_some.isInducing.noetherianSpace, fun _ ↦ inferInstance⟩

/-- The open extension of a locally compact space is locally compact. -/
instance [LocallyCompactSpace X] : LocallyCompactSpace (OpenExtension X) where
  local_compact_nhds z n hn := by
    cases z with
    | point =>
      rw [mem_nhds_point.1 hn]
      exact ⟨univ, univ_mem, subset_rfl, isCompact_univ⟩
    | coe x =>
      rw [nhds_some, mem_map] at hn
      obtain ⟨K, hKx, hKn, hKc⟩ := LocallyCompactSpace.local_compact_nhds x _ hn
      exact ⟨some '' K, by rw [nhds_some]; exact image_mem_map hKx, image_subset_iff.2 hKn,
        hKc.image continuous_some⟩

/-- The open extension of `X` is locally compact if and only if `X` is locally compact. -/
theorem locallyCompactSpace_iff :
    LocallyCompactSpace (OpenExtension X) ↔ LocallyCompactSpace X :=
  ⟨fun _ ↦ isOpenEmbedding_some.locallyCompactSpace, fun _ ↦ inferInstance⟩

/-- The open extension of `X` is a Baire space if and only if `X` is a Baire space. -/
theorem baireSpace_iff : BaireSpace (OpenExtension X) ↔ BaireSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_some.baireSpace, fun _ ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hE | hNE
  · have : Subsingleton (OpenExtension X) := ⟨fun a b ↦ by
      cases a with
      | point =>
        cases b with
        | point => rfl
        | coe x => exact hE.elim x
      | coe x => exact hE.elim x⟩
    refine ⟨fun f _ hd ↦ ?_⟩
    rw [dense_iff_inter_open]
    intro U hU ⟨z, hzU⟩
    refine ⟨z, hzU, mem_iInter.2 fun n ↦ ?_⟩
    obtain ⟨w, _, hwf⟩ := (dense_iff_inter_open.1 (hd n)) U hU ⟨z, hzU⟩
    exact Subsingleton.elim w z ▸ hwf
  · refine ⟨fun f hopen hdense ↦ ?_⟩
    have hpre_open : ∀ n, IsOpen (some ⁻¹' f n) := fun n ↦ (hopen n).1
    have hpre_dense : ∀ n, Dense (some ⁻¹' f n) := fun n ↦ by
      rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨_, ⟨x, hxU, rfl⟩, hx⟩ :=
        (dense_iff_inter_open.1 (hdense n)) (some '' U) (isOpen_image_some hU) (hUne.image some)
      exact ⟨x, hxU, hx⟩
    have hInter_dense : Dense (⋂ n, some ⁻¹' f n) := dense_iInter_of_isOpen hpre_open hpre_dense
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hU₀ne : (some ⁻¹' U).Nonempty := by
      by_cases hp : point ∈ U
      · rw [eq_univ_of_isOpen_of_point_mem hU hp]
        exact ⟨Classical.arbitrary X, trivial⟩
      · obtain ⟨z, hz⟩ := hUne
        cases z with
        | point => exact (hp hz).elim
        | coe x => exact ⟨x, hz⟩
    obtain ⟨x, hxU, hxI⟩ := (dense_iff_inter_open.1 hInter_dense) (some ⁻¹' U) hU.1 hU₀ne
    exact ⟨some x, hxU, mem_iInter.2 fun n ↦ mem_iInter.1 hxI n⟩

/-- The open extension of a nonempty space is not KC. -/
theorem not_kcSpace [Nonempty X] : ¬KCSpace (OpenExtension X) := fun _ ↦
  let x := Classical.arbitrary X
  have hcl : IsClosed ({some x} : Set (OpenExtension X)) :=
    KCSpace.isClosed_of_isCompact _ isCompact_singleton
  some_ne_point x (mem_singleton_iff.1 (point_mem_of_isClosed hcl (singleton_nonempty _))).symm

end Transfers

end OpenExtension

/-! ### Closed extensions (`ClosedExtension X`) -/

namespace ClosedExtension

section Counting

variable {X : Type u}

/-- The closed extension of `X` is finite if and only if `X` is finite. -/
theorem finite_iff : Finite (ClosedExtension X) ↔ Finite X :=
  ⟨fun _ ↦ Finite.of_injective some some_injective, fun _ ↦ inferInstance⟩

/-- The closed extension of `X` is countable if and only if `X` is countable. -/
theorem countable_iff : Countable (ClosedExtension X) ↔ Countable X :=
  ⟨fun _ ↦ some_injective.countable, fun _ ↦ inferInstance⟩

end Counting

section Transfers

variable {X : Type u} [TopologicalSpace X]

private theorem specLE_point_right (z : ClosedExtension X) : SpecLE z point :=
  specLE_iff_specializes.2 (point_specializes z)

private theorem specLE_point_left_iff {z : ClosedExtension X} : SpecLE point z ↔ z = point := by
  constructor
  · intro h
    cases z with
    | point => rfl
    | coe x => exact (not_some_specializes_point x (specLE_iff_specializes.1 h)).elim
  · rintro rfl; exact specLE_refl point

private theorem specLE_some_some_iff {x y : X} : SpecLE (some x) (some y) ↔ SpecLE x y := by
  rw [specLE_iff_specializes, specLE_iff_specializes]
  exact isEmbedding_some.isInducing.specializes_iff

private theorem saturation_singleton_point :
    saturation ({point} : Set (ClosedExtension X)) = {point} := by
  ext z
  simp [saturation_singleton_eq, specLE_point_left_iff]

private theorem saturation_singleton_some (x : X) :
    saturation ({some x} : Set (ClosedExtension X)) =
      insert point (some '' saturation ({x} : Set X)) := by
  ext z
  simp only [saturation_singleton_eq, mem_ofPred_eq, mem_insert_iff, mem_image]
  cases z with
  | point => simp [specLE_point_right]
  | coe y => simp [specLE_some_some_iff]

private theorem isSaturated_iff {S : Set (ClosedExtension X)} :
    IsSaturated S ↔ (S.Nonempty → point ∈ S) ∧ IsSaturated (some ⁻¹' S) := by
  simp only [isSaturated_iff_forall_specLE]
  constructor
  · intro h
    refine ⟨fun ⟨z, hz⟩ ↦ h z hz point (specLE_point_right z),
      fun x hx y hxy ↦ h (some x) hx (some y) (specLE_some_some_iff.2 hxy)⟩
  · rintro ⟨hp, hX⟩ a ha b hab
    cases b with
    | point => exact hp ⟨a, ha⟩
    | coe y =>
      cases a with
      | point => exact (some_ne_point y (specLE_point_left_iff.1 hab)).elim
      | coe x => exact hX x ha y (specLE_some_some_iff.1 hab)

private theorem isSaturated_insert_point_image {S : Set X} (hS : IsSaturated S) :
    IsSaturated (insert point (some '' S)) :=
  isSaturated_iff.2 ⟨fun _ ↦ mem_insert _ _, by simpa using hS⟩

private theorem isCompact_iff {K : Set (ClosedExtension X)} :
    IsCompact K ↔ IsCompact (some ⁻¹' K) := by
  constructor
  · intro hK
    have h1 : IsCompact (K ∩ range (some : X → ClosedExtension X)) :=
      hK.inter_right isClosed_range_some
    have hEq : some '' (some ⁻¹' K) = K ∩ range (some : X → ClosedExtension X) :=
      image_preimage_eq_inter_range
    exact isEmbedding_some.isInducing.isCompact_iff.2 (hEq.symm ▸ h1)
  · intro hK
    by_cases hp : point ∈ K
    · have hEq : K = insert point (some '' (some ⁻¹' K)) := by
        ext z
        cases z with
        | point => simp [hp]
        | coe x => simp
      rw [hEq]
      exact (hK.image continuous_some).insert point
    · have hEq : K = some '' (some ⁻¹' K) := by
        ext z
        cases z with
        | point => simp [hp]
        | coe x => simp
      rw [hEq]
      exact hK.image continuous_some

/-- The closed extension of any space is a Baire space (the new point is open and dense). -/
instance instBaireSpace : BaireSpace (ClosedExtension X) :=
  baireSpace_of_forall_specializes point point_specializes

/-- The closed extension of any space is a Baire space. -/
theorem baireSpace : BaireSpace (ClosedExtension X) :=
  instBaireSpace

/-- The closed extension of a nonempty space is not KC. -/
theorem not_kcSpace [Nonempty X] : ¬KCSpace (ClosedExtension X) := fun _ ↦
  have hcl : IsClosed ({point} : Set (ClosedExtension X)) :=
    KCSpace.isClosed_of_isCompact _ isCompact_singleton
  have huniv : ({point} : Set (ClosedExtension X)) = univ :=
    eq_univ_of_isClosed_of_point_mem hcl rfl
  some_ne_point (Classical.arbitrary X) (by
    have : some (Classical.arbitrary X) ∈ ({point} : Set (ClosedExtension X)) :=
      huniv.symm ▸ trivial
    exact mem_singleton_iff.1 this)

/-- The closed extension of `X` is Alexandrov if and only if `X` is Alexandrov. -/
theorem alexandrovDiscrete_iff : AlexandrovDiscrete (ClosedExtension X) ↔ AlexandrovDiscrete X :=
  ⟨fun _ ↦ isEmbedding_some.isInducing.alexandrovDiscrete, fun _ ↦ inferInstance⟩

/-- The closed extension of a $T_D$ space is $T_D$. -/
instance [TDSpace X] : TDSpace (ClosedExtension X) where
  isLocallyClosed_singleton
    | .point => isOpen_singleton_point.isLocallyClosed
    | (x : X) => by
      obtain ⟨U, F, hU, hF, hEq⟩ := TDSpace.isLocallyClosed_singleton x
      refine ⟨insert point (some '' U), some '' F, isOpen_insert_point_image hU,
        isClosedEmbedding_some.isClosedMap F hF, ?_⟩
      ext z
      cases z with
      | point => simp
      | coe y =>
        simp only [mem_inter_iff, mem_insert_iff, some_ne_point, false_or, mem_image, some_inj,
          exists_eq_right, mem_singleton_iff]
        have := Set.ext_iff.1 hEq y
        simpa only [mem_inter_iff, mem_singleton_iff] using this

/-- The closed extension of `X` is $T_D$ if and only if `X` is $T_D$. -/
theorem tdSpace_iff : TDSpace (ClosedExtension X) ↔ TDSpace X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hpre := (h.isLocallyClosed_singleton (some x)).preimage continuous_some
  convert hpre using 1
  ext y; simp

/-- The closed extension of a $d$-space is a $d$-space. -/
instance [DSpace X] : DSpace (ClosedExtension X) := by
  have : T0Space X := DSpace.t0
  refine ⟨inferInstance, fun D hDne hDdir ↦ ?_⟩
  by_cases hp : point ∈ D
  · exact ⟨point, ⟨fun d _ ↦ specLE_point_right d,
      fun u hu ↦ (specLE_point_left_iff.1 (hu point hp)) ▸ specLE_refl point⟩, subset_closure hp⟩
  · have hD₀ne : (some ⁻¹' D).Nonempty := by
      obtain ⟨z, hz⟩ := hDne
      cases z with
      | point => exact (hp hz).elim
      | coe x => exact ⟨x, hz⟩
    have hD₀dir : DirectedOn SpecLE (some ⁻¹' D) := by
      intro a ha b hb
      obtain ⟨c, hc, hac, hbc⟩ := hDdir _ ha _ hb
      cases c with
      | point => exact (hp hc).elim
      | coe c₀ => exact ⟨c₀, hc, specLE_some_some_iff.1 hac, specLE_some_some_iff.1 hbc⟩
    obtain ⟨s, hs, hscl⟩ := DSpace.exists_lub_and_mem_closure (some ⁻¹' D) hD₀ne hD₀dir
    refine ⟨some s, ⟨fun d hd ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
    · cases d with
      | point => exact (hp hd).elim
      | coe x => exact specLE_some_some_iff.2 (hs.1 x hd)
    · cases u with
      | point => exact specLE_point_right _
      | coe u₀ =>
        exact specLE_some_some_iff.2 (hs.2 u₀ fun x hx ↦ specLE_some_some_iff.1 (hu (some x) hx))
    · have h1 := image_closure_subset_closure_image continuous_some ⟨s, hscl, rfl⟩
      exact closure_mono (image_preimage_subset some D) h1

/-- The closed extension of `X` is a $d$-space if and only if `X` is a $d$-space. -/
theorem dSpace_iff : DSpace (ClosedExtension X) ↔ DSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hT0X : T0Space X := t0Space_iff.1 h.t0
  refine ⟨hT0X, fun D hDne hDdir ↦ ?_⟩
  have hD'dir : DirectedOn SpecLE (some '' D) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
    exact ⟨some c, ⟨c, hc, rfl⟩, specLE_some_some_iff.2 hac, specLE_some_some_iff.2 hbc⟩
  obtain ⟨s, hs, hscl⟩ := h.exists_lub_and_mem_closure (some '' D) (hDne.image _) hD'dir
  have hsrange : s ∈ range (some : X → ClosedExtension X) :=
    closure_minimal (image_subset_range _ _) isClosed_range_some hscl
  obtain ⟨s₀, rfl⟩ := hsrange
  refine ⟨s₀, ⟨fun d hd ↦ specLE_some_some_iff.1 (hs.1 _ ⟨d, hd, rfl⟩), fun u hu ↦ ?_⟩, ?_⟩
  · exact specLE_some_some_iff.1 (hs.2 (some u) fun z hz ↦ by
      obtain ⟨d, hd, rfl⟩ := hz; exact specLE_some_some_iff.2 (hu d hd))
  · rw [isClosedEmbedding_some.closure_image_eq] at hscl
    obtain ⟨x, hx, hEq⟩ := hscl
    exact some_injective hEq ▸ hx

/-- The closed extension of a well-filtered space is well-filtered. -/
instance [WellFilteredSpace X] : WellFilteredSpace (ClosedExtension X) where
  exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub := by
    by_cases hempty : ∃ K ∈ 𝒦, K = ∅
    · obtain ⟨K, hK, rfl⟩ := hempty
      exact ⟨∅, hK, empty_subset U⟩
    · push Not at hempty
      have hpt : ∀ K ∈ 𝒦, point ∈ K := fun K hK ↦
        (isSaturated_iff.1 (h𝒦 K hK).2).1 (hempty K hK)
      have hpU : point ∈ U := hsub hpt
      let 𝒦₀ : Set (Set X) := (preimage some) '' 𝒦
      have h𝒦₀dir : DirectedOn (· ⊇ ·) 𝒦₀ := by
        rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
        obtain ⟨K₃, hK₃, h31, h32⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
        exact ⟨some ⁻¹' K₃, ⟨K₃, hK₃, rfl⟩, preimage_mono h31, preimage_mono h32⟩
      have h𝒦₀prop : ∀ C ∈ 𝒦₀, IsCompact C ∧ IsSaturated C := by
        rintro _ ⟨K, hK, rfl⟩
        exact ⟨isCompact_iff.1 (h𝒦 K hK).1, (isSaturated_iff.1 (h𝒦 K hK).2).2⟩
      have hsub₀ : ⋂₀ 𝒦₀ ⊆ some ⁻¹' U := fun x hx ↦
        hsub fun K hK ↦ hx (some ⁻¹' K) ⟨K, hK, rfl⟩
      obtain ⟨_, ⟨K, hK, rfl⟩, hKU⟩ := WellFilteredSpace.exists_subset_of_sInter_subset
        𝒦₀ (h𝒦ne.image _) h𝒦₀dir h𝒦₀prop (some ⁻¹' U) hU.1 hsub₀
      refine ⟨K, hK, fun z hz ↦ ?_⟩
      cases z with
      | point => exact hpU
      | coe x => exact hKU hz

/-- The closed extension of `X` is well-filtered if and only if `X` is well-filtered. -/
theorem wellFilteredSpace_iff : WellFilteredSpace (ClosedExtension X) ↔ WellFilteredSpace X := by
  refine ⟨fun h ↦ ⟨fun 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub ↦ ?_⟩, fun _ ↦ inferInstance⟩
  let 𝒦' : Set (Set (ClosedExtension X)) := (fun K ↦ insert point (some '' K)) '' 𝒦
  have hdir' : DirectedOn (· ⊇ ·) 𝒦' := by
    rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
    obtain ⟨K₃, hK₃, h1, h2⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
    exact ⟨insert point (some '' K₃), ⟨K₃, hK₃, rfl⟩,
      insert_subset_insert (image_mono h1), insert_subset_insert (image_mono h2)⟩
  have hprop' : ∀ K' ∈ 𝒦', IsCompact K' ∧ IsSaturated K' := by
    rintro _ ⟨K, hK, rfl⟩
    exact ⟨((h𝒦 K hK).1.image continuous_some).insert point,
      isSaturated_insert_point_image (h𝒦 K hK).2⟩
  have hsub' : ⋂₀ 𝒦' ⊆ insert point (some '' U) := by
    intro z hz
    cases z with
    | point => exact mem_insert _ _
    | coe x =>
      refine mem_insert_of_mem _ ⟨x, hsub fun K hK ↦ ?_, rfl⟩
      have hmem := hz (insert point (some '' K)) ⟨K, hK, rfl⟩
      simpa using hmem
  obtain ⟨_, ⟨K, hK, rfl⟩, hKU⟩ := h.exists_subset_of_sInter_subset 𝒦' (h𝒦ne.image _) hdir'
    hprop' (insert point (some '' U)) (isOpen_insert_point_image hU) hsub'
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  have hmem := hKU (mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  simpa using hmem

/-- The closed extension of a sober space is sober. -/
instance [SoberSpace X] : SoberSpace (ClosedExtension X) where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    by_cases hp : point ∈ F
    · refine ⟨point, ?_⟩
      rw [IsGenericPoint, eq_univ_of_isClosed_of_point_mem hFcl hp, closure_singleton_point]
    · have hEq : some '' (some ⁻¹' F) = F := by
        ext z
        cases z with
        | point => simp [hp]
        | coe x => simp
      have hF₀irr : IsIrreducible (some ⁻¹' F) := by
        refine ⟨?_, ?_⟩
        · obtain ⟨z, hz⟩ := hFirr.nonempty
          cases z with
          | point => exact (hp hz).elim
          | coe x => exact ⟨x, hz⟩
        · rw [isPreirreducible_iff_isClosed_union_isClosed]
          intro Z₁ Z₂ hZ₁ hZ₂ hZcov
          have hcov : F ⊆ some '' Z₁ ∪ some '' Z₂ := by
            rw [← hEq, ← image_union]; exact image_mono hZcov
          rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible) _ _
              (isClosedEmbedding_some.isClosedMap _ hZ₁)
              (isClosedEmbedding_some.isClosedMap _ hZ₂) hcov with h1 | h2
          · exact Or.inl fun x hx ↦ by simpa using h1 hx
          · exact Or.inr fun x hx ↦ by simpa using h2 hx
      obtain ⟨x, hxgen⟩ := QuasiSober.sober hF₀irr (hFcl.preimage continuous_some)
      refine ⟨some x, ?_⟩
      rw [IsGenericPoint, ← image_singleton, isClosedEmbedding_some.closure_image_eq, hxgen.def,
        hEq]

/-- The closed extension of `X` is sober if and only if `X` is sober. -/
theorem soberSpace_iff : SoberSpace (ClosedExtension X) ↔ SoberSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have := h.toQuasiSober
  exact { toQuasiSober := isClosedEmbedding_some.quasiSober
          toT0Space := t0Space_iff.1 h.toT0Space }

/-- The closed extension of a $B$-space is a $B$-space. -/
instance [BSpace X] : BSpace (ClosedExtension X) where
  exists_open_saturation U hU z hz := by
    cases z with
    | point =>
      exact ⟨point, hz, (saturation_singleton_point (X := X)).symm ▸ isOpen_singleton_point,
        mem_saturation_singleton point⟩
    | coe x =>
      obtain ⟨y, hyU, hopen, hxy⟩ := BSpace.exists_open_saturation (some ⁻¹' U) hU.1 x hz
      refine ⟨some y, hyU, ?_, ?_⟩
      · rw [saturation_singleton_some]; exact isOpen_insert_point_image hopen
      · rw [saturation_singleton_some]; exact mem_insert_of_mem _ ⟨x, hxy, rfl⟩

/-- The closed extension of `X` is a $B$-space if and only if `X` is a $B$-space. -/
theorem bSpace_iff : BSpace (ClosedExtension X) ↔ BSpace X := by
  refine ⟨fun h ↦ ⟨fun U hU x hx ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨z, hz, hopen, hxz⟩ := h.exists_open_saturation (insert point (some '' U))
    (isOpen_insert_point_image hU) (some x) (mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  cases z with
  | point =>
    rw [saturation_singleton_point, mem_singleton_iff] at hxz
    exact (some_ne_point x hxz).elim
  | coe y =>
    rw [saturation_singleton_some] at hopen hxz
    refine ⟨y, by simpa using hz, by simpa using hopen.1, by simpa using hxz⟩

private theorem interior_saturation_singleton_some (x : X) :
    interior (saturation ({some x} : Set (ClosedExtension X))) =
      insert point (some '' interior (saturation ({x} : Set X))) := by
  refine subset_antisymm ?_ ?_
  · intro z hz
    cases z with
    | point => exact mem_insert _ _
    | coe y =>
      refine mem_insert_of_mem _ ⟨y, ?_, rfl⟩
      have hsub : some ⁻¹' interior (saturation ({some x} : Set (ClosedExtension X))) ⊆
          saturation ({x} : Set X) := by
        intro a ha
        have hmem : some a ∈ saturation ({some x} : Set (ClosedExtension X)) := interior_subset ha
        rw [saturation_singleton_some] at hmem
        simpa using hmem
      exact interior_maximal hsub
        (isOpen_interior : IsOpen (interior (saturation ({some x} : Set (ClosedExtension X))))).1 hz
  · refine interior_maximal ?_ (isOpen_insert_point_image isOpen_interior)
    rw [saturation_singleton_some]
    exact insert_subset_insert (image_mono interior_subset)

/-- The closed extension of a $C$-space is a $C$-space. -/
instance [CSpace X] : CSpace (ClosedExtension X) where
  exists_mem_interior_saturation U hU z hz := by
    cases z with
    | point =>
      refine ⟨point, hz, ?_⟩
      rw [saturation_singleton_point, isOpen_singleton_point.interior_eq]
      rfl
    | coe x =>
      obtain ⟨y, hyU, hxint⟩ := CSpace.exists_mem_interior_saturation (some ⁻¹' U) hU.1 x hz
      refine ⟨some y, hyU, ?_⟩
      rw [interior_saturation_singleton_some]
      exact mem_insert_of_mem _ ⟨x, hxint, rfl⟩

/-- The closed extension of `X` is a $C$-space if and only if `X` is a $C$-space. -/
theorem cSpace_iff : CSpace (ClosedExtension X) ↔ CSpace X := by
  refine ⟨fun h ↦ ⟨fun U hU x hx ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨z, hz, hxint⟩ := h.exists_mem_interior_saturation (insert point (some '' U))
    (isOpen_insert_point_image hU) (some x) (mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  cases z with
  | point =>
    rw [saturation_singleton_point, isOpen_singleton_point.interior_eq, mem_singleton_iff] at hxint
    exact (some_ne_point x hxint).elim
  | coe y =>
    rw [interior_saturation_singleton_some] at hxint
    exact ⟨y, by simpa using hz, by simpa using hxint⟩

/-- The closed extension of a core-compact space is core-compact. -/
instance [CoreCompactSpace X] : CoreCompactSpace (ClosedExtension X) where
  exists_wayBelowOpen U hU z hz := by
    cases z with
    | point =>
      refine ⟨{point}, isOpen_singleton_point, rfl, singleton_subset_iff.2 hz, fun 𝒰 _ hcov ↦ ?_⟩
      obtain ⟨W, hW𝒰, hpW⟩ := mem_sUnion.1 (hcov hz)
      exact ⟨{W}, singleton_subset_iff.2 hW𝒰, finite_singleton W,
        by rw [sUnion_singleton]; exact singleton_subset_iff.2 hpW⟩
    | coe x =>
      have hpU : point ∈ U := point_mem_of_isOpen hU ⟨some x, hz⟩
      obtain ⟨V, hV, hxV, hVU, hwb⟩ := CoreCompactSpace.exists_wayBelowOpen (some ⁻¹' U) hU.1 x hz
      refine ⟨insert point (some '' V), isOpen_insert_point_image hV,
        mem_insert_of_mem _ ⟨x, hxV, rfl⟩, insert_subset hpU (image_subset_iff.2 hVU),
        fun 𝒰 h𝒰 hcov ↦ ?_⟩
      obtain ⟨W₀, hW₀𝒰, hpW₀⟩ := mem_sUnion.1 (hcov hpU)
      let 𝒰' : Set (Set X) := (preimage some) '' 𝒰
      have hcov' : some ⁻¹' U ⊆ ⋃₀ 𝒰' := fun a ha ↦ by
        obtain ⟨W, hW, haW⟩ := mem_sUnion.1 (hcov ha)
        exact mem_sUnion.2 ⟨some ⁻¹' W, ⟨W, hW, rfl⟩, haW⟩
      obtain ⟨ℱ', hℱ'sub, hℱ'fin, hVcov⟩ :=
        hwb 𝒰' (by rintro _ ⟨W, hW, rfl⟩; exact (h𝒰 W hW).1) hcov'
      have hchoose : ∀ A : ℱ', ∃ W ∈ 𝒰, some ⁻¹' W = A.val := fun A ↦ hℱ'sub A.property
      choose W hW𝒰 hWeq using hchoose
      have : Finite ℱ' := hℱ'fin.to_subtype
      refine ⟨insert W₀ (range W), insert_subset hW₀𝒰 (by rintro _ ⟨A, rfl⟩; exact hW𝒰 A),
        (finite_range W).insert W₀, fun w hw ↦ ?_⟩
      rcases mem_insert_iff.1 hw with rfl | ⟨a, haV, rfl⟩
      · exact mem_sUnion.2 ⟨W₀, mem_insert _ _, hpW₀⟩
      · obtain ⟨A, hAℱ, haA⟩ := mem_sUnion.1 (hVcov haV)
        refine mem_sUnion.2 ⟨W ⟨A, hAℱ⟩, mem_insert_of_mem _ (mem_range_self _), ?_⟩
        change a ∈ some ⁻¹' W ⟨A, hAℱ⟩
        rwa [hWeq ⟨A, hAℱ⟩]

/-- The closed extension of `X` is core-compact if and only if `X` is core-compact. -/
theorem coreCompactSpace_iff : CoreCompactSpace (ClosedExtension X) ↔ CoreCompactSpace X := by
  refine ⟨fun h ↦ ⟨fun U hU x hx ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨V, hV, hxV, hVU, hwb⟩ := h.exists_wayBelowOpen (insert point (some '' U))
    (isOpen_insert_point_image hU) (some x) (mem_insert_of_mem _ ⟨x, hx, rfl⟩)
  refine ⟨some ⁻¹' V, hV.1, hxV, fun a ha ↦ by simpa using hVU ha, fun 𝒰 h𝒰 hcov ↦ ?_⟩
  let 𝒰' : Set (Set (ClosedExtension X)) :=
    insert {point} ((fun W ↦ insert point (some '' W)) '' 𝒰)
  have h𝒰'open : ∀ A ∈ 𝒰', IsOpen A := by
    rintro _ (rfl | ⟨W, hW, rfl⟩)
    exacts [isOpen_singleton_point, isOpen_insert_point_image (h𝒰 W hW)]
  have hcov' : insert point (some '' U) ⊆ ⋃₀ 𝒰' := by
    rintro z (rfl | ⟨a, haU, rfl⟩)
    · exact mem_sUnion.2 ⟨{point}, mem_insert _ _, rfl⟩
    · obtain ⟨W, hW𝒰, haW⟩ := mem_sUnion.1 (hcov haU)
      exact mem_sUnion.2 ⟨insert point (some '' W), mem_insert_of_mem _ ⟨W, hW𝒰, rfl⟩,
        mem_insert_of_mem _ ⟨a, haW, rfl⟩⟩
  obtain ⟨ℱ', hℱ'sub, hℱ'fin, hVcov⟩ := hwb 𝒰' h𝒰'open hcov'
  let 𝒢 : Set (Set (ClosedExtension X)) := ℱ' \ { {point} }
  refine ⟨(preimage some) '' 𝒢, ?_, (hℱ'fin.subset sdiff_subset).image _, fun a haV ↦ ?_⟩
  · rintro _ ⟨A, ⟨hAℱ, hAne⟩, rfl⟩
    rcases mem_insert_iff.1 (hℱ'sub hAℱ) with hpt | ⟨W, hW, rfl⟩
    · exact (hAne hpt).elim
    · simpa using hW
  · obtain ⟨A, hAℱ, haA⟩ := mem_sUnion.1 (hVcov haV)
    have hAne : A ≠ {point} := fun hEq ↦ some_ne_point a (mem_singleton_iff.1 (hEq ▸ haA))
    exact mem_sUnion.2 ⟨some ⁻¹' A, ⟨A, ⟨hAℱ, hAne⟩, rfl⟩, haA⟩

/-- The closed extension of a space with a basis of compact open sets has one. -/
instance [PrespectralSpace X] : PrespectralSpace (ClosedExtension X) where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun z U hz hU ↦ ?_
    cases z with
    | point =>
      exact ⟨{point}, ⟨isOpen_singleton_point, isCompact_singleton⟩, rfl,
        singleton_subset_iff.2 hz⟩
    | coe x =>
      have hpU : point ∈ U := point_mem_of_isOpen hU ⟨some x, hz⟩
      obtain ⟨K, ⟨hKo, hKc⟩, hxK, hKU⟩ :=
        (PrespectralSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
          (show x ∈ some ⁻¹' U from hz) hU.1
      exact ⟨insert point (some '' K),
        ⟨isOpen_insert_point_image hKo, (hKc.image continuous_some).insert point⟩,
        mem_insert_of_mem _ ⟨x, hxK, rfl⟩, insert_subset hpU (image_subset_iff.2 hKU)⟩

/-- The closed extension of `X` has a basis of compact open sets if and only if `X` does. -/
theorem prespectralSpace_iff : PrespectralSpace (ClosedExtension X) ↔ PrespectralSpace X :=
  ⟨fun _ ↦ PrespectralSpace.of_isClosedEmbedding _ isClosedEmbedding_some, fun _ ↦ inferInstance⟩

/-- The closed extension of a coherent space is coherent. -/
instance [CoherentSpace X] : CoherentSpace (ClosedExtension X) where
  isCompact_inter _ _ hK₁ hS₁ hK₂ hS₂ :=
    isCompact_iff.2 (CoherentSpace.isCompact_inter _ _ (isCompact_iff.1 hK₁)
      (isSaturated_iff.1 hS₁).2 (isCompact_iff.1 hK₂) (isSaturated_iff.1 hS₂).2)

/-- The closed extension of `X` is coherent if and only if `X` is coherent. -/
theorem coherentSpace_iff : CoherentSpace (ClosedExtension X) ↔ CoherentSpace X := by
  refine ⟨fun h ↦ ⟨fun K₁ K₂ hK₁ hS₁ hK₂ hS₂ ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hc := h.isCompact_inter (insert point (some '' K₁)) (insert point (some '' K₂))
    ((hK₁.image continuous_some).insert point) (isSaturated_insert_point_image hS₁)
    ((hK₂.image continuous_some).insert point) (isSaturated_insert_point_image hS₂)
  have hpre := isCompact_iff.1 hc
  simpa using hpre

/-- The closed extension of a Noetherian space is Noetherian. -/
instance [NoetherianSpace X] : NoetherianSpace (ClosedExtension X) :=
  noetherianSpace_iff_isCompact.2 fun _ ↦ isCompact_iff.2 (NoetherianSpace.isCompact _)

/-- The closed extension of `X` is Noetherian if and only if `X` is Noetherian. -/
theorem noetherianSpace_iff : NoetherianSpace (ClosedExtension X) ↔ NoetherianSpace X :=
  ⟨fun _ ↦ isEmbedding_some.isInducing.noetherianSpace, fun _ ↦ inferInstance⟩

/-- The closed extension of a locally compact space is locally compact. -/
instance [LocallyCompactSpace X] : LocallyCompactSpace (ClosedExtension X) where
  local_compact_nhds z n hn := by
    cases z with
    | point =>
      exact ⟨{point}, isOpen_singleton_point.mem_nhds rfl,
        singleton_subset_iff.2 (mem_of_mem_nhds hn), isCompact_singleton⟩
    | coe x =>
      rw [mem_nhds_some] at hn
      obtain ⟨K, hKx, hKn, hKc⟩ := LocallyCompactSpace.local_compact_nhds x _ hn.1
      refine ⟨insert point (some '' K), mem_nhds_some.2 ⟨by simpa using hKx, mem_insert _ _⟩,
        insert_subset hn.2 (image_subset_iff.2 hKn), (hKc.image continuous_some).insert point⟩

/-- The closed extension of `X` is locally compact if and only if `X` is locally compact. -/
theorem locallyCompactSpace_iff :
    LocallyCompactSpace (ClosedExtension X) ↔ LocallyCompactSpace X :=
  ⟨fun _ ↦ isClosedEmbedding_some.locallyCompactSpace, fun _ ↦ inferInstance⟩

/-- The closed extension of a $d$-space with the Scott topology has the Scott topology. -/
theorem scottTopologySpace_of_dSpace [ScottTopologySpace X] [DSpace X] :
    ScottTopologySpace (ClosedExtension X) where
  isOpen_iff_isScottOpenSpec U := by
    have : T0Space X := DSpace.t0
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · exact ⟨fun _ ↦ ⟨IsOpen.isSaturated isOpen_empty, fun _ _ _ _ _ h ↦ h.elim⟩,
        fun _ ↦ isOpen_empty⟩
    · by_cases hpU : point ∈ U
      · constructor
        · intro hU
          have hU₀ := (ScottTopologySpace.isOpen_iff_isScottOpenSpec (some ⁻¹' U)).1 hU.1
          refine ⟨isOpen_iff.1 hU |> fun _ ↦ IsOpen.isSaturated hU,
            fun D hDne hDdir s hs hsU ↦ ?_⟩
          by_cases hpD : point ∈ D
          · exact ⟨point, hpD, hpU⟩
          · have hD₀ne : (some ⁻¹' D).Nonempty := by
              obtain ⟨z, hz⟩ := hDne
              cases z with
              | point => exact (hpD hz).elim
              | coe x => exact ⟨x, hz⟩
            have hD₀dir : DirectedOn SpecLE (some ⁻¹' D) := by
              intro a ha b hb
              obtain ⟨c, hc, hac, hbc⟩ := hDdir _ ha _ hb
              cases c with
              | point => exact (hpD hc).elim
              | coe c₀ => exact ⟨c₀, hc, specLE_some_some_iff.1 hac, specLE_some_some_iff.1 hbc⟩
            obtain ⟨s₀, hs₀, _⟩ := DSpace.exists_lub_and_mem_closure (some ⁻¹' D) hD₀ne hD₀dir
            have hlub : IsSpecLUB D (some s₀) :=
              ⟨fun d hd ↦ by
                cases d with
                | point => exact (hpD hd).elim
                | coe x => exact specLE_some_some_iff.2 (hs₀.1 x hd),
                fun u hu ↦ by
                  cases u with
                  | point => exact specLE_point_right _
                  | coe u₀ =>
                    exact specLE_some_some_iff.2
                      (hs₀.2 u₀ fun x hx ↦ specLE_some_some_iff.1 (hu (some x) hx))⟩
            have hEq : s = some s₀ := hs.eq hlub
            subst hEq
            obtain ⟨d, hd, hdU⟩ := hU₀.2 (some ⁻¹' D) hD₀ne hD₀dir s₀ hs₀ hsU
            exact ⟨some d, hd, hdU⟩
        · rintro ⟨hsat, hdir⟩
          refine (isOpen_iff_of_point_mem hpU).2 ?_
          rw [ScottTopologySpace.isOpen_iff_isScottOpenSpec]
          refine ⟨(isSaturated_iff.1 hsat).2, fun D hDne hDdir s hs hsU ↦ ?_⟩
          have hD'dir : DirectedOn SpecLE (some '' D) := by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
            obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
            exact ⟨some c, ⟨c, hc, rfl⟩, specLE_some_some_iff.2 hac, specLE_some_some_iff.2 hbc⟩
          have hlub : IsSpecLUB (some '' D) (some s) :=
            ⟨by rintro _ ⟨d, hd, rfl⟩; exact specLE_some_some_iff.2 (hs.1 d hd),
              fun u hu ↦ by
                cases u with
                | point => exact specLE_point_right _
                | coe u₀ =>
                  exact specLE_some_some_iff.2
                    (hs.2 u₀ fun d hd ↦ specLE_some_some_iff.1 (hu _ ⟨d, hd, rfl⟩))⟩
          obtain ⟨_, ⟨d, hd, rfl⟩, hdU⟩ := hdir (some '' D) (hDne.image _) hD'dir (some s) hlub hsU
          exact ⟨d, hd, hdU⟩
      · exact ⟨fun hU ↦ (hpU (point_mem_of_isOpen hU hUne)).elim,
          fun hU ↦ (hpU ((isSaturated_iff.1 hU.1).1 hUne)).elim⟩

/-- If the closed extension of `X` has the Scott topology, then `X` has the Scott topology. -/
theorem scottTopologySpace_of_closedExtension [ScottTopologySpace (ClosedExtension X)] :
    ScottTopologySpace X where
  isOpen_iff_isScottOpenSpec U := by
    have hptScott : IsScottOpenSpec ({point} : Set (ClosedExtension X)) :=
      (ScottTopologySpace.isOpen_iff_isScottOpenSpec _).1 isOpen_singleton_point
    constructor
    · intro hU
      have hU' := (ScottTopologySpace.isOpen_iff_isScottOpenSpec _).1 (isOpen_insert_point_image hU)
      refine ⟨by simpa using (isSaturated_iff.1 hU'.1).2, fun D hDne hDdir s hs hsU ↦ ?_⟩
      have hD'dir : DirectedOn SpecLE (some '' D) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
        exact ⟨some c, ⟨c, hc, rfl⟩, specLE_some_some_iff.2 hac, specLE_some_some_iff.2 hbc⟩
      have hlub : IsSpecLUB (some '' D) (some s) :=
        ⟨by rintro _ ⟨d, hd, rfl⟩; exact specLE_some_some_iff.2 (hs.1 d hd),
          fun u hu ↦ by
            cases u with
            | point => exact specLE_point_right _
            | coe u₀ =>
              exact specLE_some_some_iff.2
                (hs.2 u₀ fun d hd ↦ specLE_some_some_iff.1 (hu _ ⟨d, hd, rfl⟩))⟩
      obtain ⟨_, ⟨d, hd, rfl⟩, hdU⟩ :=
        hU'.2 (some '' D) (hDne.image _) hD'dir (some s) hlub (mem_insert_of_mem _ ⟨s, hsU, rfl⟩)
      exact ⟨d, hd, by simpa using hdU⟩
    · rintro ⟨hsat, hdir⟩
      have hU'open : IsOpen (insert point (some '' U)) := by
        rw [ScottTopologySpace.isOpen_iff_isScottOpenSpec]
        refine ⟨isSaturated_insert_point_image hsat, fun D hDne hDdir s hs hsU ↦ ?_⟩
        by_cases hpD : point ∈ D
        · exact ⟨point, hpD, mem_insert _ _⟩
        · cases s with
          | point =>
            obtain ⟨d, hdD, hdpt⟩ := hptScott.2 D hDne hDdir point hs rfl
            exact (hpD (mem_singleton_iff.1 hdpt ▸ hdD)).elim
          | coe s₀ =>
            have hs₀U : s₀ ∈ U := by simpa using hsU
            have hD₀ne : (some ⁻¹' D).Nonempty := by
              obtain ⟨z, hz⟩ := hDne
              cases z with
              | point => exact (hpD hz).elim
              | coe x => exact ⟨x, hz⟩
            have hD₀dir : DirectedOn SpecLE (some ⁻¹' D) := by
              intro a ha b hb
              obtain ⟨c, hc, hac, hbc⟩ := hDdir _ ha _ hb
              cases c with
              | point => exact (hpD hc).elim
              | coe c₀ => exact ⟨c₀, hc, specLE_some_some_iff.1 hac, specLE_some_some_iff.1 hbc⟩
            have hlub : IsSpecLUB (some ⁻¹' D) s₀ :=
              ⟨fun d hd ↦ specLE_some_some_iff.1 (hs.1 (some d) hd),
                fun u hu ↦ specLE_some_some_iff.1 (hs.2 (some u) fun d hd ↦ by
                  cases d with
                  | point => exact (hpD hd).elim
                  | coe x => exact specLE_some_some_iff.2 (hu x hd))⟩
            obtain ⟨d, hd, hdU⟩ := hdir (some ⁻¹' D) hD₀ne hD₀dir s₀ hlub hs₀U
            exact ⟨some d, hd, mem_insert_of_mem _ ⟨d, hdU, rfl⟩⟩
      simpa using hU'open.1

end Transfers

end ClosedExtension

/-! ### Binary products (`X × Y`) -/

section Prod

variable {X : Type u} {Y : Type v}

/-- A product of nonempty types is finite if and only if both factors are finite. -/
theorem finite_prod_iff [Nonempty X] [Nonempty Y] : Finite (X × Y) ↔ Finite X ∧ Finite Y :=
  ⟨fun _ ↦ ⟨Finite.of_injective (fun x : X ↦ (x, Classical.arbitrary Y))
        (fun _ _ h ↦ congrArg Prod.fst h),
      Finite.of_injective (fun y : Y ↦ (Classical.arbitrary X, y))
        (fun _ _ h ↦ congrArg Prod.snd h)⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

private theorem specLE_prod_iff {p q : X × Y} :
    SpecLE p q ↔ SpecLE p.1 q.1 ∧ SpecLE p.2 q.2 := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp only [specLE_iff_specializes, specializes_prod]

private theorem saturation_singleton_prod (p : X × Y) :
    saturation ({p} : Set (X × Y)) = saturation ({p.1} : Set X) ×ˢ saturation ({p.2} : Set Y) := by
  ext ⟨a, b⟩
  simp [saturation_singleton_eq, specLE_prod_iff]

private theorem isSaturated_prod {S : Set X} {T : Set Y} (hS : IsSaturated S) (hT : IsSaturated T) :
    IsSaturated (S ×ˢ T) :=
  isSaturated_iff_forall_specLE.2 fun p hp q hpq ↦
    ⟨isSaturated_iff_forall_specLE.1 hS p.1 hp.1 q.1 (specLE_prod_iff.1 hpq).1,
      isSaturated_iff_forall_specLE.1 hT p.2 hp.2 q.2 (specLE_prod_iff.1 hpq).2⟩

private theorem isCompact_slice_of_isCompact_isSaturated {K : Set (X × Y)}
    (hK : IsCompact K) (hS : IsSaturated K) (y : Y) :
    IsCompact {x : X | (x, y) ∈ K} ∧ IsSaturated {x : X | (x, y) ∈ K} := by
  refine ⟨?_, isSaturated_iff_forall_specLE.2 fun a ha b hab ↦
    isSaturated_iff_forall_specLE.1 hS (a, y) ha (b, y) (specLE_prod_iff.2 ⟨hab, specLE_refl y⟩)⟩
  have hcl : IsClosed ((univ : Set X) ×ˢ closure ({y} : Set Y)) :=
    isClosed_univ.prod isClosed_closure
  have hc : IsCompact (Prod.fst '' (K ∩ (univ ×ˢ closure ({y} : Set Y)))) :=
    (hK.inter_right hcl).image continuous_fst
  have hEq : Prod.fst '' (K ∩ (univ ×ˢ closure ({y} : Set Y))) = {x : X | (x, y) ∈ K} := by
    ext x
    constructor
    · rintro ⟨⟨x', y'⟩, ⟨hxy', _, hy'⟩, rfl⟩
      exact isSaturated_iff_forall_specLE.1 hS (x', y') hxy' (x', y)
        (specLE_prod_iff.2 ⟨specLE_refl x', hy'⟩)
    · intro hx
      exact ⟨(x, y), ⟨hx, trivial, subset_closure rfl⟩, rfl⟩
  rwa [← hEq]

/-- The product of two $T_D$ spaces is $T_D$. -/
instance [TDSpace X] [TDSpace Y] : TDSpace (X × Y) where
  isLocallyClosed_singleton p := by
    obtain ⟨U₁, F₁, hU₁, hF₁, hEq₁⟩ := TDSpace.isLocallyClosed_singleton p.1
    obtain ⟨U₂, F₂, hU₂, hF₂, hEq₂⟩ := TDSpace.isLocallyClosed_singleton p.2
    refine ⟨U₁ ×ˢ U₂, F₁ ×ˢ F₂, hU₁.prod hU₂, hF₁.prod hF₂, ?_⟩
    rw [prod_inter_prod, ← hEq₁, ← hEq₂, singleton_prod_singleton]

/-- A product of nonempty spaces is $T_D$ if and only if both factors are $T_D$. -/
theorem tdSpace_prod_iff [Nonempty X] [Nonempty Y] : TDSpace (X × Y) ↔ TDSpace X ∧ TDSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun x ↦ ?_⟩, ⟨fun y ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · have hpre := (h.isLocallyClosed_singleton (x, Classical.arbitrary Y)).preimage
      (continuous_id.prodMk (continuous_const (y := Classical.arbitrary Y)))
    convert hpre using 1; ext a; simp
  · have hpre := (h.isLocallyClosed_singleton (Classical.arbitrary X, y)).preimage
      ((continuous_const (y := Classical.arbitrary X)).prodMk continuous_id)
    convert hpre using 1; ext b; simp

/-- The product of two $d$-spaces is a $d$-space. -/
instance [DSpace X] [DSpace Y] : DSpace (X × Y) := by
  have : T0Space X := DSpace.t0
  have : T0Space Y := DSpace.t0
  refine ⟨inferInstance, fun D hDne hDdir ↦ ?_⟩
  have hD₁dir : DirectedOn SpecLE (Prod.fst '' D) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
    exact ⟨c.1, ⟨c, hc, rfl⟩, (specLE_prod_iff.1 hac).1, (specLE_prod_iff.1 hbc).1⟩
  have hD₂dir : DirectedOn SpecLE (Prod.snd '' D) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
    exact ⟨c.2, ⟨c, hc, rfl⟩, (specLE_prod_iff.1 hac).2, (specLE_prod_iff.1 hbc).2⟩
  obtain ⟨s₁, hs₁, hs₁cl⟩ := DSpace.exists_lub_and_mem_closure (Prod.fst '' D) (hDne.image _) hD₁dir
  obtain ⟨s₂, hs₂, hs₂cl⟩ := DSpace.exists_lub_and_mem_closure (Prod.snd '' D) (hDne.image _) hD₂dir
  refine ⟨(s₁, s₂), ⟨fun d hd ↦ specLE_prod_iff.2 ⟨hs₁.1 d.1 ⟨d, hd, rfl⟩, hs₂.1 d.2 ⟨d, hd, rfl⟩⟩,
    fun u hu ↦ specLE_prod_iff.2
      ⟨hs₁.2 u.1 fun a ⟨d, hd, hEq⟩ ↦ hEq ▸ (specLE_prod_iff.1 (hu d hd)).1,
       hs₂.2 u.2 fun b ⟨d, hd, hEq⟩ ↦ hEq ▸ (specLE_prod_iff.1 (hu d hd)).2⟩⟩, ?_⟩
  rw [mem_closure_iff]
  intro W hW hsW
  obtain ⟨U, V, hU, hV, hs₁U, hs₂V, hUV⟩ := isOpen_prod_iff.1 hW s₁ s₂ hsW
  obtain ⟨_, haU, ⟨d₁, hd₁, rfl⟩⟩ := mem_closure_iff.1 hs₁cl U hU hs₁U
  obtain ⟨_, hbV, ⟨d₂, hd₂, rfl⟩⟩ := mem_closure_iff.1 hs₂cl V hV hs₂V
  obtain ⟨d, hd, h1d, h2d⟩ := hDdir d₁ hd₁ d₂ hd₂
  have hdU : d.1 ∈ U := specLE_iff_forall_isOpen.1 (specLE_prod_iff.1 h1d).1 U hU haU
  have hdV : d.2 ∈ V := specLE_iff_forall_isOpen.1 (specLE_prod_iff.1 h2d).2 V hV hbV
  exact ⟨d, hUV ⟨hdU, hdV⟩, hd⟩

/-- A product of nonempty spaces is a $d$-space if and only if both factors are $d$-spaces. -/
theorem dSpace_prod_iff [Nonempty X] [Nonempty Y] : DSpace (X × Y) ↔ DSpace X ∧ DSpace Y := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have ⟨hT0X, hT0Y⟩ := t0Space_prod_iff.1 h.t0
  refine ⟨⟨hT0X, fun D hDne hDdir ↦ ?_⟩, ⟨hT0Y, fun D hDne hDdir ↦ ?_⟩⟩
  · let y₀ : Y := Classical.arbitrary Y
    have hD'dir : DirectedOn SpecLE (D ×ˢ ({y₀} : Set Y)) := by
      rintro ⟨a, _⟩ ⟨ha, rfl⟩ ⟨b, _⟩ ⟨hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨(c, y₀), ⟨hc, rfl⟩, specLE_prod_iff.2 ⟨hac, specLE_refl y₀⟩,
        specLE_prod_iff.2 ⟨hbc, specLE_refl y₀⟩⟩
    obtain ⟨s, hs, hscl⟩ := h.exists_lub_and_mem_closure (D ×ˢ {y₀})
      (hDne.prod (singleton_nonempty y₀)) hD'dir
    refine ⟨s.1, ⟨fun d hd ↦ (specLE_prod_iff.1 (hs.1 (d, y₀) ⟨hd, rfl⟩)).1, fun u hu ↦ ?_⟩, ?_⟩
    · exact (specLE_prod_iff.1 (hs.2 (u, y₀) fun p hp ↦
        specLE_prod_iff.2 ⟨hu p.1 hp.1, (mem_singleton_iff.1 hp.2) ▸ specLE_refl y₀⟩)).1
    · have h1 := image_closure_subset_closure_image continuous_fst ⟨s, hscl, rfl⟩
      rwa [fst_image_prod D (singleton_nonempty y₀)] at h1
  · let x₀ : X := Classical.arbitrary X
    have hD'dir : DirectedOn SpecLE (({x₀} : Set X) ×ˢ D) := by
      rintro ⟨_, a⟩ ⟨rfl, ha⟩ ⟨_, b⟩ ⟨rfl, hb⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨(x₀, c), ⟨rfl, hc⟩, specLE_prod_iff.2 ⟨specLE_refl x₀, hac⟩,
        specLE_prod_iff.2 ⟨specLE_refl x₀, hbc⟩⟩
    obtain ⟨s, hs, hscl⟩ := h.exists_lub_and_mem_closure ({x₀} ×ˢ D)
      ((singleton_nonempty x₀).prod hDne) hD'dir
    refine ⟨s.2, ⟨fun d hd ↦ (specLE_prod_iff.1 (hs.1 (x₀, d) ⟨rfl, hd⟩)).2, fun u hu ↦ ?_⟩, ?_⟩
    · exact (specLE_prod_iff.1 (hs.2 (x₀, u) fun p hp ↦
        specLE_prod_iff.2 ⟨(mem_singleton_iff.1 hp.1) ▸ specLE_refl x₀, hu p.2 hp.2⟩)).2
    · have h1 := image_closure_subset_closure_image continuous_snd ⟨s, hscl, rfl⟩
      rwa [snd_image_prod (singleton_nonempty x₀) D] at h1

/-- The product of two sober spaces is sober. -/
instance [SoberSpace X] [SoberSpace Y] : SoberSpace (X × Y) where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    have hF₁irr : IsIrreducible (closure (Prod.fst '' F)) :=
      (hFirr.image Prod.fst continuous_fst.continuousOn).closure
    have hF₂irr : IsIrreducible (closure (Prod.snd '' F)) :=
      (hFirr.image Prod.snd continuous_snd.continuousOn).closure
    obtain ⟨x, hxgen⟩ := QuasiSober.sober hF₁irr isClosed_closure
    obtain ⟨y, hygen⟩ := QuasiSober.sober hF₂irr isClosed_closure
    have hxyF : (x, y) ∈ F := by
      rw [← hFcl.closure_eq, mem_closure_iff]
      intro W hW hxyW
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.1 hW x y hxyW
      have hxcl : x ∈ closure (Prod.fst '' F) := hxgen.mem
      have hycl : y ∈ closure (Prod.snd '' F) := hygen.mem
      obtain ⟨_, haU, ⟨p₁, hp₁F, rfl⟩⟩ := mem_closure_iff.1 hxcl U hU hxU
      obtain ⟨_, hbV, ⟨p₂, hp₂F, rfl⟩⟩ := mem_closure_iff.1 hycl V hV hyV
      obtain ⟨p, hpF, hpU, hpV⟩ := hFirr.isPreirreducible (U ×ˢ univ) (univ ×ˢ V)
        (hU.prod isOpen_univ) (isOpen_univ.prod hV) ⟨p₁, hp₁F, haU, trivial⟩
        ⟨p₂, hp₂F, trivial, hbV⟩
      exact ⟨p, hUV ⟨hpU.1, hpV.2⟩, hpF⟩
    refine ⟨(x, y), ?_⟩
    rw [IsGenericPoint]
    refine subset_antisymm (closure_minimal (singleton_subset_iff.2 hxyF) hFcl) fun p hp ↦ ?_
    rw [← singleton_prod_singleton, closure_prod_eq, hxgen.def, hygen.def]
    exact ⟨subset_closure ⟨p, hp, rfl⟩, subset_closure ⟨p, hp, rfl⟩⟩

/-- A product of nonempty spaces is sober if and only if both factors are sober. -/
theorem soberSpace_prod_iff [Nonempty X] [Nonempty Y] :
    SoberSpace (X × Y) ↔ SoberSpace X ∧ SoberSpace Y := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have := h.toQuasiSober
  have ⟨hT0X, hT0Y⟩ := t0Space_prod_iff.1 h.toT0Space
  refine ⟨{ toT0Space := hT0X, sober := fun {F} hFirr hFcl ↦ ?_ },
    { toT0Space := hT0Y, sober := fun {F} hFirr hFcl ↦ ?_ }⟩
  · let y₀ : Y := Classical.arbitrary Y
    have hF'cl : IsClosed (F ×ˢ closure ({y₀} : Set Y)) := hFcl.prod isClosed_closure
    have hF'eq : closure (F ×ˢ ({y₀} : Set Y)) = F ×ˢ closure ({y₀} : Set Y) := by
      rw [closure_prod_eq, hFcl.closure_eq]
    have hF'irr : IsIrreducible (F ×ˢ closure ({y₀} : Set Y)) := by
      rw [← hF'eq]
      have himg : (fun x : X ↦ (x, y₀)) '' F = F ×ˢ ({y₀} : Set Y) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [← himg]
      exact (hFirr.image _ (continuous_id.prodMk continuous_const).continuousOn).closure
    obtain ⟨⟨x, y⟩, hgen⟩ := QuasiSober.sober hF'irr hF'cl
    refine ⟨x, ?_⟩
    rw [IsGenericPoint]
    have hEq : closure ({x} : Set X) ×ˢ closure ({y} : Set Y) = F ×ˢ closure ({y₀} : Set Y) := by
      simpa [← singleton_prod_singleton, closure_prod_eq] using hgen.def
    ext a
    constructor
    · intro ha
      have : (a, y) ∈ F ×ˢ closure ({y₀} : Set Y) :=
        hEq ▸ ⟨ha, subset_closure rfl⟩
      exact this.1
    · intro ha
      have : (a, y₀) ∈ closure ({x} : Set X) ×ˢ closure ({y} : Set Y) :=
        hEq.symm ▸ ⟨ha, subset_closure rfl⟩
      exact this.1
  · let x₀ : X := Classical.arbitrary X
    have hF'cl : IsClosed (closure ({x₀} : Set X) ×ˢ F) := isClosed_closure.prod hFcl
    have hF'eq : closure (({x₀} : Set X) ×ˢ F) = closure ({x₀} : Set X) ×ˢ F := by
      rw [closure_prod_eq, hFcl.closure_eq]
    have hF'irr : IsIrreducible (closure ({x₀} : Set X) ×ˢ F) := by
      rw [← hF'eq]
      have himg : (fun y : Y ↦ (x₀, y)) '' F = ({x₀} : Set X) ×ˢ F := by
        ext ⟨a, b⟩; simp [eq_comm, and_comm]
      rw [← himg]
      exact (hFirr.image _ (continuous_const.prodMk continuous_id).continuousOn).closure
    obtain ⟨⟨x, y⟩, hgen⟩ := QuasiSober.sober hF'irr hF'cl
    refine ⟨y, ?_⟩
    rw [IsGenericPoint]
    have hEq : closure ({x} : Set X) ×ˢ closure ({y} : Set Y) = closure ({x₀} : Set X) ×ˢ F := by
      simpa [← singleton_prod_singleton, closure_prod_eq] using hgen.def
    ext b
    constructor
    · intro hb
      have : (x, b) ∈ closure ({x₀} : Set X) ×ˢ F :=
        hEq ▸ ⟨subset_closure rfl, hb⟩
      exact this.2
    · intro hb
      have : (x₀, b) ∈ closure ({x} : Set X) ×ˢ closure ({y} : Set Y) :=
        hEq.symm ▸ ⟨subset_closure rfl, hb⟩
      exact this.2

/-- The product of two $B$-spaces is a $B$-space. -/
instance [BSpace X] [BSpace Y] : BSpace (X × Y) where
  exists_open_saturation W hW p hp := by
    obtain ⟨U, V, hU, hV, hp₁, hp₂, hUV⟩ := isOpen_prod_iff.1 hW p.1 p.2 hp
    obtain ⟨x', hx'U, hopen₁, hp₁x'⟩ := BSpace.exists_open_saturation U hU p.1 hp₁
    obtain ⟨y', hy'V, hopen₂, hp₂y'⟩ := BSpace.exists_open_saturation V hV p.2 hp₂
    refine ⟨(x', y'), hUV ⟨hx'U, hy'V⟩, ?_, ?_⟩
    · rw [saturation_singleton_prod]; exact hopen₁.prod hopen₂
    · rw [saturation_singleton_prod]; exact ⟨hp₁x', hp₂y'⟩

/-- A product of nonempty spaces is a $B$-space if and only if both factors are $B$-spaces. -/
theorem bSpace_prod_iff [Nonempty X] [Nonempty Y] : BSpace (X × Y) ↔ BSpace X ∧ BSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun U hU x hx ↦ ?_⟩, ⟨fun V hV y hy ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · let y₀ : Y := Classical.arbitrary Y
    obtain ⟨⟨x', y'⟩, ⟨hx'U, _⟩, hopen, hmem⟩ :=
      h.exists_open_saturation (U ×ˢ univ) (hU.prod isOpen_univ) (x, y₀) ⟨hx, trivial⟩
    rw [saturation_singleton_prod] at hopen hmem
    have hpre : (fun a : X ↦ (a, y₀)) ⁻¹' (saturation ({x'} : Set X) ×ˢ saturation ({y'} : Set Y)) =
        saturation ({x'} : Set X) := by
      ext a; simp [hmem.2]
    exact ⟨x', hx'U, hpre ▸ hopen.preimage (continuous_id.prodMk continuous_const), hmem.1⟩
  · let x₀ : X := Classical.arbitrary X
    obtain ⟨⟨x', y'⟩, ⟨_, hy'V⟩, hopen, hmem⟩ :=
      h.exists_open_saturation (univ ×ˢ V) (isOpen_univ.prod hV) (x₀, y) ⟨trivial, hy⟩
    rw [saturation_singleton_prod] at hopen hmem
    have hpre : (fun b : Y ↦ (x₀, b)) ⁻¹' (saturation ({x'} : Set X) ×ˢ saturation ({y'} : Set Y)) =
        saturation ({y'} : Set Y) := by
      ext b; simp [hmem.1]
    exact ⟨y', hy'V, hpre ▸ hopen.preimage (continuous_const.prodMk continuous_id), hmem.2⟩

/-- The product of two $C$-spaces is a $C$-space. -/
instance [CSpace X] [CSpace Y] : CSpace (X × Y) where
  exists_mem_interior_saturation W hW p hp := by
    obtain ⟨U, V, hU, hV, hp₁, hp₂, hUV⟩ := isOpen_prod_iff.1 hW p.1 p.2 hp
    obtain ⟨x', hx'U, hp₁int⟩ := CSpace.exists_mem_interior_saturation U hU p.1 hp₁
    obtain ⟨y', hy'V, hp₂int⟩ := CSpace.exists_mem_interior_saturation V hV p.2 hp₂
    refine ⟨(x', y'), hUV ⟨hx'U, hy'V⟩, ?_⟩
    rw [saturation_singleton_prod, interior_prod_eq]
    exact ⟨hp₁int, hp₂int⟩

/-- A product of nonempty spaces is a $C$-space if and only if both factors are $C$-spaces. -/
theorem cSpace_prod_iff [Nonempty X] [Nonempty Y] : CSpace (X × Y) ↔ CSpace X ∧ CSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun U hU x hx ↦ ?_⟩, ⟨fun V hV y hy ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · let y₀ : Y := Classical.arbitrary Y
    obtain ⟨⟨x', y'⟩, ⟨hx'U, _⟩, hint⟩ :=
      h.exists_mem_interior_saturation (U ×ˢ univ) (hU.prod isOpen_univ) (x, y₀) ⟨hx, trivial⟩
    rw [saturation_singleton_prod, interior_prod_eq] at hint
    exact ⟨x', hx'U, hint.1⟩
  · let x₀ : X := Classical.arbitrary X
    obtain ⟨⟨x', y'⟩, ⟨_, hy'V⟩, hint⟩ :=
      h.exists_mem_interior_saturation (univ ×ˢ V) (isOpen_univ.prod hV) (x₀, y) ⟨trivial, hy⟩
    rw [saturation_singleton_prod, interior_prod_eq] at hint
    exact ⟨y', hy'V, hint.2⟩

/-- The product of two core-compact spaces is core-compact. -/
instance [CoreCompactSpace X] [CoreCompactSpace Y] : CoreCompactSpace (X × Y) where
  exists_wayBelowOpen W hW p hp := by
    obtain ⟨U, V, hU, hV, hp₁, hp₂, hUV⟩ := isOpen_prod_iff.1 hW p.1 p.2 hp
    obtain ⟨U₀, hU₀, hp₁U₀, hU₀U⟩ := CoreCompactSpace.exists_wayBelowOpen U hU p.1 hp₁
    obtain ⟨V₀, hV₀, hp₂V₀, hV₀V⟩ := CoreCompactSpace.exists_wayBelowOpen V hV p.2 hp₂
    refine ⟨U₀ ×ˢ V₀, hU₀.prod hV₀, ⟨hp₁U₀, hp₂V₀⟩, ?_⟩
    refine (WayBelowOpen.mono subset_rfl ?_ hUV)
    refine ⟨prod_mono hU₀U.1 hV₀V.1, fun 𝒰 h𝒰 hcov ↦ ?_⟩
    have hslice : ∀ a ∈ U, ∃ (G : Set X) (ℱ : Set (Set (X × Y))),
        IsOpen G ∧ a ∈ G ∧ ℱ ⊆ 𝒰 ∧ ℱ.Finite ∧ G ×ˢ V₀ ⊆ ⋃₀ ℱ := by
      intro a haU
      let 𝒱 : Set (Set Y) :=
        {B : Set Y | IsOpen B ∧ ∃ A : Set X, IsOpen A ∧ a ∈ A ∧ ∃ O ∈ 𝒰, A ×ˢ B ⊆ O}
      have h𝒱cov : V ⊆ ⋃₀ 𝒱 := fun b hbV ↦ by
        obtain ⟨O, hO𝒰, habO⟩ := mem_sUnion.1 (hcov (mk_mem_prod haU hbV))
        obtain ⟨A, B, hA, hB, haA, hbB, hABO⟩ := isOpen_prod_iff.1 (h𝒰 O hO𝒰) a b habO
        exact mem_sUnion.2 ⟨B, ⟨hB, A, hA, haA, O, hO𝒰, hABO⟩, hbB⟩
      obtain ⟨𝒢, h𝒢sub, h𝒢fin, hV₀cov⟩ := hV₀V.2 𝒱 (fun _ hB ↦ hB.1) h𝒱cov
      have hch : ∀ B : 𝒢, ∃ A : Set X, IsOpen A ∧ a ∈ A ∧ ∃ O ∈ 𝒰, A ×ˢ B.val ⊆ O :=
        fun B ↦ (h𝒢sub B.property).2
      choose A hAopen haA hOex using hch
      choose O hO𝒰 hABO using hOex
      have : Finite 𝒢 := h𝒢fin.to_subtype
      refine ⟨⋂ B : 𝒢, A B, range O, isOpen_iInter_of_finite hAopen, mem_iInter.2 haA,
        by rintro _ ⟨B, rfl⟩; exact hO𝒰 B, finite_range O, fun ⟨x, y⟩ ⟨hxG, hyV₀⟩ ↦ ?_⟩
      obtain ⟨B, hB𝒢, hyB⟩ := mem_sUnion.1 (hV₀cov hyV₀)
      exact mem_sUnion.2 ⟨O ⟨B, hB𝒢⟩, mem_range_self _,
        hABO ⟨B, hB𝒢⟩ ⟨mem_iInter.1 hxG ⟨B, hB𝒢⟩, hyB⟩⟩
    let 𝒢_X : Set (Set X) :=
      {G : Set X | IsOpen G ∧ ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ G ×ˢ V₀ ⊆ ⋃₀ ℱ}
    have h𝒢Xcov : U ⊆ ⋃₀ 𝒢_X := fun a haU ↦ by
      obtain ⟨G, ℱ, hGopen, haG, hℱsub, hℱfin, hGV₀⟩ := hslice a haU
      exact mem_sUnion.2 ⟨G, ⟨hGopen, ℱ, hℱsub, hℱfin, hGV₀⟩, haG⟩
    obtain ⟨ℋ, hℋsub, hℋfin, hU₀cov⟩ := hU₀U.2 𝒢_X (fun _ hG ↦ hG.1) h𝒢Xcov
    have hch : ∀ G : ℋ, ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ G.val ×ˢ V₀ ⊆ ⋃₀ ℱ := fun G ↦ (hℋsub G.property).2
    choose ℱ hℱsub hℱfin hGV₀ using hch
    have : Finite ℋ := hℋfin.to_subtype
    refine ⟨⋃ G : ℋ, ℱ G, iUnion_subset hℱsub, finite_iUnion hℱfin, fun ⟨x, y⟩ ⟨hxU₀, hyV₀⟩ ↦ ?_⟩
    obtain ⟨G, hGℋ, hxG⟩ := mem_sUnion.1 (hU₀cov hxU₀)
    obtain ⟨O, hOℱ, hxyO⟩ := mem_sUnion.1 (hGV₀ ⟨G, hGℋ⟩ ⟨hxG, hyV₀⟩)
    exact mem_sUnion.2 ⟨O, mem_iUnion.2 ⟨⟨G, hGℋ⟩, hOℱ⟩, hxyO⟩

/-- A product of nonempty spaces is core-compact if and only if both factors are core-compact. -/
theorem coreCompactSpace_prod_iff [Nonempty X] [Nonempty Y] :
    CoreCompactSpace (X × Y) ↔ CoreCompactSpace X ∧ CoreCompactSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun U hU x hx ↦ ?_⟩, ⟨fun V hV y hy ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · let y₀ : Y := Classical.arbitrary Y
    obtain ⟨W, hW, hxW, hWU, hwb⟩ :=
      h.exists_wayBelowOpen (U ×ˢ univ) (hU.prod isOpen_univ) (x, y₀) ⟨hx, trivial⟩
    refine ⟨(fun a ↦ (a, y₀)) ⁻¹' W, hW.preimage (continuous_id.prodMk continuous_const),
      hxW, fun a ha ↦ (hWU ha).1, fun 𝒰 h𝒰 hcov ↦ ?_⟩
    let 𝒰' : Set (Set (X × Y)) := (fun A ↦ A ×ˢ (univ : Set Y)) '' 𝒰
    have hcov' : U ×ˢ univ ⊆ ⋃₀ 𝒰' := fun ⟨a, b⟩ ⟨haU, _⟩ ↦ by
      obtain ⟨A, hA𝒰, haA⟩ := mem_sUnion.1 (hcov haU)
      exact mem_sUnion.2 ⟨A ×ˢ univ, ⟨A, hA𝒰, rfl⟩, haA, trivial⟩
    obtain ⟨ℱ', hℱ'sub, hℱ'fin, hWcov⟩ :=
      hwb 𝒰' (by rintro _ ⟨A, hA, rfl⟩; exact (h𝒰 A hA).prod isOpen_univ) hcov'
    refine ⟨(fun O : Set (X × Y) ↦ (fun a ↦ (a, y₀)) ⁻¹' O) '' ℱ', ?_, hℱ'fin.image _,
      fun a ha ↦ ?_⟩
    · rintro _ ⟨O, hO, rfl⟩
      obtain ⟨A, hA, rfl⟩ := hℱ'sub hO
      simpa using hA
    · obtain ⟨O, hOℱ, haO⟩ := mem_sUnion.1 (hWcov ha)
      exact mem_sUnion.2 ⟨(fun a ↦ (a, y₀)) ⁻¹' O, ⟨O, hOℱ, rfl⟩, haO⟩
  · let x₀ : X := Classical.arbitrary X
    obtain ⟨W, hW, hyW, hWV, hwb⟩ :=
      h.exists_wayBelowOpen (univ ×ˢ V) (isOpen_univ.prod hV) (x₀, y) ⟨trivial, hy⟩
    refine ⟨(fun b ↦ (x₀, b)) ⁻¹' W, hW.preimage (continuous_const.prodMk continuous_id),
      hyW, fun b hb ↦ (hWV hb).2, fun 𝒰 h𝒰 hcov ↦ ?_⟩
    let 𝒰' : Set (Set (X × Y)) := (fun B ↦ (univ : Set X) ×ˢ B) '' 𝒰
    have hcov' : univ ×ˢ V ⊆ ⋃₀ 𝒰' := fun ⟨a, b⟩ ⟨_, hbV⟩ ↦ by
      obtain ⟨B, hB𝒰, hbB⟩ := mem_sUnion.1 (hcov hbV)
      exact mem_sUnion.2 ⟨univ ×ˢ B, ⟨B, hB𝒰, rfl⟩, trivial, hbB⟩
    obtain ⟨ℱ', hℱ'sub, hℱ'fin, hWcov⟩ :=
      hwb 𝒰' (by rintro _ ⟨B, hB, rfl⟩; exact isOpen_univ.prod (h𝒰 B hB)) hcov'
    refine ⟨(fun O : Set (X × Y) ↦ (fun b ↦ (x₀, b)) ⁻¹' O) '' ℱ', ?_, hℱ'fin.image _,
      fun b hb ↦ ?_⟩
    · rintro _ ⟨O, hO, rfl⟩
      obtain ⟨B, hB, rfl⟩ := hℱ'sub hO
      simpa using hB
    · obtain ⟨O, hOℱ, hbO⟩ := mem_sUnion.1 (hWcov hb)
      exact mem_sUnion.2 ⟨(fun b ↦ (x₀, b)) ⁻¹' O, ⟨O, hOℱ, rfl⟩, hbO⟩

/-- The product of two spaces with a basis of compact open sets has one. -/
instance [PrespectralSpace X] [PrespectralSpace Y] : PrespectralSpace (X × Y) where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun p W hp hW ↦ ?_
    obtain ⟨U, V, hU, hV, hp₁, hp₂, hUV⟩ := isOpen_prod_iff.1 hW p.1 p.2 hp
    obtain ⟨K₁, ⟨hK₁o, hK₁c⟩, hp₁K, hK₁U⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hp₁ hU
    obtain ⟨K₂, ⟨hK₂o, hK₂c⟩, hp₂K, hK₂V⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hp₂ hV
    exact ⟨K₁ ×ˢ K₂, ⟨hK₁o.prod hK₂o, hK₁c.prod hK₂c⟩, ⟨hp₁K, hp₂K⟩,
      (prod_mono hK₁U hK₂V).trans hUV⟩

/-- A product of nonempty spaces has a basis of compact open sets if and only if both factors do. -/
theorem prespectralSpace_prod_iff [Nonempty X] [Nonempty Y] :
    PrespectralSpace (X × Y) ↔ PrespectralSpace X ∧ PrespectralSpace Y := by
  refine ⟨fun h ↦ ⟨⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ hK ↦ hK.1) fun x U hx hU ↦ ?_⟩,
      ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ hK ↦ hK.1) fun y V hy hV ↦ ?_⟩⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
  · let y₀ : Y := Classical.arbitrary Y
    obtain ⟨K, ⟨hKo, hKc⟩, hxK, hKU⟩ :=
      h.isTopologicalBasis.exists_subset_of_mem_open (show (x, y₀) ∈ U ×ˢ univ from ⟨hx, trivial⟩)
        (hU.prod isOpen_univ)
    exact ⟨Prod.fst '' K, ⟨isOpenMap_fst K hKo, hKc.image continuous_fst⟩, ⟨(x, y₀), hxK, rfl⟩,
      by rintro _ ⟨p, hpK, rfl⟩; exact (hKU hpK).1⟩
  · let x₀ : X := Classical.arbitrary X
    obtain ⟨K, ⟨hKo, hKc⟩, hyK, hKV⟩ :=
      h.isTopologicalBasis.exists_subset_of_mem_open (show (x₀, y) ∈ univ ×ˢ V from ⟨trivial, hy⟩)
        (isOpen_univ.prod hV)
    exact ⟨Prod.snd '' K, ⟨isOpenMap_snd K hKo, hKc.image continuous_snd⟩, ⟨(x₀, y), hyK, rfl⟩,
      by rintro _ ⟨p, hpK, rfl⟩; exact (hKV hpK).2⟩

/-- The product of two Noetherian spaces is Noetherian. -/
instance [NoetherianSpace X] [NoetherianSpace Y] : NoetherianSpace (X × Y) := by
  have hwf : WellFoundedLT (Closeds X) := ((noetherianSpace_tfae X).out 1 2).1 ‹NoetherianSpace X›
  have hkey : ∀ F : Closeds X, ∀ 𝒰 : Set (Set (X × Y)), (∀ U ∈ 𝒰, IsOpen U) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ (⋃₀ 𝒰) ∩ ((F : Set X) ×ˢ univ) ⊆ ⋃₀ ℱ := by
    intro F
    refine @WellFounded.induction (Closeds X) (· < ·) hwf
      (fun F ↦ ∀ 𝒰 : Set (Set (X × Y)), (∀ U ∈ 𝒰, IsOpen U) →
        ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ (⋃₀ 𝒰) ∩ ((F : Set X) ×ˢ univ) ⊆ ⋃₀ ℱ) F ?_
    intro F ih 𝒰 h𝒰
    by_cases hFne : (F : Set X).Nonempty
    · by_cases hFirr : IsIrreducible (F : Set X)
      · let ℬ : Set (Set Y) :=
          {B : Set Y | IsOpen B ∧ ∃ A : Set X, IsOpen A ∧ (A ∩ F).Nonempty ∧
            ∃ U ∈ 𝒰, A ×ˢ B ⊆ U}
        have hVcomp : IsCompact (⋃₀ ℬ) := NoetherianSpace.isCompact (⋃₀ ℬ)
        obtain ⟨ℬ₀, hℬ₀sub, hℬ₀fin, hℬ₀cov⟩ := hVcomp.elim_finite_subcover_image
          (fun B (hB : B ∈ ℬ) ↦ hB.1) (by rw [← sUnion_eq_biUnion])
        have hch : ∀ B : ℬ₀, ∃ A : Set X, IsOpen A ∧ (A ∩ F).Nonempty ∧
            ∃ U ∈ 𝒰, A ×ˢ B.val ⊆ U := fun B ↦ (hℬ₀sub B.property).2
        choose A hAopen hAmeet hUex using hch
        choose U hU𝒰 hABU using hUex
        have : Finite ℬ₀ := hℬ₀fin.to_subtype
        let A_all : Set X := ⋂ B : ℬ₀, A B
        have hAall_open : IsOpen A_all := isOpen_iInter_of_finite hAopen
        have hAall_meet : (A_all ∩ (F : Set X)).Nonempty := by
          classical
          let _ := Fintype.ofFinite ℬ₀
          have hfin : ∀ s : Finset ℬ₀, ((⋂ B ∈ s, A B) ∩ (F : Set X)).Nonempty := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using hFne
            | @insert b s _ ihs =>
              have hopen_s : IsOpen (⋂ B ∈ s, A B) := isOpen_biInter_finset fun B _ ↦ hAopen B
              have h := hFirr.isPreirreducible (A b) (⋂ B ∈ s, A B) (hAopen b) hopen_s
                (by simpa [inter_comm] using hAmeet b) (by simpa [inter_comm] using ihs)
              obtain ⟨x, hxF, hxb, hxs⟩ := h
              refine ⟨x, mem_iInter₂.2 fun B hB ↦ ?_, hxF⟩
              rcases Finset.mem_insert.1 hB with rfl | hBs
              · exact hxb
              · exact mem_iInter₂.1 hxs B hBs
          have h := hfin Finset.univ
          simpa [A_all] using h
        let F' : Closeds X := ⟨(F : Set X) ∩ A_allᶜ, F.isClosed.inter hAall_open.isClosed_compl⟩
        have hF'lt : F' < F := by
          refine lt_of_le_of_ne inter_subset_left fun hEq ↦ ?_
          obtain ⟨x, hxA, hxF⟩ := hAall_meet
          have hxF' : x ∈ (F' : Set X) := by
            have hset : (F' : Set X) = (F : Set X) := congrArg SetLike.coe hEq
            exact hset.symm ▸ hxF
          exact hxF'.2 hxA
        obtain ⟨ℱ', hℱ'sub, hℱ'fin, hℱ'cov⟩ := ih F' hF'lt 𝒰 h𝒰
        refine ⟨ℱ' ∪ range U, union_subset hℱ'sub (by rintro _ ⟨B, rfl⟩; exact hU𝒰 B),
          hℱ'fin.union (finite_range U), fun ⟨x, y⟩ ⟨hxyU, hxF, _⟩ ↦ ?_⟩
        by_cases hxA : x ∈ A_all
        · obtain ⟨W, hW𝒰, hxyW⟩ := mem_sUnion.1 hxyU
          obtain ⟨A', B', hA', hB', hxA', hyB', hA'B'W⟩ :=
            isOpen_prod_iff.1 (h𝒰 W hW𝒰) x y hxyW
          have hB'mem : B' ∈ ℬ := ⟨hB', A', hA', ⟨x, hxA', hxF⟩, W, hW𝒰, hA'B'W⟩
          have hyV : y ∈ ⋃₀ ℬ := mem_sUnion.2 ⟨B', hB'mem, hyB'⟩
          obtain ⟨B, hBℬ₀, hyB⟩ := mem_iUnion₂.1 (hℬ₀cov hyV)
          exact mem_sUnion.2 ⟨U ⟨B, hBℬ₀⟩, Or.inr (mem_range_self _),
            hABU ⟨B, hBℬ₀⟩ ⟨mem_iInter.1 hxA ⟨B, hBℬ₀⟩, hyB⟩⟩
        · obtain ⟨W, hWℱ', hxyW⟩ := mem_sUnion.1 (hℱ'cov ⟨hxyU, ⟨hxF, hxA⟩, trivial⟩)
          exact mem_sUnion.2 ⟨W, Or.inl hWℱ', hxyW⟩
      · have hnotpre : ¬IsPreirreducible (F : Set X) := fun hpre ↦ hFirr ⟨hFne, hpre⟩
        rw [isPreirreducible_iff_isClosed_union_isClosed] at hnotpre
        push Not at hnotpre
        obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hFcov, hnot1, hnot2⟩ := hnotpre
        let F₁ : Closeds X := ⟨(F : Set X) ∩ Z₁, F.isClosed.inter hZ₁⟩
        let F₂ : Closeds X := ⟨(F : Set X) ∩ Z₂, F.isClosed.inter hZ₂⟩
        have hF₁lt : F₁ < F := lt_of_le_of_ne inter_subset_left fun hEq ↦
          hnot1 (by
            have hset : (F : Set X) ∩ Z₁ = (F : Set X) := congrArg SetLike.coe hEq
            exact hset ▸ inter_subset_right)
        have hF₂lt : F₂ < F := lt_of_le_of_ne inter_subset_left fun hEq ↦
          hnot2 (by
            have hset : (F : Set X) ∩ Z₂ = (F : Set X) := congrArg SetLike.coe hEq
            exact hset ▸ inter_subset_right)
        obtain ⟨ℱ₁, hℱ₁sub, hℱ₁fin, hℱ₁cov⟩ := ih F₁ hF₁lt 𝒰 h𝒰
        obtain ⟨ℱ₂, hℱ₂sub, hℱ₂fin, hℱ₂cov⟩ := ih F₂ hF₂lt 𝒰 h𝒰
        refine ⟨ℱ₁ ∪ ℱ₂, union_subset hℱ₁sub hℱ₂sub, hℱ₁fin.union hℱ₂fin,
          fun ⟨x, y⟩ ⟨hxyU, hxF, _⟩ ↦ ?_⟩
        rcases hFcov hxF with hx1 | hx2
        · obtain ⟨W, hW, hxyW⟩ := mem_sUnion.1 (hℱ₁cov ⟨hxyU, ⟨hxF, hx1⟩, trivial⟩)
          exact mem_sUnion.2 ⟨W, Or.inl hW, hxyW⟩
        · obtain ⟨W, hW, hxyW⟩ := mem_sUnion.1 (hℱ₂cov ⟨hxyU, ⟨hxF, hx2⟩, trivial⟩)
          exact mem_sUnion.2 ⟨W, Or.inr hW, hxyW⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      exact ⟨∅, empty_subset _, finite_empty, by simp [hFne]⟩
  refine ((noetherianSpace_tfae (X × Y)).out 1 4).2 fun O ↦ ?_
  refine isCompact_iff_finite_subcover.2 fun {ι} U hUo hUcov ↦ ?_
  let 𝒰 : Set (Set (X × Y)) := range fun i : ι ↦ (O : Set (X × Y)) ∩ U i
  have h𝒰open : ∀ W ∈ 𝒰, IsOpen W := by
    rintro _ ⟨i, rfl⟩; exact O.isOpen.inter (hUo i)
  obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := hkey ⊤ 𝒰 h𝒰open
  have hch : ∀ W : ℱ, ∃ i : ι, (O : Set (X × Y)) ∩ U i = W.val := fun W ↦ hℱsub W.property
  choose idx hidx using hch
  have : Finite ℱ := hℱfin.to_subtype
  classical
  let _ := Fintype.ofFinite ℱ
  refine ⟨Finset.univ.image idx, fun p hpO ↦ ?_⟩
  obtain ⟨i, hpi⟩ := mem_iUnion.1 (hUcov hpO)
  have hpU : p ∈ ⋃₀ 𝒰 := mem_sUnion.2 ⟨(O : Set (X × Y)) ∩ U i, ⟨i, rfl⟩, hpO, hpi⟩
  obtain ⟨W, hWℱ, hpW⟩ := mem_sUnion.1 (hℱcov ⟨hpU, trivial, trivial⟩)
  refine mem_biUnion (Finset.mem_image_of_mem idx (Finset.mem_univ ⟨W, hWℱ⟩)) ?_
  have : p ∈ (O : Set (X × Y)) ∩ U (idx ⟨W, hWℱ⟩) := (hidx ⟨W, hWℱ⟩).symm ▸ hpW
  exact this.2

/-- A product of nonempty spaces is Noetherian if and only if both factors are Noetherian. -/
theorem noetherianSpace_prod_iff [Nonempty X] [Nonempty Y] :
    NoetherianSpace (X × Y) ↔ NoetherianSpace X ∧ NoetherianSpace Y :=
  ⟨fun _ ↦ ⟨(isEmbedding_prodMkLeft (Classical.arbitrary Y)).isInducing.noetherianSpace,
      (isEmbedding_prodMkRight (Classical.arbitrary X)).isInducing.noetherianSpace⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A product of nonempty spaces is locally compact if and only if both factors are. -/
theorem locallyCompactSpace_prod_iff [Nonempty X] [Nonempty Y] :
    LocallyCompactSpace (X × Y) ↔ LocallyCompactSpace X ∧ LocallyCompactSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun x n hn ↦ ?_⟩, ⟨fun y n hn ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  · let y₀ : Y := Classical.arbitrary Y
    obtain ⟨K, hKnhds, hKn, hKcomp⟩ :=
      h.local_compact_nhds (x, y₀) (n ×ˢ univ) (prod_mem_nhds hn univ_mem)
    exact ⟨Prod.fst '' K, isOpenMap_fst.image_mem_nhds hKnhds,
      by rintro _ ⟨p, hpK, rfl⟩; exact (hKn hpK).1, hKcomp.image continuous_fst⟩
  · let x₀ : X := Classical.arbitrary X
    obtain ⟨K, hKnhds, hKn, hKcomp⟩ :=
      h.local_compact_nhds (x₀, y) (univ ×ˢ n) (prod_mem_nhds univ_mem hn)
    exact ⟨Prod.snd '' K, isOpenMap_snd.image_mem_nhds hKnhds,
      by rintro _ ⟨p, hpK, rfl⟩; exact (hKn hpK).2, hKcomp.image continuous_snd⟩

/-- A product of nonempty spaces is Alexandrov if and only if both factors are Alexandrov. -/
theorem alexandrovDiscrete_prod_iff [Nonempty X] [Nonempty Y] :
    AlexandrovDiscrete (X × Y) ↔ AlexandrovDiscrete X ∧ AlexandrovDiscrete Y :=
  ⟨fun _ ↦ ⟨(isEmbedding_prodMkLeft (Classical.arbitrary Y)).isInducing.alexandrovDiscrete,
      (isEmbedding_prodMkRight (Classical.arbitrary X)).isInducing.alexandrovDiscrete⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A product of nonempty spaces is first countable if and only if both factors are. -/
theorem firstCountableTopology_prod_iff [Nonempty X] [Nonempty Y] :
    FirstCountableTopology (X × Y) ↔ FirstCountableTopology X ∧ FirstCountableTopology Y :=
  ⟨fun _ ↦ ⟨firstCountableTopology_of_prod_left (Y := Y),
      firstCountableTopology_of_prod_right (X := X)⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- A product of nonempty spaces is second countable if and only if both factors are. -/
theorem secondCountableTopology_prod_iff [Nonempty X] [Nonempty Y] :
    SecondCountableTopology (X × Y) ↔ SecondCountableTopology X ∧ SecondCountableTopology Y :=
  ⟨fun _ ↦ ⟨secondCountableTopology_of_prod_left (Y := Y),
      secondCountableTopology_of_prod_right (X := X)⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- If `X × Y` is coherent and `Y` is nonempty, then `X` is coherent. -/
theorem coherentSpace_of_prod_left [Nonempty Y] [CoherentSpace (X × Y)] : CoherentSpace X where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    let y₀ : Y := Classical.arbitrary Y
    have hc := CoherentSpace.isCompact_inter
      (K₁ ×ˢ saturation ({y₀} : Set Y)) (K₂ ×ˢ saturation ({y₀} : Set Y))
      (hK₁.prod (isCompact_saturation_singleton y₀))
      (isSaturated_prod hS₁ (isSaturated_saturation {y₀}))
      (hK₂.prod (isCompact_saturation_singleton y₀))
      (isSaturated_prod hS₂ (isSaturated_saturation {y₀}))
    rw [prod_inter_prod, inter_self] at hc
    have h1 := hc.image continuous_fst
    rwa [fst_image_prod _ ⟨y₀, mem_saturation_singleton y₀⟩] at h1

/-- If `X × Y` is coherent and `X` is nonempty, then `Y` is coherent. -/
theorem coherentSpace_of_prod_right [Nonempty X] [CoherentSpace (X × Y)] : CoherentSpace Y := by
  have : CoherentSpace (Y × X) :=
    (Homeomorph.coherentSpace_iff (_root_.Homeomorph.prodComm X Y)).1 inferInstance
  exact coherentSpace_of_prod_left (Y := X)

/-- The product of a coherent space and a finite space is coherent. -/
theorem coherentSpace_prod_of_finite_right [CoherentSpace X] [Finite Y] :
    CoherentSpace (X × Y) where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    have hEq : K₁ ∩ K₂ =
        ⋃ y : Y, ({x : X | (x, y) ∈ K₁} ∩ {x : X | (x, y) ∈ K₂}) ×ˢ ({y} : Set Y) := by
      ext ⟨x, y⟩
      simp
    rw [hEq]
    refine isCompact_iUnion fun y ↦ ?_
    have h1 := isCompact_slice_of_isCompact_isSaturated hK₁ hS₁ y
    have h2 := isCompact_slice_of_isCompact_isSaturated hK₂ hS₂ y
    exact (CoherentSpace.isCompact_inter _ _ h1.1 h1.2 h2.1 h2.2).prod isCompact_singleton

/-- The product of a finite space and a coherent space is coherent. -/
theorem coherentSpace_prod_of_finite_left [Finite X] [CoherentSpace Y] :
    CoherentSpace (X × Y) :=
  (Homeomorph.coherentSpace_iff (_root_.Homeomorph.prodComm X Y)).2
    coherentSpace_prod_of_finite_right

/-- If `X × Y` is well-filtered and `Y` is nonempty, then `X` is well-filtered. -/
theorem wellFilteredSpace_of_prod_left [Nonempty Y] [WellFilteredSpace (X × Y)] :
    WellFilteredSpace X where
  exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub := by
    let y₀ : Y := Classical.arbitrary Y
    let 𝒦' : Set (Set (X × Y)) := (fun K ↦ K ×ˢ saturation ({y₀} : Set Y)) '' 𝒦
    have hdir' : DirectedOn (· ⊇ ·) 𝒦' := by
      rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
      obtain ⟨K₃, hK₃, h1, h2⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
      exact ⟨K₃ ×ˢ saturation ({y₀} : Set Y), ⟨K₃, hK₃, rfl⟩,
        prod_mono h1 subset_rfl, prod_mono h2 subset_rfl⟩
    have hprop' : ∀ C ∈ 𝒦', IsCompact C ∧ IsSaturated C := by
      rintro _ ⟨K, hK, rfl⟩
      exact ⟨(h𝒦 K hK).1.prod (isCompact_saturation_singleton y₀),
        isSaturated_prod (h𝒦 K hK).2 (isSaturated_saturation {y₀})⟩
    have hsub' : ⋂₀ 𝒦' ⊆ U ×ˢ univ := fun ⟨x, y⟩ hxy ↦
      ⟨hsub fun K hK ↦ (hxy _ ⟨K, hK, rfl⟩).1, trivial⟩
    obtain ⟨_, ⟨K, hK, rfl⟩, hKU⟩ := WellFilteredSpace.exists_subset_of_sInter_subset
      𝒦' (h𝒦ne.image _) hdir' hprop' (U ×ˢ univ) (hU.prod isOpen_univ) hsub'
    exact ⟨K, hK, fun x hx ↦ (hKU (mk_mem_prod hx (mem_saturation_singleton y₀))).1⟩

/-- If `X × Y` is well-filtered and `X` is nonempty, then `Y` is well-filtered. -/
theorem wellFilteredSpace_of_prod_right [Nonempty X] [WellFilteredSpace (X × Y)] :
    WellFilteredSpace Y := by
  have : WellFilteredSpace (Y × X) :=
    (Homeomorph.wellFilteredSpace_iff (_root_.Homeomorph.prodComm X Y)).1 inferInstance
  exact wellFilteredSpace_of_prod_left (Y := X)

/-- The product of a well-filtered space and a finite space is well-filtered. -/
theorem wellFilteredSpace_prod_of_finite_right [WellFilteredSpace X] [Finite Y] :
    WellFilteredSpace (X × Y) where
  exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦 W hW hsub := by
    have hslice : ∀ y : Y, ∃ K ∈ 𝒦, {x : X | (x, y) ∈ K} ⊆ {x : X | (x, y) ∈ W} := by
      intro y
      let 𝒦y : Set (Set X) := (fun K : Set (X × Y) ↦ {x : X | (x, y) ∈ K}) '' 𝒦
      have hdiry : DirectedOn (· ⊇ ·) 𝒦y := by
        rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
        obtain ⟨K₃, hK₃, h1, h2⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
        exact ⟨{x : X | (x, y) ∈ K₃}, ⟨K₃, hK₃, rfl⟩, fun x hx ↦ h1 hx, fun x hx ↦ h2 hx⟩
      have hpropy : ∀ C ∈ 𝒦y, IsCompact C ∧ IsSaturated C := by
        rintro _ ⟨K, hK, rfl⟩
        exact isCompact_slice_of_isCompact_isSaturated (h𝒦 K hK).1 (h𝒦 K hK).2 y
      have hsuby : ⋂₀ 𝒦y ⊆ {x : X | (x, y) ∈ W} := fun x hx ↦
        hsub fun K hK ↦ hx {a : X | (a, y) ∈ K} ⟨K, hK, rfl⟩
      have hWyopen : IsOpen {x : X | (x, y) ∈ W} :=
        hW.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨_, ⟨K, hK, rfl⟩, hKW⟩ := WellFilteredSpace.exists_subset_of_sInter_subset
        𝒦y (h𝒦ne.image _) hdiry hpropy _ hWyopen hsuby
      exact ⟨K, hK, hKW⟩
    choose Ky hKy hKyW using hslice
    classical
    have hfin_bound : ∀ s : Finset Y, ∃ K ∈ 𝒦, ∀ y ∈ s, K ⊆ Ky y := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨K₀, hK₀⟩ := h𝒦ne
        exact ⟨K₀, hK₀, by simp⟩
      | @insert y s _ ih =>
        obtain ⟨K₁, hK₁, hK₁s⟩ := ih
        obtain ⟨K₂, hK₂, h21, h2y⟩ := h𝒦dir K₁ hK₁ (Ky y) (hKy y)
        refine ⟨K₂, hK₂, fun y' hy' ↦ ?_⟩
        rcases Finset.mem_insert.1 hy' with rfl | hys
        · exact h2y
        · exact h21.trans (hK₁s y' hys)
    let _ := Fintype.ofFinite Y
    obtain ⟨K, hK, hKall⟩ := hfin_bound Finset.univ
    exact ⟨K, hK, fun ⟨x, y⟩ hxy ↦ hKyW y (hKall y (Finset.mem_univ y) hxy)⟩

/-- The product of a finite space and a well-filtered space is well-filtered. -/
theorem wellFilteredSpace_prod_of_finite_left [Finite X] [WellFilteredSpace Y] :
    WellFilteredSpace (X × Y) :=
  (Homeomorph.wellFilteredSpace_iff (_root_.Homeomorph.prodComm X Y)).2
    wellFilteredSpace_prod_of_finite_right

/-- If `X × Y` is a Baire space and `Y` is nonempty, then `X` is a Baire space. -/
theorem baireSpace_of_prod_left [Nonempty Y] [BaireSpace (X × Y)] : BaireSpace X where
  baire_property f hopen hdense := by
    have hdense' : ∀ n, Dense (f n ×ˢ (univ : Set Y)) := fun n ↦ by
      rw [dense_iff_inter_open]
      intro W hW ⟨⟨a, b⟩, hab⟩
      obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := isOpen_prod_iff.1 hW a b hab
      obtain ⟨x, hxU, hxf⟩ := (dense_iff_inter_open.1 (hdense n)) U hU ⟨a, haU⟩
      exact ⟨(x, b), hUV ⟨hxU, hbV⟩, hxf, trivial⟩
    have hInter := dense_iInter_of_isOpen (fun n ↦ (hopen n).prod isOpen_univ) hdense'
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨⟨x, y⟩, ⟨hxU, _⟩, hI⟩ :=
      (dense_iff_inter_open.1 hInter) (U ×ˢ univ) (hU.prod isOpen_univ) (hUne.prod univ_nonempty)
    exact ⟨x, hxU, mem_iInter.2 fun n ↦ (mem_iInter.1 hI n).1⟩

/-- If `X × Y` is a Baire space and `X` is nonempty, then `Y` is a Baire space. -/
theorem baireSpace_of_prod_right [Nonempty X] [BaireSpace (X × Y)] : BaireSpace Y := by
  have : BaireSpace (Y × X) :=
    (Homeomorph.baireSpace_iff (_root_.Homeomorph.prodComm X Y)).1 inferInstance
  exact baireSpace_of_prod_left (Y := X)

/-- The product of a Baire space and a finite space is a Baire space. -/
theorem baireSpace_prod_of_finite_right [BaireSpace X] [Finite Y] : BaireSpace (X × Y) where
  baire_property f hopen hdense := by
    classical
    rw [dense_iff_inter_open]
    intro W hW ⟨⟨x₀, y₀⟩, hx₀y₀⟩
    obtain ⟨U₀, V₀, hU₀, hV₀, hx₀U₀, hy₀V₀, hUV⟩ := isOpen_prod_iff.1 hW x₀ y₀ hx₀y₀
    let _ := Fintype.ofFinite Y
    let 𝒪 : Set (Set Y) := {O : Set Y | IsOpen O ∧ O.Nonempty ∧ O ⊆ V₀}
    have h𝒪fin : 𝒪.Finite := Set.toFinite 𝒪
    have h𝒪ne : 𝒪.Nonempty := ⟨V₀, hV₀, ⟨y₀, hy₀V₀⟩, subset_rfl⟩
    obtain ⟨V, hV𝒪, hVmin⟩ := h𝒪fin.exists_minimalFor id 𝒪 h𝒪ne
    obtain ⟨y, hyV⟩ := hV𝒪.2.1
    have hslice_open : ∀ n, IsOpen {x : X | (x, y) ∈ f n} := fun n ↦
      (hopen n).preimage (continuous_id.prodMk continuous_const)
    have hslice_dense : ∀ n, Dense {x : X | (x, y) ∈ f n} := fun n ↦ by
      rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨⟨a, b⟩, ⟨haU, hbV⟩, habf⟩ :=
        (dense_iff_inter_open.1 (hdense n)) (U ×ˢ V) (hU.prod hV𝒪.1) (hUne.prod ⟨y, hyV⟩)
      obtain ⟨A, B, hA, hB, haA, hbB, hABf⟩ := isOpen_prod_iff.1 (hopen n) a b habf
      have hBV : B ∩ V ∈ 𝒪 :=
        ⟨hB.inter hV𝒪.1, ⟨b, hbB, hbV⟩, inter_subset_right.trans hV𝒪.2.2⟩
      have hVsub : V ⊆ B ∩ V := hVmin hBV inter_subset_right
      exact ⟨a, haU, hABf ⟨haA, (hVsub hyV).1⟩⟩
    obtain ⟨x, hxU₀, hxI⟩ :=
      (dense_iff_inter_open.1 (dense_iInter_of_isOpen hslice_open hslice_dense)) U₀ hU₀ ⟨x₀, hx₀U₀⟩
    exact ⟨(x, y), hUV ⟨hxU₀, hV𝒪.2.2 hyV⟩, mem_iInter.2 fun n ↦ mem_iInter.1 hxI n⟩

/-- The product of a finite space and a Baire space is a Baire space. -/
theorem baireSpace_prod_of_finite_left [Finite X] [BaireSpace Y] : BaireSpace (X × Y) :=
  (Homeomorph.baireSpace_iff (_root_.Homeomorph.prodComm X Y)).2 baireSpace_prod_of_finite_right

/-- One Zorn refinement step for the Baire category theorem on `X × Y` with `Y` locally compact
and well-filtered. -/
private theorem baire_prod_refine_step [LocallyCompactSpace Y]
    (U : Set X) (V : Set Y) (G : Set (X × Y))
    (hU : IsOpen U) (hV : IsOpen V) (hVne : V.Nonempty) (hG : IsOpen G) (hGdense : Dense G) :
    ∃ P : Set (Set X),
      (∀ U' ∈ P, IsOpen U' ∧ U'.Nonempty ∧ U' ⊆ U ∧
        ∃ (V' K' : Set Y), IsOpen V' ∧ V'.Nonempty ∧ IsCompact K' ∧ IsSaturated K' ∧
          V' ⊆ K' ∧ K' ⊆ V ∧ U' ×ˢ K' ⊆ G) ∧
      P.PairwiseDisjoint id ∧
      U ⊆ closure (⋃₀ P) := by
  let Good : Set (Set X) :=
    {U' : Set X | IsOpen U' ∧ U'.Nonempty ∧ U' ⊆ U ∧
      ∃ (V' K' : Set Y), IsOpen V' ∧ V'.Nonempty ∧ IsCompact K' ∧ IsSaturated K' ∧
        V' ⊆ K' ∧ K' ⊆ V ∧ U' ×ˢ K' ⊆ G}
  let Fam : Set (Set (Set X)) := {P : Set (Set X) | P ⊆ Good ∧ P.PairwiseDisjoint id}
  have hchain : ∀ c ⊆ Fam, IsChain (· ⊆ ·) c → ∃ ub ∈ Fam, ∀ P ∈ c, P ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨fun U' hU' ↦ ?_, fun U₁ hU₁ U₂ hU₂ hne ↦ ?_⟩,
      fun P hP ↦ subset_sUnion_of_mem hP⟩
    · obtain ⟨P, hPc, hU'P⟩ := mem_sUnion.1 hU'
      exact (hc hPc).1 hU'P
    · obtain ⟨P₁, hP₁c, hU₁P₁⟩ := mem_sUnion.1 hU₁
      obtain ⟨P₂, hP₂c, hU₂P₂⟩ := mem_sUnion.1 hU₂
      rcases hch.total hP₁c hP₂c with h12 | h21
      · exact (hc hP₂c).2 (h12 hU₁P₁) hU₂P₂ hne
      · exact (hc hP₁c).2 hU₁P₁ (h21 hU₂P₂) hne
  obtain ⟨P, hPmax⟩ := zorn_subset Fam hchain
  refine ⟨P, fun U' hU' ↦ hPmax.prop.1 hU', hPmax.prop.2, fun a haU ↦ ?_⟩
  rw [mem_closure_iff]
  intro O hO haO
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  let U₁ : Set X := O ∩ U
  have hU₁open : IsOpen U₁ := hO.inter hU
  have hU₁ne : U₁.Nonempty := ⟨a, haO, haU⟩
  obtain ⟨⟨x, y⟩, ⟨hxU₁, hyV⟩, hxyG⟩ :=
    (dense_iff_inter_open.1 hGdense) (U₁ ×ˢ V) (hU₁open.prod hV) (hU₁ne.prod hVne)
  obtain ⟨A, B, hA, hB, hxA, hyB, hABG⟩ := isOpen_prod_iff.1 hG x y hxyG
  let U' : Set X := A ∩ U₁
  have hU'open : IsOpen U' := hA.inter hU₁open
  have hU'ne : U'.Nonempty := ⟨x, hxA, hxU₁⟩
  have hBVopen : IsOpen (B ∩ V) := hB.inter hV
  obtain ⟨C, hCnhds, hCBV, hCcomp⟩ :=
    LocallyCompactSpace.local_compact_nhds y (B ∩ V) (hBVopen.mem_nhds ⟨hyB, hyV⟩)
  obtain ⟨V', hV'C, hV'open, hyV'⟩ := mem_nhds_iff.1 hCnhds
  have hsat_sub : saturation C ⊆ B ∩ V := by
    rw [← IsOpen.isSaturated hBVopen]
    exact fun z hz O' ⟨hO', hsub⟩ ↦ hz O' ⟨hO', hCBV.trans hsub⟩
  have hU'good : U' ∈ Good :=
    ⟨hU'open, hU'ne, inter_subset_right.trans inter_subset_right,
      V', saturation C, hV'open, ⟨y, hyV'⟩, IsCompact.saturation hCcomp,
      isSaturated_saturation C,
      hV'C.trans (subset_saturation C), hsat_sub.trans inter_subset_right,
      (prod_mono inter_subset_left (hsat_sub.trans inter_subset_left)).trans hABG⟩
  have hU'disj : ∀ Q ∈ P, Disjoint U' Q := fun Q hQ ↦
    Set.disjoint_left.2 fun z hzU' hzQ ↦
      (eq_empty_iff_forall_notMem.1 hdisj z) ⟨hzU'.2.1, mem_sUnion.2 ⟨Q, hQ, hzQ⟩⟩
  have hU'notP : U' ∉ P := fun hmem ↦ by
    obtain ⟨z, hz⟩ := hU'ne
    exact Set.disjoint_left.1 (hU'disj U' hmem) hz hz
  have hP'fam : insert U' P ∈ Fam := by
    refine ⟨insert_subset hU'good hPmax.prop.1, ?_⟩
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases mem_insert_iff.1 hQ₁ with rfl | h1P
    · rcases mem_insert_iff.1 hQ₂ with rfl | h2P
      · exact (hne rfl).elim
      · exact hU'disj Q₂ h2P
    · rcases mem_insert_iff.1 hQ₂ with rfl | h2P
      · exact (hU'disj Q₁ h1P).symm
      · exact hPmax.prop.2 h1P h2P hne
  have hEq := hPmax.eq_of_subset hP'fam (subset_insert U' P)
  exact hU'notP (hEq ▸ mem_insert U' P)

/-- The product of a Baire space and a locally compact well-filtered space is a Baire space. -/
theorem baireSpace_prod_of_locallyCompact_wellFiltered
    [BaireSpace X] [LocallyCompactSpace Y] [WellFilteredSpace Y] : BaireSpace (X × Y) where
  baire_property f hopen hdense := by
    rw [dense_iff_inter_open]
    intro W hW ⟨⟨x₀, y₀⟩, hx₀y₀⟩
    obtain ⟨U₀, V₀, hU₀, hV₀, hx₀U₀, hy₀V₀, hUV⟩ := isOpen_prod_iff.1 hW x₀ y₀ hx₀y₀
    -- Package a level as a pairwise disjoint family of cells `(U, V, K)` with `⋃ U` dense in `U₀`.
    let Cell := {t : Set X × Set Y × Set Y //
      IsOpen t.1 ∧ t.1.Nonempty ∧ IsOpen t.2.1 ∧ t.2.1.Nonempty ∧
        IsCompact t.2.2 ∧ IsSaturated t.2.2 ∧ t.2.1 ⊆ t.2.2}
    let Level := {L : Set Cell //
      (∀ c₁ ∈ L, ∀ c₂ ∈ L, c₁ ≠ c₂ → Disjoint c₁.val.1 c₂.val.1) ∧
      U₀ ⊆ closure (⋃ c ∈ L, c.val.1)}
    have hstep0 : ∃ L : Level, ∀ c ∈ L.val, c.val.1 ⊆ U₀ ∧ c.val.2.2 ⊆ V₀ ∧
        c.val.1 ×ˢ c.val.2.2 ⊆ f 0 := by
      obtain ⟨P, hPgood, hPdisj, hPdense⟩ :=
        baire_prod_refine_step U₀ V₀ (f 0) hU₀ hV₀ ⟨y₀, hy₀V₀⟩ (hopen 0) (hdense 0)
      have hch : ∀ U' : P, ∃ (V' K' : Set Y), IsOpen V' ∧ V'.Nonempty ∧ IsCompact K' ∧
          IsSaturated K' ∧ V' ⊆ K' ∧ K' ⊆ V₀ ∧ U'.val ×ˢ K' ⊆ f 0 :=
        fun U' ↦ (hPgood U'.val U'.property).2.2.2
      choose V' K' hV'o hV'ne hK'c hK's hV'K' hK'V₀ hU'K'f using hch
      let mkCell : P → Cell := fun U' ↦
        ⟨(U'.val, V' U', K' U'), (hPgood U'.val U'.property).1, (hPgood U'.val U'.property).2.1,
          hV'o U', hV'ne U', hK'c U', hK's U', hV'K' U'⟩
      refine ⟨⟨range mkCell, ?_, ?_⟩, ?_⟩
      · rintro _ ⟨U₁, rfl⟩ _ ⟨U₂, rfl⟩ hne
        have hne' : U₁.val ≠ U₂.val := fun hEq ↦ hne (congrArg mkCell (Subtype.ext hEq))
        exact hPdisj U₁.property U₂.property hne'
      · refine hPdense.trans (closure_mono fun x hx ↦ ?_)
        obtain ⟨U', hU'P, hxU'⟩ := mem_sUnion.1 hx
        exact mem_iUnion₂.2 ⟨mkCell ⟨U', hU'P⟩, mem_range_self _, hxU'⟩
      · rintro _ ⟨U', rfl⟩
        exact ⟨(hPgood U'.val U'.property).2.2.1, hK'V₀ U', hU'K'f U'⟩
    have hstepNext : ∀ (n : ℕ) (L : Level), ∃ L' : Level,
        ∀ c' ∈ L'.val, ∃ c ∈ L.val, c'.val.1 ⊆ c.val.1 ∧ c'.val.2.2 ⊆ c.val.2.1 ∧
          c'.val.1 ×ˢ c'.val.2.2 ⊆ f (n + 1) := by
      intro n L
      have hfor : ∀ c : L.val, ∃ P : Set (Set X),
          (∀ U' ∈ P, IsOpen U' ∧ U'.Nonempty ∧ U' ⊆ c.val.val.1 ∧
            ∃ (V' K' : Set Y), IsOpen V' ∧ V'.Nonempty ∧ IsCompact K' ∧ IsSaturated K' ∧
              V' ⊆ K' ∧ K' ⊆ c.val.val.2.1 ∧ U' ×ˢ K' ⊆ f (n + 1)) ∧
          P.PairwiseDisjoint id ∧
          c.val.val.1 ⊆ closure (⋃₀ P) := fun c ↦
        baire_prod_refine_step c.val.val.1 c.val.val.2.1 (f (n + 1))
          c.val.property.1 c.val.property.2.2.1 c.val.property.2.2.2.1
          (hopen (n + 1)) (hdense (n + 1))
      choose P hPgood hPdisj hPdense using hfor
      have hch : ∀ (c : L.val) (U' : P c), ∃ (V' K' : Set Y), IsOpen V' ∧ V'.Nonempty ∧
          IsCompact K' ∧ IsSaturated K' ∧ V' ⊆ K' ∧ K' ⊆ c.val.val.2.1 ∧
          U'.val ×ˢ K' ⊆ f (n + 1) := fun c U' ↦ (hPgood c U'.val U'.property).2.2.2
      choose V' K' hV'o hV'ne hK'c hK's hV'K' hK'V hU'K'f using hch
      let mkCell : (c : L.val) → P c → Cell := fun c U' ↦
        ⟨(U'.val, V' c U', K' c U'), (hPgood c U'.val U'.property).1,
          (hPgood c U'.val U'.property).2.1,
          hV'o c U', hV'ne c U', hK'c c U', hK's c U', hV'K' c U'⟩
      let L'set : Set Cell := {d : Cell | ∃ (c : L.val) (U' : P c), d = mkCell c U'}
      refine ⟨⟨L'set, ?_, ?_⟩, ?_⟩
      · rintro _ ⟨c₁, U₁, rfl⟩ _ ⟨c₂, U₂, rfl⟩ hne
        by_cases hc : c₁ = c₂
        · subst hc
          have hne' : U₁.val ≠ U₂.val := fun hEq ↦ hne (congrArg (mkCell c₁) (Subtype.ext hEq))
          exact hPdisj c₁ U₁.property U₂.property hne'
        · have hdisj_c : Disjoint c₁.val.val.1 c₂.val.val.1 :=
            L.property.1 c₁.val c₁.property c₂.val c₂.property (fun hEq ↦ hc (Subtype.ext hEq))
          exact hdisj_c.mono (hPgood c₁ U₁.val U₁.property).2.2.1
            (hPgood c₂ U₂.val U₂.property).2.2.1
      · refine L.property.2.trans (closure_minimal ?_ isClosed_closure)
        intro x hx
        obtain ⟨c, hcL, hxc⟩ := mem_iUnion₂.1 hx
        have h1 : x ∈ closure (⋃₀ P ⟨c, hcL⟩) := hPdense ⟨c, hcL⟩ hxc
        refine closure_mono (fun z hz ↦ ?_) h1
        obtain ⟨U', hU'P, hzU'⟩ := mem_sUnion.1 hz
        exact mem_iUnion₂.2 ⟨mkCell ⟨c, hcL⟩ ⟨U', hU'P⟩, ⟨⟨c, hcL⟩, ⟨U', hU'P⟩, rfl⟩, hzU'⟩
      · rintro _ ⟨c, U', rfl⟩
        exact ⟨c.val, c.property, (hPgood c U'.val U'.property).2.2.1, hK'V c U', hU'K'f c U'⟩
    let seq : ℕ → Level := Nat.rec hstep0.choose fun n prev ↦ (hstepNext n prev).choose
    have hseq0 : ∀ c ∈ (seq 0).val, c.val.1 ⊆ U₀ ∧ c.val.2.2 ⊆ V₀ ∧
        c.val.1 ×ˢ c.val.2.2 ⊆ f 0 := hstep0.choose_spec
    have hseqNext : ∀ n, ∀ c' ∈ (seq (n + 1)).val, ∃ c ∈ (seq n).val,
        c'.val.1 ⊆ c.val.1 ∧ c'.val.2.2 ⊆ c.val.2.1 ∧ c'.val.1 ×ˢ c'.val.2.2 ⊆ f (n + 1) :=
      fun n ↦ (hstepNext n (seq n)).choose_spec
    let D : ℕ → Set X := fun n ↦ (⋃ c ∈ (seq n).val, c.val.1) ∪ (closure U₀)ᶜ
    have hDopen : ∀ n, IsOpen (D n) := fun n ↦
      (isOpen_biUnion fun c _ ↦ c.property.1).union isClosed_closure.isOpen_compl
    have hDdense : ∀ n, Dense (D n) := fun n ↦ by
      rw [dense_iff_inter_open]
      intro O hO ⟨a, haO⟩
      by_cases ha : a ∈ closure U₀
      · obtain ⟨b, hbO, hbU₀⟩ := mem_closure_iff.1 ha O hO haO
        obtain ⟨z, hzO, hzU⟩ := mem_closure_iff.1 ((seq n).property.2 hbU₀) O hO hbO
        exact ⟨z, hzO, Or.inl hzU⟩
      · exact ⟨a, haO, Or.inr ha⟩
    obtain ⟨x, hxU₀, hxI⟩ :=
      (dense_iff_inter_open.1 (dense_iInter_of_isOpen hDopen hDdense)) U₀ hU₀ ⟨x₀, hx₀U₀⟩
    have hxcell : ∀ n, ∃ c ∈ (seq n).val, x ∈ c.val.1 := fun n ↦ by
      rcases mem_iInter.1 hxI n with hmem | hcompl
      · obtain ⟨c, hcL, hxc⟩ := mem_iUnion₂.1 hmem
        exact ⟨c, hcL, hxc⟩
      · exact (hcompl (subset_closure hxU₀)).elim
    choose c hcL hxc using hxcell
    have hstep_sub : ∀ n, c (n + 1) |>.val.2.2 ⊆ (c n).val.2.2 := fun n ↦ by
      obtain ⟨cprev, hcprevL, hsubU, hsubK, _⟩ := hseqNext n (c (n + 1)) (hcL (n + 1))
      have hEq : cprev = c n := by
        by_contra hne
        exact Set.disjoint_left.1 ((seq n).property.1 cprev hcprevL (c n) (hcL n) hne)
          (hsubU (hxc (n + 1))) (hxc n)
      rw [hEq] at hsubK
      exact hsubK.trans (c n).property.2.2.2.2.2.2
    have hanti : Antitone (fun n ↦ (c n).val.2.2) := antitone_nat_of_succ_le hstep_sub
    let 𝒦 : Set (Set Y) := range fun n ↦ (c n).val.2.2
    have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨(c (max m n)).val.2.2, ⟨max m n, rfl⟩, hanti (le_max_left m n),
        hanti (le_max_right m n)⟩
    have h𝒦prop : ∀ K ∈ 𝒦, IsCompact K ∧ IsSaturated K := by
      rintro _ ⟨n, rfl⟩
      exact ⟨(c n).property.2.2.2.2.1, (c n).property.2.2.2.2.2.1⟩
    have hne : (⋂₀ 𝒦).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨_, ⟨n, rfl⟩, hsub⟩ :=
        WellFilteredSpace.exists_subset_of_sInter_subset 𝒦 ⟨(c 0).val.2.2, 0, rfl⟩ h𝒦dir h𝒦prop
          ∅ isOpen_empty (hempty ▸ subset_rfl)
      obtain ⟨y, hyV⟩ := (c n).property.2.2.2.1
      exact hsub ((c n).property.2.2.2.2.2.2 hyV)
    obtain ⟨y, hy⟩ := hne
    have hyK : ∀ n, y ∈ (c n).val.2.2 := fun n ↦ hy _ ⟨n, rfl⟩
    refine ⟨(x, y), hUV ⟨(hseq0 (c 0) (hcL 0)).1 (hxc 0), (hseq0 (c 0) (hcL 0)).2.1 (hyK 0)⟩,
      mem_iInter.2 fun n ↦ ?_⟩
    cases n with
    | zero => exact (hseq0 (c 0) (hcL 0)).2.2 ⟨hxc 0, hyK 0⟩
    | succ k =>
      obtain ⟨_, _, _, _, hsubf⟩ := hseqNext k (c (k + 1)) (hcL (k + 1))
      exact hsubf ⟨hxc (k + 1), hyK (k + 1)⟩

/-- The product of a Baire space and a locally compact sober space is a Baire space. -/
theorem baireSpace_prod_of_locallyCompact_sober
    [BaireSpace X] [LocallyCompactSpace Y] [SoberSpace Y] : BaireSpace (X × Y) :=
  haveI : WellFilteredSpace Y := wellFilteredSpace_of_soberSpace
  baireSpace_prod_of_locallyCompact_wellFiltered

/-- If `X × Y` has the Scott topology and `Y` is nonempty, then `X` has the Scott topology. -/
theorem scottTopologySpace_of_prod_left [Nonempty Y] [ScottTopologySpace (X × Y)] :
    ScottTopologySpace X where
  isOpen_iff_isScottOpenSpec U := by
    let y₀ : Y := Classical.arbitrary Y
    have hopen : IsOpen U ↔ IsOpen (U ×ˢ (univ : Set Y)) :=
      ⟨fun hU ↦ hU.prod isOpen_univ, fun hU ↦ by
        simpa using hU.preimage (continuous_id.prodMk (continuous_const (y := y₀)))⟩
    rw [hopen, ScottTopologySpace.isOpen_iff_isScottOpenSpec]
    constructor
    · rintro ⟨hsat, hdir⟩
      refine ⟨isSaturated_iff_forall_specLE.2 fun a ha b hab ↦
          (isSaturated_iff_forall_specLE.1 hsat (a, y₀) ⟨ha, trivial⟩ (b, y₀)
            (specLE_prod_iff.2 ⟨hab, specLE_refl y₀⟩)).1,
        fun D hDne hDdir s hs hsU ↦ ?_⟩
      have hD'dir : DirectedOn SpecLE (D ×ˢ ({y₀} : Set Y)) := by
        rintro ⟨a, _⟩ ⟨ha, rfl⟩ ⟨b, _⟩ ⟨hb, rfl⟩
        obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
        exact ⟨(c, y₀), ⟨hc, rfl⟩, specLE_prod_iff.2 ⟨hac, specLE_refl y₀⟩,
          specLE_prod_iff.2 ⟨hbc, specLE_refl y₀⟩⟩
      have hlub : IsSpecLUB (D ×ˢ ({y₀} : Set Y)) (s, y₀) :=
        ⟨fun ⟨d, _⟩ ⟨hd, hEq⟩ ↦ specLE_prod_iff.2 ⟨hs.1 d hd, hEq ▸ specLE_refl y₀⟩,
          fun ⟨u, v⟩ hu ↦ by
            obtain ⟨d₀, hd₀⟩ := hDne
            exact specLE_prod_iff.2 ⟨hs.2 u fun d hd ↦ (specLE_prod_iff.1 (hu (d, y₀) ⟨hd, rfl⟩)).1,
              (specLE_prod_iff.1 (hu (d₀, y₀) ⟨hd₀, rfl⟩)).2⟩⟩
      obtain ⟨⟨d, _⟩, ⟨hd, _⟩, ⟨hdU, _⟩⟩ :=
        hdir (D ×ˢ {y₀}) (hDne.prod (singleton_nonempty y₀)) hD'dir (s, y₀) hlub ⟨hsU, trivial⟩
      exact ⟨d, hd, hdU⟩
    · rintro ⟨hsat, hdir⟩
      refine ⟨isSaturated_prod hsat (IsOpen.isSaturated isOpen_univ),
        fun D hDne hDdir ⟨s₁, s₂⟩ hs ⟨hs₁U, _⟩ ↦ ?_⟩
      have hD₁dir : DirectedOn SpecLE (Prod.fst '' D) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
        exact ⟨c.1, ⟨c, hc, rfl⟩, (specLE_prod_iff.1 hac).1, (specLE_prod_iff.1 hbc).1⟩
      have hlub : IsSpecLUB (Prod.fst '' D) s₁ :=
        ⟨by rintro _ ⟨d, hd, rfl⟩; exact (specLE_prod_iff.1 (hs.1 d hd)).1,
          fun u hu ↦ (specLE_prod_iff.1 (hs.2 (u, s₂) fun d hd ↦
            specLE_prod_iff.2 ⟨hu d.1 ⟨d, hd, rfl⟩, (specLE_prod_iff.1 (hs.1 d hd)).2⟩)).1⟩
      obtain ⟨_, ⟨d, hd, rfl⟩, hdU⟩ := hdir (Prod.fst '' D) (hDne.image _) hD₁dir s₁ hlub hs₁U
      exact ⟨d, hd, hdU, trivial⟩

/-- If `X × Y` has the Scott topology and `X` is nonempty, then `Y` has the Scott topology. -/
theorem scottTopologySpace_of_prod_right [Nonempty X] [ScottTopologySpace (X × Y)] :
    ScottTopologySpace Y := by
  have : ScottTopologySpace (Y × X) :=
    (Homeomorph.scottTopologySpace_iff (_root_.Homeomorph.prodComm X Y)).1 inferInstance
  exact scottTopologySpace_of_prod_left (Y := X)

/-- The product of a space with the Scott topology and a finite space has the Scott topology. -/
theorem scottTopologySpace_prod_of_finite_right [ScottTopologySpace X] [Finite Y] :
    ScottTopologySpace (X × Y) where
  isOpen_iff_isScottOpenSpec W := by
    classical
    constructor
    · intro hW
      refine ⟨IsOpen.isSaturated hW, fun D hDne hDdir ⟨s₁, s₂⟩ hs hsW ↦ ?_⟩
      obtain ⟨U, V, hU, hV, hs₁U, hs₂V, hUV⟩ := isOpen_prod_iff.1 hW s₁ s₂ hsW
      have hD₁dir : DirectedOn SpecLE (Prod.fst '' D) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
        exact ⟨c.1, ⟨c, hc, rfl⟩, (specLE_prod_iff.1 hac).1, (specLE_prod_iff.1 hbc).1⟩
      have hlub₁ : IsSpecLUB (Prod.fst '' D) s₁ :=
        ⟨by rintro _ ⟨d, hd, rfl⟩; exact (specLE_prod_iff.1 (hs.1 d hd)).1,
          fun u hu ↦ (specLE_prod_iff.1 (hs.2 (u, s₂) fun d hd ↦
            specLE_prod_iff.2 ⟨hu d.1 ⟨d, hd, rfl⟩, (specLE_prod_iff.1 (hs.1 d hd)).2⟩)).1⟩
      have hUscott := (ScottTopologySpace.isOpen_iff_isScottOpenSpec U).1 hU
      obtain ⟨_, ⟨d₁, hd₁, rfl⟩, hd₁U⟩ :=
        hUscott.2 (Prod.fst '' D) (hDne.image _) hD₁dir s₁ hlub₁ hs₁U
      -- Since `Y` is finite, the directed set `Prod.snd '' D` has a maximum element `m`.
      have hD₂dir : DirectedOn SpecLE (Prod.snd '' D) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
        exact ⟨c.2, ⟨c, hc, rfl⟩, (specLE_prod_iff.1 hac).2, (specLE_prod_iff.1 hbc).2⟩
      have hD₂fin : (Prod.snd '' D).Finite := Set.toFinite _
      have hmax : ∀ s : Finset Y, s.Nonempty → (s : Set Y) ⊆ Prod.snd '' D →
          ∃ m ∈ Prod.snd '' D, ∀ y ∈ s, SpecLE y m := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
        | @insert a s _ ih =>
          intro _ hsub
          by_cases hsne : s.Nonempty
          · obtain ⟨m, hmD, hms⟩ :=
              ih hsne ((Finset.coe_subset.2 (Finset.subset_insert a s)).trans hsub)
            obtain ⟨m', hm'D, ham', hmm'⟩ := hD₂dir a (hsub (Finset.mem_insert_self a s)) m hmD
            refine ⟨m', hm'D, fun y hy ↦ ?_⟩
            rcases Finset.mem_insert.1 hy with rfl | hys
            · exact ham'
            · exact (hms y hys).trans hmm'
          · rw [Finset.not_nonempty_iff_eq_empty] at hsne
            subst hsne
            exact ⟨a, hsub (Finset.mem_singleton_self a), fun y hy ↦
              (Finset.mem_singleton.1 hy) ▸ specLE_refl a⟩
      obtain ⟨m, ⟨d₂, hd₂, rfl⟩, hmub⟩ :=
        hmax hD₂fin.toFinset (hD₂fin.toFinset_nonempty.2 (hDne.image _))
          (fun y hy ↦ hD₂fin.mem_toFinset.1 hy)
      have hs₂m : SpecLE s₂ d₂.2 := (specLE_prod_iff.1 (hs.2 (s₁, d₂.2) fun d hd ↦
        specLE_prod_iff.2 ⟨(specLE_prod_iff.1 (hs.1 d hd)).1,
          hmub d.2 (hD₂fin.mem_toFinset.2 ⟨d, hd, rfl⟩)⟩)).2
      have hd₂V : d₂.2 ∈ V := specLE_iff_forall_isOpen.1 hs₂m V hV hs₂V
      obtain ⟨d, hd, h1d, h2d⟩ := hDdir d₁ hd₁ d₂ hd₂
      exact ⟨d, hd, hUV ⟨specLE_iff_forall_isOpen.1 (specLE_prod_iff.1 h1d).1 U hU hd₁U,
        specLE_iff_forall_isOpen.1 (specLE_prod_iff.1 h2d).2 V hV hd₂V⟩⟩
    · rintro ⟨hsat, hdir⟩
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨x, y⟩ hxyW
      let Wy : Set X := {a : X | (a, y) ∈ W}
      have hWyopen : IsOpen Wy := by
        rw [ScottTopologySpace.isOpen_iff_isScottOpenSpec]
        refine ⟨isSaturated_iff_forall_specLE.2 fun a ha b hab ↦
            isSaturated_iff_forall_specLE.1 hsat (a, y) ha (b, y)
              (specLE_prod_iff.2 ⟨hab, specLE_refl y⟩),
          fun D₀ hD₀ne hD₀dir s hs hsWy ↦ ?_⟩
        have hD'dir : DirectedOn SpecLE (D₀ ×ˢ ({y} : Set Y)) := by
          rintro ⟨a, y₁⟩ ⟨ha, hy₁⟩ ⟨b, y₂⟩ ⟨hb, hy₂⟩
          have hy₁' : y₁ = y := mem_singleton_iff.1 hy₁
          have hy₂' : y₂ = y := mem_singleton_iff.1 hy₂
          obtain ⟨c, hc, hac, hbc⟩ := hD₀dir a ha b hb
          exact ⟨(c, y), ⟨hc, rfl⟩, specLE_prod_iff.2 ⟨hac, hy₁' ▸ specLE_refl y⟩,
            specLE_prod_iff.2 ⟨hbc, hy₂' ▸ specLE_refl y⟩⟩
        have hlub : IsSpecLUB (D₀ ×ˢ ({y} : Set Y)) (s, y) :=
          ⟨fun ⟨d, y'⟩ ⟨hd, hEq⟩ ↦
            specLE_prod_iff.2 ⟨hs.1 d hd, (mem_singleton_iff.1 hEq) ▸ specLE_refl y⟩,
            fun ⟨u, v⟩ hu ↦ by
              obtain ⟨d₀, hd₀⟩ := hD₀ne
              exact specLE_prod_iff.2
                ⟨hs.2 u fun d hd ↦ (specLE_prod_iff.1 (hu (d, y) ⟨hd, rfl⟩)).1,
                 (specLE_prod_iff.1 (hu (d₀, y) ⟨hd₀, rfl⟩)).2⟩⟩
        obtain ⟨⟨d, y'⟩, ⟨hd, hEq⟩, hdW⟩ :=
          hdir (D₀ ×ˢ {y}) (hD₀ne.prod (singleton_nonempty y)) hD'dir (s, y) hlub hsWy
        have hy' : y' = y := mem_singleton_iff.1 hEq
        exact ⟨d, hd, show (d, y) ∈ W from hy' ▸ hdW⟩
      have hsaty_open : IsOpen (saturation ({y} : Set Y)) := isOpen_sInter fun _ h ↦ h.1
      refine ⟨Wy ×ˢ saturation ({y} : Set Y), fun ⟨a, b⟩ ⟨haWy, hb⟩ ↦ ?_,
        hWyopen.prod hsaty_open, hxyW, mem_saturation_singleton y⟩
      have hyb : SpecLE y b := by simpa [saturation_singleton_eq] using hb
      exact isSaturated_iff_forall_specLE.1 hsat (a, y) haWy (a, b)
        (specLE_prod_iff.2 ⟨specLE_refl a, hyb⟩)

/-- The product of a finite space and a space with the Scott topology has the Scott topology. -/
theorem scottTopologySpace_prod_of_finite_left [Finite X] [ScottTopologySpace Y] :
    ScottTopologySpace (X × Y) :=
  (Homeomorph.scottTopologySpace_iff (_root_.Homeomorph.prodComm X Y)).2
    scottTopologySpace_prod_of_finite_right

/-- If `X × Y` is KC and `Y` is nonempty, then `X` is KC. -/
theorem kcSpace_of_prod_left [Nonempty Y] [KCSpace (X × Y)] : KCSpace X where
  isClosed_of_isCompact K hK := by
    let y₀ : Y := Classical.arbitrary Y
    have hcl := KCSpace.isClosed_of_isCompact (K ×ˢ ({y₀} : Set Y)) (hK.prod isCompact_singleton)
    have hpre := hcl.preimage (continuous_id.prodMk (continuous_const (y := y₀)))
    convert hpre using 1
    ext x; simp

/-- If `X × Y` is KC and `X` is nonempty, then `Y` is KC. -/
theorem kcSpace_of_prod_right [Nonempty X] [KCSpace (X × Y)] : KCSpace Y := by
  have : KCSpace (Y × X) :=
    (Homeomorph.kcSpace_iff (_root_.Homeomorph.prodComm X Y)).1 inferInstance
  exact kcSpace_of_prod_left (Y := X)

end Prod

/-! ### One-point compactifications (`OnePoint X`) -/

namespace OnePoint

section Counting

variable {X : Type u}

/-- The one-point compactification of `X` is finite if and only if `X` is finite. -/
theorem finite_iff : Finite (OnePoint X) ↔ Finite X :=
  ⟨fun _ ↦ Finite.of_injective _ _root_.OnePoint.coe_injective,
    fun _ ↦ inferInstanceAs (Finite (Option X))⟩

end Counting

section Transfers

variable {X : Type u} [TopologicalSpace X]

/-- The one-point compactification of any Hausdorff space is sober. -/
theorem soberSpace_of_t2 [T2Space X] : SoberSpace (OnePoint X) where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    by_cases hX : (((↑) : X → OnePoint X) ⁻¹' F).Nonempty
    · obtain ⟨x, hxF⟩ := hX
      have hFsub : F ⊆ {(x : OnePoint X)} ∪ {_root_.OnePoint.infty} := by
        intro z hz
        induction z using _root_.OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe y =>
          refine Or.inl ?_
          by_contra hyx
          have hne : y ≠ x := fun h ↦ hyx (congrArg _ h)
          obtain ⟨U, V, hU, hV, hyU, hxV, hUV⟩ := t2_separation hne
          have hU' : IsOpen (((↑) : X → OnePoint X) '' U) :=
            _root_.OnePoint.isOpenEmbedding_coe.isOpenMap U hU
          have hV' : IsOpen (((↑) : X → OnePoint X) '' V) :=
            _root_.OnePoint.isOpenEmbedding_coe.isOpenMap V hV
          obtain ⟨w, _, ⟨a, haU, rfl⟩, ⟨b, hbV, hab⟩⟩ := hFirr.isPreirreducible _ _ hU' hV'
            ⟨(y : OnePoint X), hz, y, hyU, rfl⟩ ⟨(x : OnePoint X), hxF, x, hxV, rfl⟩
          exact Set.disjoint_left.1 hUV haU (_root_.OnePoint.coe_injective hab ▸ hbV)
      rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible)
          {(x : OnePoint X)} {_root_.OnePoint.infty} isClosed_singleton isClosed_singleton
          hFsub with h1 | h2
      · refine ⟨(x : OnePoint X), ?_⟩
        rw [IsGenericPoint, isClosed_singleton.closure_eq]
        exact subset_antisymm (singleton_subset_iff.2 hxF) h1
      · exact (_root_.OnePoint.coe_ne_infty x (mem_singleton_iff.1 (h2 hxF))).elim
    · rw [Set.not_nonempty_iff_eq_empty] at hX
      have hFinf : F = {_root_.OnePoint.infty} := by
        ext z
        induction z using _root_.OnePoint.rec with
        | infty =>
          simp only [mem_singleton_iff, iff_true]
          obtain ⟨w, hw⟩ := hFirr.nonempty
          induction w using _root_.OnePoint.rec with
          | infty => exact hw
          | coe x => exact ((eq_empty_iff_forall_notMem.1 hX x) hw).elim
        | coe x =>
          simp only [mem_singleton_iff, _root_.OnePoint.coe_ne_infty, iff_false]
          exact eq_empty_iff_forall_notMem.1 hX x
      exact ⟨_root_.OnePoint.infty, by
        rw [IsGenericPoint, hFinf, isClosed_singleton.closure_eq]⟩

/-- The one-point compactification of any Hausdorff space is well-filtered. -/
theorem wellFilteredSpace_of_t2 [T2Space X] : WellFilteredSpace (OnePoint X) :=
  have : SoberSpace (OnePoint X) := soberSpace_of_t2
  wellFilteredSpace_of_soberSpace

/-- A compact subset of `OnePoint X` (for Hausdorff `X`) that avoids `∞` is closed. -/
private theorem isClosed_of_isCompact_of_infty_notMem [T2Space X] {K : Set (OnePoint X)}
    (hK : IsCompact K) (hinf : _root_.OnePoint.infty ∉ K) : IsClosed K := by
  have hEq : ((↑) : X → OnePoint X) '' (((↑) : X → OnePoint X) ⁻¹' K) = K := by
    ext z
    induction z using _root_.OnePoint.rec with
    | infty => simp [hinf]
    | coe x => simp
  have hK₀ : IsCompact (((↑) : X → OnePoint X) ⁻¹' K) :=
    _root_.OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.2 (hEq.symm ▸ hK)
  rw [← hEq]
  exact _root_.OnePoint.isClosed_image_coe.2 ⟨hK₀.isClosed, hK₀⟩

/-- The one-point compactification of any Hausdorff space is coherent. -/
theorem coherentSpace_of_t2 [T2Space X] : CoherentSpace (OnePoint X) where
  isCompact_inter K₁ K₂ hK₁ _ hK₂ _ := by
    by_cases h1 : _root_.OnePoint.infty ∈ K₁
    · by_cases h2 : _root_.OnePoint.infty ∈ K₂
      · refine isCompact_iff_finite_subcover.2 fun {ι} U hUo hUcov ↦ ?_
        obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hUcov ⟨h1, h2⟩)
        have hopen := (_root_.OnePoint.isOpen_iff_of_mem hi₀).1 (hUo i₀)
        let C : Set X := (((↑) : X → OnePoint X) ⁻¹' U i₀)ᶜ
        have hCcl : IsClosed (((↑) : X → OnePoint X) '' C) :=
          _root_.OnePoint.isClosed_image_coe.2 ⟨hopen.1, hopen.2⟩
        have hK₁C_comp : IsCompact (K₁ ∩ ((↑) : X → OnePoint X) '' C) := hK₁.inter_right hCcl
        have hK₁C_notinf : _root_.OnePoint.infty ∉ K₁ ∩ ((↑) : X → OnePoint X) '' C :=
          fun ⟨_, ⟨x, _, hEq⟩⟩ ↦ _root_.OnePoint.coe_ne_infty x hEq
        have hK₁C_cl : IsClosed (K₁ ∩ ((↑) : X → OnePoint X) '' C) :=
          isClosed_of_isCompact_of_infty_notMem hK₁C_comp hK₁C_notinf
        have hrem_comp : IsCompact ((K₁ ∩ K₂) ∩ ((↑) : X → OnePoint X) '' C) := by
          have hEq : (K₁ ∩ K₂) ∩ ((↑) : X → OnePoint X) '' C =
              K₂ ∩ (K₁ ∩ ((↑) : X → OnePoint X) '' C) := by
            ext z; simp only [mem_inter_iff]; tauto
          rw [hEq]
          exact hK₂.inter_right hK₁C_cl
        obtain ⟨t, ht⟩ := hrem_comp.elim_finite_subcover U hUo
          (inter_subset_left.trans hUcov)
        classical
        refine ⟨insert i₀ t, fun z hz ↦ ?_⟩
        by_cases hzU₀ : z ∈ U i₀
        · exact mem_biUnion (Finset.mem_insert_self i₀ t) hzU₀
        · have hzC : z ∈ ((↑) : X → OnePoint X) '' C := by
            induction z using _root_.OnePoint.rec with
            | infty => exact (hzU₀ hi₀).elim
            | coe x => exact ⟨x, hzU₀, rfl⟩
          obtain ⟨i, hit, hzi⟩ := mem_iUnion₂.1 (ht ⟨hz, hzC⟩)
          exact mem_biUnion (Finset.mem_insert_of_mem hit) hzi
      · exact hK₁.inter_right (isClosed_of_isCompact_of_infty_notMem hK₂ h2)
    · rw [inter_comm]
      exact hK₂.inter_right (isClosed_of_isCompact_of_infty_notMem hK₁ h1)

/-- The one-point compactification of a first-countable Hausdorff space is KC. (Hausdorffness
alone is insufficient: the one-point compactification of the Fortissimo space is not KC.) -/
theorem kcSpace_of_t2_of_firstCountable [T2Space X] [FirstCountableTopology X] :
    KCSpace (OnePoint X) where
  isClosed_of_isCompact K hK := by
    by_cases hinf : _root_.OnePoint.infty ∈ K
    · rw [← isOpen_compl_iff]
      have hnotinf : _root_.OnePoint.infty ∉ Kᶜ := not_not.2 hinf
      rw [_root_.OnePoint.isOpen_iff_of_notMem hnotinf, preimage_compl, isOpen_compl_iff]
      refine IsSeqClosed.isClosed fun u x hu htend ↦ ?_
      let C : Set X := range u ∪ {x}
      have hCcomp : IsCompact C := by
        refine isCompact_iff_finite_subcover.2 fun {ι} U hUo hUcov ↦ ?_
        obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hUcov (Or.inr rfl))
        have hev : ∀ᶠ n in atTop, u n ∈ U i₀ := htend.eventually ((hUo i₀).mem_nhds hi₀)
        obtain ⟨N, hN⟩ := eventually_atTop.1 hev
        have hch : ∀ k : Fin N, ∃ i : ι, u k ∈ U i := fun k ↦
          mem_iUnion.1 (hUcov (Or.inl ⟨k, rfl⟩))
        choose idx hidx using hch
        classical
        refine ⟨insert i₀ (Finset.univ.image idx), fun z hz ↦ ?_⟩
        rcases hz with ⟨n, rfl⟩ | rfl
        · by_cases hn : n < N
          · exact mem_biUnion (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem idx (Finset.mem_univ ⟨n, hn⟩))) (hidx ⟨n, hn⟩)
          · exact mem_biUnion (Finset.mem_insert_self i₀ _) (hN n (Nat.le_of_not_lt hn))
        · exact mem_biUnion (Finset.mem_insert_self i₀ _) hi₀
      have hCcl : IsClosed (((↑) : X → OnePoint X) '' C) :=
        _root_.OnePoint.isClosed_image_coe.2 ⟨hCcomp.isClosed, hCcomp⟩
      have hKC_comp : IsCompact (K ∩ ((↑) : X → OnePoint X) '' C) := hK.inter_right hCcl
      have hKC_notinf : _root_.OnePoint.infty ∉ K ∩ ((↑) : X → OnePoint X) '' C :=
        fun ⟨_, ⟨y, _, hEq⟩⟩ ↦ _root_.OnePoint.coe_ne_infty y hEq
      have hKC_cl : IsClosed (K ∩ ((↑) : X → OnePoint X) '' C) :=
        isClosed_of_isCompact_of_infty_notMem hKC_comp hKC_notinf
      have hpre_cl : IsClosed ((((↑) : X → OnePoint X) ⁻¹' K) ∩ C) := by
        have hEq : (((↑) : X → OnePoint X) ⁻¹' K) ∩ C =
            ((↑) : X → OnePoint X) ⁻¹' (K ∩ ((↑) : X → OnePoint X) '' C) := by
          ext y
          simp
        rw [hEq]
        exact hKC_cl.preimage _root_.OnePoint.continuous_coe
      have hmem : x ∈ (((↑) : X → OnePoint X) ⁻¹' K) ∩ C :=
        hpre_cl.mem_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨hu n, Or.inl ⟨n, rfl⟩⟩)
      exact hmem.1
    · exact isClosed_of_isCompact_of_infty_notMem hK hinf

/-- If `OnePoint X` is locally compact, then `X` is locally compact. -/
theorem locallyCompactSpace_of_onePoint [LocallyCompactSpace (OnePoint X)] :
    LocallyCompactSpace X :=
  _root_.OnePoint.isOpenEmbedding_coe.locallyCompactSpace

/-- If `X` is not locally compact, then `OnePoint X` is not locally compact. -/
theorem not_locallyCompactSpace_of_not_locallyCompact (h : ¬LocallyCompactSpace X) :
    ¬LocallyCompactSpace (OnePoint X) := fun _ ↦ h locallyCompactSpace_of_onePoint

/-- If `OnePoint X` is a Baire space, then `X` is a Baire space. -/
theorem baireSpace_of_onePoint [BaireSpace (OnePoint X)] : BaireSpace X :=
  _root_.OnePoint.isOpenEmbedding_coe.baireSpace

/-- If `X` is not a Baire space, then `OnePoint X` is not a Baire space. -/
theorem not_baireSpace_of_not_baire (h : ¬BaireSpace X) : ¬BaireSpace (OnePoint X) :=
  fun _ ↦ h baireSpace_of_onePoint

end Transfers

end OnePoint

end TopologyByExample
