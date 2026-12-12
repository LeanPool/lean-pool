/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.PointBlowUp
import LeanPool.TopologyByExample.Operators.ProductTransfers
import LeanPool.TopologyByExample.Operators.Wedge
import LeanPool.TopologyByExample.Operators.WedgeAt
import LeanPool.TopologyByExample.Theorems.Compactness

/-!
# Countability and compactness transfers for wedges and indiscrete blow-ups

This file proves exact preservation and reflection (`iff`) theorems for the eight countability and
compactness properties:

* first countability (`FirstCountableTopology`),
* second countability (`SecondCountableTopology`),
* separability (`TopologicalSpace.SeparableSpace`),
* the Lindelöf property (`LindelofSpace`),
* σ-compactness (`SigmaCompactSpace`),
* countable compactness (`CountablyCompactSpace`),
* sequential compactness (`SeqCompactSpace`),
* weak local compactness (`WeaklyLocallyCompactSpace`),

across surjective inducing maps, `PointBlowUp`, `WedgeAt` (at closed basepoints where needed),
`ClosedPointWedge`, `IndiscreteTailBlowUp`, and `IndiscreteLoopBlowUp`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

universe u v

/-! ### Countability and compactness along surjective inducing maps -/

namespace Topology.IsInducing

variable {X' : Type u} {X : Type v} [TopologicalSpace X'] [TopologicalSpace X] {f : X' → X}

private theorem isInducing_surjInv (hf : IsInducing f) (hs : Surjective f) :
    IsInducing (surjInv hs) := by
  have hcomp : f ∘ surjInv hs = id := funext (surjInv_eq hs)
  have hg : Continuous (surjInv hs) := hf.continuous_iff.2 (by rw [hcomp]; exact continuous_id)
  exact .of_comp hg hf.continuous (by rw [hcomp]; exact .id)

/-- Along a surjective inducing map, the domain is first countable if and only if the codomain
is. -/
theorem firstCountableTopology_iff_of_surjective (hf : IsInducing f) (hs : Surjective f) :
    FirstCountableTopology X' ↔ FirstCountableTopology X :=
  ⟨fun _ ↦ (hf.isInducing_surjInv hs).firstCountableTopology,
    fun _ ↦ hf.firstCountableTopology⟩

/-- Along a surjective inducing map, the domain is second countable if and only if the codomain
is. -/
theorem secondCountableTopology_iff_of_surjective (hf : IsInducing f) (hs : Surjective f) :
    SecondCountableTopology X' ↔ SecondCountableTopology X :=
  ⟨fun _ ↦ (hf.isInducing_surjInv hs).secondCountableTopology,
    fun _ ↦ hf.secondCountableTopology⟩

/-- Along a surjective inducing map, the domain is separable if and only if the codomain is. -/
theorem separableSpace_iff_of_surjective (hf : IsInducing f) (hs : Surjective f) :
    SeparableSpace X' ↔ SeparableSpace X := by
  refine ⟨fun _ ↦ hs.denseRange.separableSpace hf.continuous, fun h ↦ ?_⟩
  obtain ⟨D, hDc, hDd⟩ := h.exists_countable_dense
  refine ⟨⟨surjInv hs '' D, hDc.image _, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hUo ⟨x', hx'⟩
  obtain ⟨V, hVo, rfl⟩ := hf.isOpen_iff.1 hUo
  obtain ⟨d, hdV, hdD⟩ := hDd.inter_open_nonempty V hVo ⟨f x', hx'⟩
  refine ⟨surjInv hs d, ?_, mem_image_of_mem _ hdD⟩
  simpa only [mem_preimage, surjInv_eq hs d] using hdV

/-- Along a surjective inducing map, the domain is σ-compact if and only if the codomain is. -/
theorem sigmaCompactSpace_iff_of_surjective (hf : IsInducing f) (hs : Surjective f) :
    SigmaCompactSpace X' ↔ SigmaCompactSpace X := by
  constructor
  · intro _
    refine ⟨⟨fun n ↦ f '' compactCovering X' n,
      fun n ↦ (isCompact_compactCovering X' n).image hf.continuous, ?_⟩⟩
    rw [← image_iUnion, iUnion_compactCovering, image_univ_of_surjective hs]
  · intro _
    refine ⟨⟨fun n ↦ f ⁻¹' compactCovering X n, fun n ↦ ?_, ?_⟩⟩
    · rw [hf.isCompact_iff, image_preimage_eq _ hs]
      exact isCompact_compactCovering X n
    · rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]

/-- Along a surjective inducing map, the domain is countably compact if and only if the codomain
is. -/
theorem countablyCompactSpace_iff_of_surjective (hf : IsInducing f) (hs : Surjective f) :
    CountablyCompactSpace X' ↔ CountablyCompactSpace X := by
  constructor
  · intro h
    rw [← isCountablyCompact_univ_iff, ← image_univ_of_surjective hs]
    exact h.isCountablyCompact_univ.image hf.continuous
  · intro h
    rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_countable_open_cover]
    intro U hUo hUcov
    choose V hVo hVU using fun n ↦ hf.isOpen_iff.1 (hUo n)
    have hVcov : (univ : Set X) ⊆ ⋃ n, V n := fun x _ ↦ by
      obtain ⟨x', rfl⟩ := hs x
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hUcov (mem_univ x'))
      rw [← hVU n] at hn
      exact mem_iUnion.2 ⟨n, hn⟩
    obtain ⟨t, ht⟩ :=
      isCountablyCompact_iff_countable_open_cover.1 h.isCountablyCompact_univ V hVo hVcov
    refine ⟨t, fun x' _ ↦ ?_⟩
    obtain ⟨n, hnt, hn⟩ := mem_iUnion₂.1 (ht (mem_univ (f x')))
    refine mem_iUnion₂.2 ⟨n, hnt, ?_⟩
    rw [← hVU n]
    exact hn

/-- Along a surjective inducing map, the domain is sequentially compact if and only if the codomain
is. -/
theorem seqCompactSpace_iff_of_surjective (hf : IsInducing f) (hs : Surjective f) :
    SeqCompactSpace X' ↔ SeqCompactSpace X := by
  constructor
  · intro h
    rw [← isSeqCompact_univ_iff, ← image_univ_of_surjective hs]
    exact h.isSeqCompact_univ.image hf.continuous.seqContinuous
  · intro h
    rw [← isSeqCompact_univ_iff]
    intro u _
    obtain ⟨y, -, φ, hφ, hlim⟩ := h.isSeqCompact_univ (x := f ∘ u) (fun _ ↦ mem_univ _)
    refine ⟨surjInv hs y, mem_univ _, φ, hφ, ?_⟩
    rw [hf.tendsto_nhds_iff, surjInv_eq hs y]
    exact hlim

/-- Along a surjective inducing map, the domain is weakly locally compact if and only if the
codomain is. -/
theorem weaklyLocallyCompactSpace_iff_of_surjective (hf : IsInducing f) (hs : Surjective f) :
    WeaklyLocallyCompactSpace X' ↔ WeaklyLocallyCompactSpace X := by
  constructor
  · intro _
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds (surjInv hs x)
    refine ⟨f '' K, hKc.image hf.continuous, ?_⟩
    simpa only [surjInv_eq hs x] using (hf.isOpenMap_of_surjective hs).image_mem_nhds hKn
  · intro _
    refine ⟨fun x' ↦ ?_⟩
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds (f x')
    refine ⟨f ⁻¹' K, ?_, hf.continuous.continuousAt.preimage_mem_nhds hKn⟩
    rw [hf.isCompact_iff, image_preimage_eq _ hs]
    exact hKc

end Topology.IsInducing

namespace TopologyByExample

/-! ### Single-point indiscrete blow-up -/

namespace PointBlowUp

variable {X : Type u} [TopologicalSpace X] {p : X}

/-- First countability is preserved and reflected by `PointBlowUp`. -/
theorem firstCountableTopology_iff :
    FirstCountableTopology (PointBlowUp X p) ↔ FirstCountableTopology X :=
  isInducing_retract.firstCountableTopology_iff_of_surjective retract_surjective

/-- Second countability is preserved and reflected by `PointBlowUp`. -/
theorem secondCountableTopology_iff :
    SecondCountableTopology (PointBlowUp X p) ↔ SecondCountableTopology X :=
  isInducing_retract.secondCountableTopology_iff_of_surjective retract_surjective

/-- Separability is preserved and reflected by `PointBlowUp`. -/
theorem separableSpace_iff :
    SeparableSpace (PointBlowUp X p) ↔ SeparableSpace X :=
  isInducing_retract.separableSpace_iff_of_surjective retract_surjective

/-- The Lindelöf property is preserved and reflected by `PointBlowUp`. -/
theorem lindelofSpace_iff :
    LindelofSpace (PointBlowUp X p) ↔ LindelofSpace X :=
  isInducing_retract.lindelofSpace_iff_of_surjective retract_surjective

/-- σ-compactness is preserved and reflected by `PointBlowUp`. -/
theorem sigmaCompactSpace_iff :
    SigmaCompactSpace (PointBlowUp X p) ↔ SigmaCompactSpace X :=
  isInducing_retract.sigmaCompactSpace_iff_of_surjective retract_surjective

/-- Countable compactness is preserved and reflected by `PointBlowUp`. -/
theorem countablyCompactSpace_iff :
    CountablyCompactSpace (PointBlowUp X p) ↔ CountablyCompactSpace X :=
  isInducing_retract.countablyCompactSpace_iff_of_surjective retract_surjective

/-- Sequential compactness is preserved and reflected by `PointBlowUp`. -/
theorem seqCompactSpace_iff :
    SeqCompactSpace (PointBlowUp X p) ↔ SeqCompactSpace X :=
  isInducing_retract.seqCompactSpace_iff_of_surjective retract_surjective

/-- Weak local compactness is preserved and reflected by `PointBlowUp`. -/
theorem weaklyLocallyCompactSpace_iff :
    WeaklyLocallyCompactSpace (PointBlowUp X p) ↔ WeaklyLocallyCompactSpace X :=
  isInducing_retract.weaklyLocallyCompactSpace_iff_of_surjective retract_surjective

end PointBlowUp

/-! ### Wedge sum at explicit basepoints -/

namespace WedgeAt

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem retractLeft_surjective :
    Surjective (retractLeft (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
  fun x ↦ ⟨inl x, retractLeft_inl x⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem retractRight_surjective :
    Surjective (retractRight (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)) :=
  fun y ↦ ⟨inr y, retractRight_inr y⟩

private theorem nhds_glue_eq :
    𝓝 (glue : WedgeAt X Y x₀ y₀) = map inl (𝓝 x₀) ⊔ map inr (𝓝 y₀) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro s hs
    obtain ⟨h1, h2⟩ := mem_sup.1 hs
    obtain ⟨U, hUs, hUo, hx₀U⟩ := mem_nhds_iff.1 h1
    obtain ⟨V, hVs, hVo, hy₀V⟩ := mem_nhds_iff.1 h2
    exact mem_of_superset
      ((isOpen_union_image hUo hVo hx₀U hy₀V).mem_nhds (Or.inl ⟨x₀, hx₀U, inl_base⟩))
      (union_subset (image_subset_iff.2 hUs) (image_subset_iff.2 hVs))
  · exact show Tendsto _ _ _ by
      simpa only [inl_base] using
        (continuous_inl (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)).tendsto x₀
  · exact show Tendsto _ _ _ by
      simpa only [inr_base] using
        (continuous_inr (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)).tendsto y₀

private theorem nhds_left_eq (hx₀ : IsClosed ({x₀} : Set X)) (x : {x : X // x ≠ x₀}) :
    𝓝 (left x : WedgeAt X Y x₀ y₀) = map inl (𝓝 x.val) := by
  refine le_antisymm ?_ (show Tendsto _ _ _ by
    simpa only [inl_of_ne x.property, Subtype.eta] using
      (continuous_inl (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)).tendsto x.val)
  intro s hs
  obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.1 (mem_map.1 hs)
  have hU'o : IsOpen (U \ {x₀}) := hUo.sdiff hx₀
  exact mem_of_superset
    ((isOpen_image_inl_of_notMem hU'o (by simp)).mem_nhds
      ⟨x.val, ⟨hxU, x.property⟩, inl_of_ne x.property⟩)
    (image_subset_iff.2 (sdiff_subset.trans hUs))

private theorem nhds_right_eq (hy₀ : IsClosed ({y₀} : Set Y)) (y : {y : Y // y ≠ y₀}) :
    𝓝 (right y : WedgeAt X Y x₀ y₀) = map inr (𝓝 y.val) := by
  refine le_antisymm ?_ (show Tendsto _ _ _ by
    simpa only [inr_of_ne y.property, Subtype.eta] using
      (continuous_inr (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)).tendsto y.val)
  intro s hs
  obtain ⟨V, hVs, hVo, hyV⟩ := mem_nhds_iff.1 (mem_map.1 hs)
  have hV'o : IsOpen (V \ {y₀}) := hVo.sdiff hy₀
  exact mem_of_superset
    ((isOpen_image_inr_of_notMem hV'o (by simp)).mem_nhds
      ⟨y.val, ⟨hyV, y.property⟩, inr_of_ne y.property⟩)
    (image_subset_iff.2 (sdiff_subset.trans hVs))

/-- A wedge sum at closed basepoints is first countable if and only if both summands are first
countable. -/
theorem firstCountableTopology_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    FirstCountableTopology (WedgeAt X Y x₀ y₀) ↔
      FirstCountableTopology X ∧ FirstCountableTopology Y := by
  refine ⟨fun _ ↦ ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.firstCountableTopology,
    (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.firstCountableTopology⟩,
    fun ⟨_, _⟩ ↦ ⟨fun z ↦ ?_⟩⟩
  cases z with
  | glue =>
    rw [nhds_glue_eq]
    infer_instance
  | left x =>
    rw [nhds_left_eq hx₀ x]
    infer_instance
  | right y =>
    rw [nhds_right_eq hy₀ y]
    infer_instance

/-- A wedge sum at closed basepoints is second countable if and only if both summands are second
countable. -/
theorem secondCountableTopology_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    SecondCountableTopology (WedgeAt X Y x₀ y₀) ↔
      SecondCountableTopology X ∧ SecondCountableTopology Y := by
  refine ⟨fun _ ↦
      ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).isEmbedding.isInducing.secondCountableTopology,
       (isClosedEmbedding_inr (y₀ := y₀) hx₀).isEmbedding.isInducing.secondCountableTopology⟩,
    fun ⟨_, _⟩ ↦ ?_⟩
  let BX : Set (Set X) := countableBasis X
  let BY : Set (Set Y) := countableBasis Y
  let B₁ : Set (Set (WedgeAt X Y x₀ y₀)) := (fun U ↦ inl '' (U \ {x₀})) '' BX
  let B₂ : Set (Set (WedgeAt X Y x₀ y₀)) := (fun V ↦ inr '' (V \ {y₀})) '' BY
  let B₃ : Set (Set (WedgeAt X Y x₀ y₀)) :=
    (fun p : Set X × Set Y ↦ inl '' p.1 ∪ inr '' p.2) ''
      ({U ∈ BX | x₀ ∈ U} ×ˢ {V ∈ BY | y₀ ∈ V})
  have hBcount : ((B₁ ∪ B₂) ∪ B₃).Countable := by
    refine (((countable_countableBasis X).image _).union
      ((countable_countableBasis Y).image _)).union ?_
    exact (((countable_countableBasis X).mono (sep_subset _ _)).prod
      ((countable_countableBasis Y).mono (sep_subset _ _))).image _
  refine IsTopologicalBasis.secondCountableTopology (b := (B₁ ∪ B₂) ∪ B₃) ?_ hBcount
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun z W hzW hWo ↦ ?_
  · rintro w ((⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩) | ⟨⟨U, V⟩, ⟨⟨hU, hx₀U⟩, ⟨hV, hy₀V⟩⟩, rfl⟩)
    · exact isOpen_image_inl_of_notMem
        ((isOpen_of_mem_countableBasis hU).sdiff hx₀) (by simp)
    · exact isOpen_image_inr_of_notMem
        ((isOpen_of_mem_countableBasis hV).sdiff hy₀) (by simp)
    · exact isOpen_union_image (isOpen_of_mem_countableBasis hU)
        (isOpen_of_mem_countableBasis hV) hx₀U hy₀V
  · cases z with
    | glue =>
      obtain ⟨U, hU, hx₀U, hUW⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
        (show x₀ ∈ inl (x₀ := x₀) (y₀ := y₀) ⁻¹' W by simpa using hzW) hWo.1
      obtain ⟨V, hV, hy₀V, hVW⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
        (show y₀ ∈ inr (x₀ := x₀) (y₀ := y₀) ⁻¹' W by simpa using hzW) hWo.2
      exact ⟨inl '' U ∪ inr '' V, Or.inr ⟨(U, V), ⟨⟨hU, hx₀U⟩, ⟨hV, hy₀V⟩⟩, rfl⟩,
        Or.inl ⟨x₀, hx₀U, inl_base⟩,
        union_subset (image_subset_iff.2 hUW) (image_subset_iff.2 hVW)⟩
    | left x =>
      have hxO : x.val ∈ inl (x₀ := x₀) (y₀ := y₀) ⁻¹' W \ {x₀} :=
        ⟨by simpa [inl_of_ne x.property] using hzW, x.property⟩
      obtain ⟨U, hU, hxU, hUW⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
        hxO (hWo.1.sdiff hx₀)
      exact ⟨inl '' (U \ {x₀}), Or.inl (Or.inl ⟨U, hU, rfl⟩),
        ⟨x.val, ⟨hxU, x.property⟩, inl_of_ne x.property⟩,
        image_subset_iff.2 (sdiff_subset.trans (hUW.trans sdiff_subset))⟩
    | right y =>
      have hyO : y.val ∈ inr (x₀ := x₀) (y₀ := y₀) ⁻¹' W \ {y₀} :=
        ⟨by simpa [inr_of_ne y.property] using hzW, y.property⟩
      obtain ⟨V, hV, hyV, hVW⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
        hyO (hWo.2.sdiff hy₀)
      exact ⟨inr '' (V \ {y₀}), Or.inl (Or.inr ⟨V, hV, rfl⟩),
        ⟨y.val, ⟨hyV, y.property⟩, inr_of_ne y.property⟩,
        image_subset_iff.2 (sdiff_subset.trans (hVW.trans sdiff_subset))⟩

/-- A wedge sum `WedgeAt X Y x₀ y₀` is separable if and only if both summands are separable. -/
theorem separableSpace_iff :
    SeparableSpace (WedgeAt X Y x₀ y₀) ↔ SeparableSpace X ∧ SeparableSpace Y := by
  constructor
  · intro _
    have hL := retractLeft_surjective (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)
    have hR := retractRight_surjective (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)
    exact ⟨hL.denseRange.separableSpace continuous_retractLeft,
      hR.denseRange.separableSpace continuous_retractRight⟩
  · rintro ⟨hX, hY⟩
    obtain ⟨DX, hDXc, hDXd⟩ := hX.exists_countable_dense
    obtain ⟨DY, hDYc, hDYd⟩ := hY.exists_countable_dense
    refine ⟨⟨inl '' DX ∪ inr '' DY, (hDXc.image _).union (hDYc.image _), ?_⟩⟩
    rw [dense_iff_inter_open]
    intro W hWo ⟨z, hzW⟩
    cases z with
    | glue =>
      obtain ⟨d, hdW, hdD⟩ := hDXd.inter_open_nonempty (inl ⁻¹' W) hWo.1
        ⟨x₀, by simpa using hzW⟩
      exact ⟨inl d, hdW, Or.inl (mem_image_of_mem _ hdD)⟩
    | left x =>
      obtain ⟨d, hdW, hdD⟩ := hDXd.inter_open_nonempty (inl ⁻¹' W) hWo.1
        ⟨x.val, by simpa [inl_of_ne x.property] using hzW⟩
      exact ⟨inl d, hdW, Or.inl (mem_image_of_mem _ hdD)⟩
    | right y =>
      obtain ⟨d, hdW, hdD⟩ := hDYd.inter_open_nonempty (inr ⁻¹' W) hWo.2
        ⟨y.val, by simpa [inr_of_ne y.property] using hzW⟩
      exact ⟨inr d, hdW, Or.inr (mem_image_of_mem _ hdD)⟩

/-- A wedge sum `WedgeAt X Y x₀ y₀` is Lindelöf if and only if both summands are Lindelöf. -/
theorem lindelofSpace_iff :
    LindelofSpace (WedgeAt X Y x₀ y₀) ↔ LindelofSpace X ∧ LindelofSpace Y := by
  constructor
  · intro h
    have hL := retractLeft_surjective (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)
    have hR := retractRight_surjective (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)
    refine ⟨?_, ?_⟩
    · rw [← isLindelof_univ_iff, ← image_univ_of_surjective hL]
      exact h.isLindelof_univ.image continuous_retractLeft
    · rw [← isLindelof_univ_iff, ← image_univ_of_surjective hR]
      exact h.isLindelof_univ.image continuous_retractRight
  · rintro ⟨_, _⟩
    rw [← isLindelof_univ_iff, ← range_inl_union_range_inr (x₀ := x₀) (y₀ := y₀)]
    exact (isLindelof_range continuous_inl).union (isLindelof_range continuous_inr)

/-- A wedge sum `WedgeAt X Y x₀ y₀` is σ-compact if and only if both summands are σ-compact. -/
theorem sigmaCompactSpace_iff :
    SigmaCompactSpace (WedgeAt X Y x₀ y₀) ↔ SigmaCompactSpace X ∧ SigmaCompactSpace Y := by
  constructor
  · intro _
    refine ⟨⟨⟨fun n ↦ retractLeft '' compactCovering (WedgeAt X Y x₀ y₀) n,
      fun n ↦ (isCompact_compactCovering _ n).image continuous_retractLeft, ?_⟩⟩,
      ⟨⟨fun n ↦ retractRight '' compactCovering (WedgeAt X Y x₀ y₀) n,
      fun n ↦ (isCompact_compactCovering _ n).image continuous_retractRight, ?_⟩⟩⟩
    · rw [← image_iUnion, iUnion_compactCovering,
        image_univ_of_surjective retractLeft_surjective]
    · rw [← image_iUnion, iUnion_compactCovering,
        image_univ_of_surjective retractRight_surjective]
  · rintro ⟨_, _⟩
    refine ⟨⟨fun n ↦ inl '' compactCovering X n ∪ inr '' compactCovering Y n,
      fun n ↦ ((isCompact_compactCovering X n).image continuous_inl).union
        ((isCompact_compactCovering Y n).image continuous_inr), ?_⟩⟩
    rw [iUnion_union_distrib, ← image_iUnion, ← image_iUnion, iUnion_compactCovering,
      iUnion_compactCovering, image_univ, image_univ, range_inl_union_range_inr]

/-- A wedge sum `WedgeAt X Y x₀ y₀` is countably compact if and only if both summands are countably
compact. -/
theorem countablyCompactSpace_iff :
    CountablyCompactSpace (WedgeAt X Y x₀ y₀) ↔
      CountablyCompactSpace X ∧ CountablyCompactSpace Y := by
  constructor
  · intro h
    have hL := retractLeft_surjective (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)
    have hR := retractRight_surjective (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)
    refine ⟨?_, ?_⟩
    · rw [← isCountablyCompact_univ_iff, ← image_univ_of_surjective hL]
      exact h.isCountablyCompact_univ.image continuous_retractLeft
    · rw [← isCountablyCompact_univ_iff, ← image_univ_of_surjective hR]
      exact h.isCountablyCompact_univ.image continuous_retractRight
  · rintro ⟨hX, hY⟩
    rw [← isCountablyCompact_univ_iff, ← range_inl_union_range_inr (x₀ := x₀) (y₀ := y₀),
      ← image_univ, ← image_univ]
    exact (hX.isCountablyCompact_univ.image continuous_inl).union
      (hY.isCountablyCompact_univ.image continuous_inr)

/-- A wedge sum `WedgeAt X Y x₀ y₀` is sequentially compact if and only if both summands are
sequentially compact. -/
theorem seqCompactSpace_iff :
    SeqCompactSpace (WedgeAt X Y x₀ y₀) ↔ SeqCompactSpace X ∧ SeqCompactSpace Y := by
  constructor
  · intro h
    have hL := retractLeft_surjective (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)
    have hR := retractRight_surjective (X := X) (Y := Y) (x₀ := x₀) (y₀ := y₀)
    refine ⟨?_, ?_⟩
    · rw [← isSeqCompact_univ_iff, ← image_univ_of_surjective hL]
      exact h.isSeqCompact_univ.image continuous_retractLeft.seqContinuous
    · rw [← isSeqCompact_univ_iff, ← image_univ_of_surjective hR]
      exact h.isSeqCompact_univ.image continuous_retractRight.seqContinuous
  · rintro ⟨hX, hY⟩
    rw [← isSeqCompact_univ_iff, ← range_inl_union_range_inr (x₀ := x₀) (y₀ := y₀),
      ← image_univ, ← image_univ]
    exact (hX.isSeqCompact_univ.image continuous_inl.seqContinuous).union
      (hY.isSeqCompact_univ.image continuous_inr.seqContinuous)

/-- A wedge sum at closed basepoints is weakly locally compact if and only if both summands are
weakly locally compact. -/
theorem weaklyLocallyCompactSpace_iff
    (hx₀ : IsClosed ({x₀} : Set X)) (hy₀ : IsClosed ({y₀} : Set Y)) :
    WeaklyLocallyCompactSpace (WedgeAt X Y x₀ y₀) ↔
      WeaklyLocallyCompactSpace X ∧ WeaklyLocallyCompactSpace Y := by
  refine ⟨fun _ ↦ ⟨(isClosedEmbedding_inl (x₀ := x₀) hy₀).weaklyLocallyCompactSpace,
    (isClosedEmbedding_inr (y₀ := y₀) hx₀).weaklyLocallyCompactSpace⟩,
    fun ⟨_, _⟩ ↦ ⟨fun z ↦ ?_⟩⟩
  cases z with
  | glue =>
    obtain ⟨KX, hKXc, hKXn⟩ := exists_compact_mem_nhds x₀
    obtain ⟨KY, hKYc, hKYn⟩ := exists_compact_mem_nhds y₀
    obtain ⟨UX, hUXK, hUXo, hx₀UX⟩ := mem_nhds_iff.1 hKXn
    obtain ⟨UY, hUYK, hUYo, hy₀UY⟩ := mem_nhds_iff.1 hKYn
    exact ⟨inl '' KX ∪ inr '' KY,
      (hKXc.image continuous_inl).union (hKYc.image continuous_inr),
      mem_of_superset ((isOpen_union_image hUXo hUYo hx₀UX hy₀UY).mem_nhds
        (Or.inl ⟨x₀, hx₀UX, inl_base⟩))
        (union_subset_union (image_mono hUXK) (image_mono hUYK))⟩
  | left x =>
    obtain ⟨KX, hKXc, hKXn⟩ := exists_compact_mem_nhds x.val
    obtain ⟨UX, hUXK, hUXo, hxUX⟩ := mem_nhds_iff.1 hKXn
    by_cases hx₀UX : x₀ ∈ UX
    · obtain ⟨KY, hKYc, hKYn⟩ := exists_compact_mem_nhds y₀
      obtain ⟨UY, hUYK, hUYo, hy₀UY⟩ := mem_nhds_iff.1 hKYn
      exact ⟨inl '' KX ∪ inr '' KY,
        (hKXc.image continuous_inl).union (hKYc.image continuous_inr),
        mem_of_superset ((isOpen_union_image hUXo hUYo hx₀UX hy₀UY).mem_nhds
          (Or.inl ⟨x.val, hxUX, inl_of_ne x.property⟩))
          (union_subset_union (image_mono hUXK) (image_mono hUYK))⟩
    · exact ⟨inl '' KX, hKXc.image continuous_inl,
        mem_of_superset ((isOpen_image_inl_of_notMem hUXo hx₀UX).mem_nhds
          ⟨x.val, hxUX, inl_of_ne x.property⟩) (image_mono hUXK)⟩
  | right y =>
    obtain ⟨KY, hKYc, hKYn⟩ := exists_compact_mem_nhds y.val
    obtain ⟨UY, hUYK, hUYo, hyUY⟩ := mem_nhds_iff.1 hKYn
    by_cases hy₀UY : y₀ ∈ UY
    · obtain ⟨KX, hKXc, hKXn⟩ := exists_compact_mem_nhds x₀
      obtain ⟨UX, hUXK, hUXo, hx₀UX⟩ := mem_nhds_iff.1 hKXn
      exact ⟨inl '' KX ∪ inr '' KY,
        (hKXc.image continuous_inl).union (hKYc.image continuous_inr),
        mem_of_superset ((isOpen_union_image hUXo hUYo hx₀UX hy₀UY).mem_nhds
          (Or.inr ⟨y.val, hyUY, inr_of_ne y.property⟩))
          (union_subset_union (image_mono hUXK) (image_mono hUYK))⟩
    · exact ⟨inr '' KY, hKYc.image continuous_inr,
        mem_of_superset ((isOpen_image_inr_of_notMem hUYo hy₀UY).mem_nhds
          ⟨y.val, hyUY, inr_of_ne y.property⟩) (image_mono hUYK)⟩

end WedgeAt

/-! ### Closed-point wedge sum -/

namespace ClosedPointWedge

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable [hX : HasClosedPoint X] [hY : HasClosedPoint Y]

/-- A closed-point wedge sum is first countable if and only if both summands are first
countable. -/
theorem firstCountableTopology_iff :
    FirstCountableTopology (ClosedPointWedge X Y) ↔
      FirstCountableTopology X ∧ FirstCountableTopology Y :=
  (Homeomorph.firstCountableTopology_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.firstCountableTopology_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge sum is second countable if and only if both summands are second
countable. -/
theorem secondCountableTopology_iff :
    SecondCountableTopology (ClosedPointWedge X Y) ↔
      SecondCountableTopology X ∧ SecondCountableTopology Y :=
  (Homeomorph.secondCountableTopology_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.secondCountableTopology_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

/-- A closed-point wedge sum is separable if and only if both summands are separable. -/
theorem separableSpace_iff :
    SeparableSpace (ClosedPointWedge X Y) ↔ SeparableSpace X ∧ SeparableSpace Y :=
  (Homeomorph.separableSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.separableSpace_iff

/-- A closed-point wedge sum is Lindelöf if and only if both summands are Lindelöf. -/
theorem lindelofSpace_iff :
    LindelofSpace (ClosedPointWedge X Y) ↔ LindelofSpace X ∧ LindelofSpace Y :=
  (Homeomorph.lindelofSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.lindelofSpace_iff

/-- A closed-point wedge sum is σ-compact if and only if both summands are σ-compact. -/
theorem sigmaCompactSpace_iff :
    SigmaCompactSpace (ClosedPointWedge X Y) ↔ SigmaCompactSpace X ∧ SigmaCompactSpace Y :=
  (Homeomorph.sigmaCompactSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.sigmaCompactSpace_iff

/-- A closed-point wedge sum is countably compact if and only if both summands are countably
compact. -/
theorem countablyCompactSpace_iff :
    CountablyCompactSpace (ClosedPointWedge X Y) ↔
      CountablyCompactSpace X ∧ CountablyCompactSpace Y :=
  (Homeomorph.countablyCompactSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.countablyCompactSpace_iff

/-- A closed-point wedge sum is sequentially compact if and only if both summands are sequentially
compact. -/
theorem seqCompactSpace_iff :
    SeqCompactSpace (ClosedPointWedge X Y) ↔ SeqCompactSpace X ∧ SeqCompactSpace Y :=
  (Homeomorph.seqCompactSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    WedgeAt.seqCompactSpace_iff

/-- A closed-point wedge sum is weakly locally compact if and only if both summands are weakly
locally compact. -/
theorem weaklyLocallyCompactSpace_iff :
    WeaklyLocallyCompactSpace (ClosedPointWedge X Y) ↔
      WeaklyLocallyCompactSpace X ∧ WeaklyLocallyCompactSpace Y :=
  (Homeomorph.weaklyLocallyCompactSpace_iff (equivWedgeAt (X := X) (Y := Y))).trans
    (WedgeAt.weaklyLocallyCompactSpace_iff
      (isClosed_canonicalBasepoint hX) (isClosed_canonicalBasepoint hY))

end ClosedPointWedge

/-! ### Indiscrete tail blow-up -/

namespace IndiscreteTailBlowUp

variable {X : Type u} [TopologicalSpace X] [hX : HasClosedPoint X]

/-- First countability is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem firstCountableTopology_iff :
    FirstCountableTopology (IndiscreteTailBlowUp X) ↔ FirstCountableTopology X := by
  rw [Homeomorph.firstCountableTopology_iff (equivBlowUp (X := X)),
    PointBlowUp.firstCountableTopology_iff,
    WedgeAt.firstCountableTopology_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Second countability is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem secondCountableTopology_iff :
    SecondCountableTopology (IndiscreteTailBlowUp X) ↔ SecondCountableTopology X := by
  rw [Homeomorph.secondCountableTopology_iff (equivBlowUp (X := X)),
    PointBlowUp.secondCountableTopology_iff,
    WedgeAt.secondCountableTopology_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Separability is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem separableSpace_iff :
    SeparableSpace (IndiscreteTailBlowUp X) ↔ SeparableSpace X := by
  rw [Homeomorph.separableSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.separableSpace_iff, WedgeAt.separableSpace_iff]
  exact and_iff_left inferInstance

/-- The Lindelöf property is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem lindelofSpace_iff :
    LindelofSpace (IndiscreteTailBlowUp X) ↔ LindelofSpace X := by
  rw [Homeomorph.lindelofSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.lindelofSpace_iff, WedgeAt.lindelofSpace_iff]
  exact and_iff_left inferInstance

/-- σ-compactness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem sigmaCompactSpace_iff :
    SigmaCompactSpace (IndiscreteTailBlowUp X) ↔ SigmaCompactSpace X := by
  rw [Homeomorph.sigmaCompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.sigmaCompactSpace_iff, WedgeAt.sigmaCompactSpace_iff]
  exact and_iff_left inferInstance

/-- Countable compactness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem countablyCompactSpace_iff :
    CountablyCompactSpace (IndiscreteTailBlowUp X) ↔ CountablyCompactSpace X := by
  rw [Homeomorph.countablyCompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.countablyCompactSpace_iff, WedgeAt.countablyCompactSpace_iff]
  exact and_iff_left inferInstance

/-- Sequential compactness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem seqCompactSpace_iff :
    SeqCompactSpace (IndiscreteTailBlowUp X) ↔ SeqCompactSpace X := by
  rw [Homeomorph.seqCompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.seqCompactSpace_iff, WedgeAt.seqCompactSpace_iff]
  exact and_iff_left inferInstance

/-- Weak local compactness is preserved and reflected by `IndiscreteTailBlowUp`. -/
theorem weaklyLocallyCompactSpace_iff :
    WeaklyLocallyCompactSpace (IndiscreteTailBlowUp X) ↔ WeaklyLocallyCompactSpace X := by
  rw [Homeomorph.weaklyLocallyCompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.weaklyLocallyCompactSpace_iff,
    WedgeAt.weaklyLocallyCompactSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

end IndiscreteTailBlowUp

/-! ### Indiscrete loop blow-up -/

namespace IndiscreteLoopBlowUp

variable {X : Type u} [TopologicalSpace X] [hX : HasClosedPoint X]

/-- First countability is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem firstCountableTopology_iff :
    FirstCountableTopology (IndiscreteLoopBlowUp X) ↔ FirstCountableTopology X := by
  rw [Homeomorph.firstCountableTopology_iff (equivBlowUp (X := X)),
    PointBlowUp.firstCountableTopology_iff,
    WedgeAt.firstCountableTopology_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Second countability is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem secondCountableTopology_iff :
    SecondCountableTopology (IndiscreteLoopBlowUp X) ↔ SecondCountableTopology X := by
  rw [Homeomorph.secondCountableTopology_iff (equivBlowUp (X := X)),
    PointBlowUp.secondCountableTopology_iff,
    WedgeAt.secondCountableTopology_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

/-- Separability is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem separableSpace_iff :
    SeparableSpace (IndiscreteLoopBlowUp X) ↔ SeparableSpace X := by
  rw [Homeomorph.separableSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.separableSpace_iff, WedgeAt.separableSpace_iff]
  exact and_iff_left inferInstance

/-- The Lindelöf property is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem lindelofSpace_iff :
    LindelofSpace (IndiscreteLoopBlowUp X) ↔ LindelofSpace X := by
  rw [Homeomorph.lindelofSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.lindelofSpace_iff, WedgeAt.lindelofSpace_iff]
  exact and_iff_left inferInstance

/-- σ-compactness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem sigmaCompactSpace_iff :
    SigmaCompactSpace (IndiscreteLoopBlowUp X) ↔ SigmaCompactSpace X := by
  rw [Homeomorph.sigmaCompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.sigmaCompactSpace_iff, WedgeAt.sigmaCompactSpace_iff]
  exact and_iff_left inferInstance

/-- Countable compactness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem countablyCompactSpace_iff :
    CountablyCompactSpace (IndiscreteLoopBlowUp X) ↔ CountablyCompactSpace X := by
  rw [Homeomorph.countablyCompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.countablyCompactSpace_iff, WedgeAt.countablyCompactSpace_iff]
  exact and_iff_left inferInstance

/-- Sequential compactness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem seqCompactSpace_iff :
    SeqCompactSpace (IndiscreteLoopBlowUp X) ↔ SeqCompactSpace X := by
  rw [Homeomorph.seqCompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.seqCompactSpace_iff, WedgeAt.seqCompactSpace_iff]
  exact and_iff_left inferInstance

/-- Weak local compactness is preserved and reflected by `IndiscreteLoopBlowUp`. -/
theorem weaklyLocallyCompactSpace_iff :
    WeaklyLocallyCompactSpace (IndiscreteLoopBlowUp X) ↔ WeaklyLocallyCompactSpace X := by
  rw [Homeomorph.weaklyLocallyCompactSpace_iff (equivBlowUp (X := X)),
    PointBlowUp.weaklyLocallyCompactSpace_iff,
    WedgeAt.weaklyLocallyCompactSpace_iff
      (ClosedPointWedge.isClosed_canonicalBasepoint hX) isClosed_singleton]
  exact and_iff_left inferInstance

end IndiscreteLoopBlowUp

end TopologyByExample
