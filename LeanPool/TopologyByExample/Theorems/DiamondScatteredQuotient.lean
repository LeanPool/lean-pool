/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Topology.Separation.GDelta
import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
import LeanPool.TopologyByExample.Theorems.Separation

/-!
# Collapsing one or two disjoint closed sets in a perfectly normal scattered space

Given a space `X` with disjoint closed nonempty subsets `A` and `B` that cannot be separated by a
clopen set:

* `CollapseOne X A` collapses `A` to a single point `CollapseOne.pt` and leaves `X \ A` untouched.
  If `X` is `T₁`, perfectly normal, zero-dimensional, and scattered, then `CollapseOne X A` is
  Hausdorff, perfectly normal, totally separated, scattered, and not zero-dimensional.
* `CollapseTwo X A B` collapses `A` to `CollapseTwo.ptA` and `B` to `CollapseTwo.ptB`, leaving
  `X \ (A ∪ B)` untouched. If `X` is `T₁`, perfectly normal, and scattered, then
  `CollapseTwo X A B` is Hausdorff, perfectly normal, scattered, and neither totally separated
  nor zero-dimensional.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Function

namespace TopologyByExample.Conj3ScatteredNormalZD

section CollapseOne

variable {X : Type*}

/-- The carrier obtained by collapsing a subset `A` of `X` to a single point `pt`. -/
inductive CollapseOne (X : Type*) (A : Set X) : Type _
  /-- The collapsed point representing `A`. -/
  | pt : CollapseOne X A
  /-- A point outside `A`. -/
  | of : {x : X // x ∉ A} → CollapseOne X A

/-- The quotient projection collapsing `A` to `CollapseOne.pt`. -/
def collapseOneMap (A : Set X) (x : X) : CollapseOne X A := by
  classical
  exact if hx : x ∈ A then .pt else .of ⟨x, hx⟩

theorem collapseOneMap_eq_pt_iff {A : Set X} {x : X} :
    collapseOneMap A x = .pt ↔ x ∈ A := by
  classical
  unfold collapseOneMap
  split_ifs with hx <;> simp [hx]

theorem collapseOneMap_eq_of_iff {A : Set X} {x : X} {y : Subtype (fun z : X ↦ z ∉ A)} :
    collapseOneMap A x = .of y ↔ x = y.val := by
  classical
  unfold collapseOneMap
  split_ifs with hx
  · constructor
    · intro h; cases h
    · rintro rfl; exact (y.property hx).elim
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; rfl

theorem collapseOneMap_preimage_pt (A : Set X) :
    collapseOneMap A ⁻¹' {.pt} = A := by
  ext x
  simp [collapseOneMap_eq_pt_iff]

theorem collapseOneMap_surjective {A : Set X} (hA : A.Nonempty) :
    Surjective (collapseOneMap A) := by
  rintro (⟨⟩ | ⟨x, hx⟩)
  · obtain ⟨a, ha⟩ := hA
    exact ⟨a, collapseOneMap_eq_pt_iff.2 ha⟩
  · exact ⟨x, collapseOneMap_eq_of_iff.2 rfl⟩

theorem preimage_image_collapseOneMap_of_subset {A U : Set X} (hAU : A ⊆ U) :
    collapseOneMap A ⁻¹' (collapseOneMap A '' U) = U := by
  ext x
  constructor
  · rintro ⟨y, hyU, hyx⟩
    by_cases hx : x ∈ A
    · exact hAU hx
    · have hy : y ∉ A := fun hyA ↦ hx (collapseOneMap_eq_pt_iff.1
        (hyx.symm.trans (collapseOneMap_eq_pt_iff.2 hyA)))
      have h1 : collapseOneMap A y = .of ⟨y, hy⟩ := collapseOneMap_eq_of_iff.2 rfl
      have h2 : collapseOneMap A x = .of ⟨x, hx⟩ := collapseOneMap_eq_of_iff.2 rfl
      rw [h1, h2] at hyx
      have hxy : y = x := congrArg Subtype.val (CollapseOne.of.inj hyx)
      exact hxy ▸ hyU
  · exact fun hx ↦ ⟨x, hx, rfl⟩

theorem preimage_image_collapseOneMap_of_disjoint {A U : Set X} (hAU : Disjoint U A) :
    collapseOneMap A ⁻¹' (collapseOneMap A '' U) = U := by
  ext x
  constructor
  · rintro ⟨y, hyU, hyx⟩
    have hy : y ∉ A := disjoint_left.1 hAU hyU
    have hx : x ∉ A := fun hxA ↦ hy (collapseOneMap_eq_pt_iff.1
      (hyx.trans (collapseOneMap_eq_pt_iff.2 hxA)))
    have h1 : collapseOneMap A y = .of ⟨y, hy⟩ := collapseOneMap_eq_of_iff.2 rfl
    have h2 : collapseOneMap A x = .of ⟨x, hx⟩ := collapseOneMap_eq_of_iff.2 rfl
    rw [h1, h2] at hyx
    have hxy : y = x := congrArg Subtype.val (CollapseOne.of.inj hyx)
    exact hxy ▸ hyU
  · exact fun hx ↦ ⟨x, hx, rfl⟩

theorem disjoint_image_collapseOneMap_of_disjoint {A U V : Set X}
    (hUV : Disjoint U V) (hVA : Disjoint V A) :
    Disjoint (collapseOneMap A '' U) (collapseOneMap A '' V) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyV, hyx⟩
  have hx : x ∈ collapseOneMap A ⁻¹' (collapseOneMap A '' V) := ⟨y, hyV, hyx⟩
  rw [preimage_image_collapseOneMap_of_disjoint hVA] at hx
  exact Set.disjoint_left.1 hUV hxU hx

variable [TopologicalSpace X]

/-- The quotient topology on `CollapseOne X A`. -/
instance instTopologicalSpaceCollapseOne (A : Set X) : TopologicalSpace (CollapseOne X A) :=
  TopologicalSpace.coinduced (collapseOneMap A) inferInstance

theorem continuous_collapseOneMap (A : Set X) : Continuous (collapseOneMap A) :=
  continuous_coinduced_rng

theorem isOpen_collapseOne_iff {A : Set X} {U : Set (CollapseOne X A)} :
    IsOpen U ↔ IsOpen (collapseOneMap A ⁻¹' U) :=
  Iff.rfl

theorem isClosed_collapseOne_iff {A : Set X} {F : Set (CollapseOne X A)} :
    IsClosed F ↔ IsClosed (collapseOneMap A ⁻¹' F) := by
  rw [← isOpen_compl_iff, ← isOpen_compl_iff, isOpen_collapseOne_iff, preimage_compl]

theorem isOpen_image_collapseOneMap_of_subset {A U : Set X} (hU : IsOpen U) (hAU : A ⊆ U) :
    IsOpen (collapseOneMap A '' U) := by
  rw [isOpen_collapseOne_iff, preimage_image_collapseOneMap_of_subset hAU]
  exact hU

theorem isOpen_image_collapseOneMap_of_disjoint {A U : Set X} (hU : IsOpen U) (hAU : Disjoint U A) :
    IsOpen (collapseOneMap A '' U) := by
  rw [isOpen_collapseOne_iff, preimage_image_collapseOneMap_of_disjoint hAU]
  exact hU

theorem isClosed_image_collapseOneMap {A F : Set X} (hA : IsClosed A) (hF : IsClosed F) :
    IsClosed (collapseOneMap A '' F) := by
  rw [isClosed_collapseOne_iff]
  by_cases hFA : (F ∩ A).Nonempty
  · have heq : collapseOneMap A ⁻¹' (collapseOneMap A '' F) = F ∪ A := by
      ext x
      constructor
      · rintro ⟨y, hyF, hyx⟩
        by_cases hx : x ∈ A
        · exact Or.inr hx
        · have hy : y ∉ A := fun hyA ↦ hx (collapseOneMap_eq_pt_iff.1
            (hyx.symm.trans (collapseOneMap_eq_pt_iff.2 hyA)))
          have h1 : collapseOneMap A y = .of ⟨y, hy⟩ := collapseOneMap_eq_of_iff.2 rfl
          have h2 : collapseOneMap A x = .of ⟨x, hx⟩ := collapseOneMap_eq_of_iff.2 rfl
          rw [h1, h2] at hyx
          have hxy : y = x := congrArg Subtype.val (CollapseOne.of.inj hyx)
          exact Or.inl (hxy ▸ hyF)
      · rintro (hxF | hxA)
        · exact ⟨x, hxF, rfl⟩
        · obtain ⟨a, haF, haA⟩ := hFA
          exact ⟨a, haF, (collapseOneMap_eq_pt_iff.2 haA).trans
            (collapseOneMap_eq_pt_iff.2 hxA).symm⟩
    rw [heq]
    exact hF.union hA
  · rw [Set.not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hFA
    rw [preimage_image_collapseOneMap_of_disjoint hFA]
    exact hF

theorem t2Space_collapseOne [NormalSpace X] [T1Space X] {A : Set X}
    (hA : IsClosed A) (hAne : A.Nonempty) : T2Space (CollapseOne X A) := by
  refine ⟨fun u v huv ↦ ?_⟩
  rcases u with ⟨⟩ | ⟨x, hx⟩ <;> rcases v with ⟨⟩ | ⟨y, hy⟩
  · exact (huv rfl).elim
  · obtain ⟨U, V, hUo, hVo, hAU, hyV, hUV⟩ :=
      normal_separation hA isClosed_singleton (disjoint_singleton_right.2 hy)
    obtain ⟨a, ha⟩ := hAne
    exact ⟨collapseOneMap A '' U, collapseOneMap A '' V,
      isOpen_image_collapseOneMap_of_subset hUo hAU,
      isOpen_image_collapseOneMap_of_disjoint hVo (hUV.symm.mono_right hAU),
      ⟨a, hAU ha, collapseOneMap_eq_pt_iff.2 ha⟩,
      ⟨y, hyV rfl, collapseOneMap_eq_of_iff.2 rfl⟩,
      disjoint_image_collapseOneMap_of_disjoint hUV (hUV.symm.mono_right hAU)⟩
  · obtain ⟨U, V, hUo, hVo, hAU, hxV, hUV⟩ :=
      normal_separation hA isClosed_singleton (disjoint_singleton_right.2 hx)
    obtain ⟨a, ha⟩ := hAne
    exact ⟨collapseOneMap A '' V, collapseOneMap A '' U,
      isOpen_image_collapseOneMap_of_disjoint hVo (hUV.symm.mono_right hAU),
      isOpen_image_collapseOneMap_of_subset hUo hAU,
      ⟨x, hxV rfl, collapseOneMap_eq_of_iff.2 rfl⟩,
      ⟨a, hAU ha, collapseOneMap_eq_pt_iff.2 ha⟩,
      (disjoint_image_collapseOneMap_of_disjoint hUV (hUV.symm.mono_right hAU)).symm⟩
  · have hxy : x ≠ y := fun h ↦ huv (congrArg CollapseOne.of (Subtype.ext h))
    have hdisj : Disjoint ({x} : Set X) ({y} ∪ A) := by
      rw [disjoint_singleton_left]
      rintro (rfl | hxA)
      · exact hxy rfl
      · exact hx hxA
    obtain ⟨U, V, hUo, hVo, hxU, hyAV, hUV⟩ :=
      normal_separation isClosed_singleton (isClosed_singleton.union hA) hdisj
    have hUA : Disjoint U A := hUV.mono_right (subset_union_right.trans hyAV)
    have hVA' : Disjoint (V \ A) A := disjoint_sdiff_left
    refine ⟨collapseOneMap A '' U, collapseOneMap A '' (V \ A),
      isOpen_image_collapseOneMap_of_disjoint hUo hUA,
      isOpen_image_collapseOneMap_of_disjoint (hVo.sdiff hA) hVA',
      ⟨x, hxU rfl, collapseOneMap_eq_of_iff.2 rfl⟩,
      ⟨y, ⟨hyAV (Or.inl rfl), hy⟩, collapseOneMap_eq_of_iff.2 rfl⟩,
      disjoint_image_collapseOneMap_of_disjoint (hUV.mono_right sdiff_subset) hVA'⟩

theorem normalSpace_collapseOne [NormalSpace X] {A : Set X}
    (hA : IsClosed A) (hAne : A.Nonempty) : NormalSpace (CollapseOne X A) := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  have hs' : IsClosed (collapseOneMap A ⁻¹' s) := isClosed_collapseOne_iff.1 hs
  have ht' : IsClosed (collapseOneMap A ⁻¹' t) := isClosed_collapseOne_iff.1 ht
  have hst' : Disjoint (collapseOneMap A ⁻¹' s) (collapseOneMap A ⁻¹' t) := hst.preimage _
  obtain ⟨U, V, hUo, hVo, hsU, htV, hUV⟩ := normal_separation hs' ht' hst'
  by_cases hns : (CollapseOne.pt : CollapseOne X A) ∈ s
  · have hAU : A ⊆ U := fun a ha ↦ hsU (by
      change collapseOneMap A a ∈ s
      rwa [collapseOneMap_eq_pt_iff.2 ha])
    have hVA : Disjoint V A := hUV.symm.mono_right hAU
    refine ⟨collapseOneMap A '' U, collapseOneMap A '' V,
      isOpen_image_collapseOneMap_of_subset hUo hAU,
      isOpen_image_collapseOneMap_of_disjoint hVo hVA, ?_, ?_,
      disjoint_image_collapseOneMap_of_disjoint hUV hVA⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := collapseOneMap_surjective hAne y
      exact ⟨x, hsU hy, rfl⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := collapseOneMap_surjective hAne y
      exact ⟨x, htV hy, rfl⟩
  · by_cases hnt : (CollapseOne.pt : CollapseOne X A) ∈ t
    · have hAV : A ⊆ V := fun a ha ↦ htV (by
        change collapseOneMap A a ∈ t
        rwa [collapseOneMap_eq_pt_iff.2 ha])
      have hUA : Disjoint U A := hUV.mono_right hAV
      refine ⟨collapseOneMap A '' U, collapseOneMap A '' V,
        isOpen_image_collapseOneMap_of_disjoint hUo hUA,
        isOpen_image_collapseOneMap_of_subset hVo hAV, ?_, ?_,
        (disjoint_image_collapseOneMap_of_disjoint hUV.symm hUA).symm⟩
      · intro y hy
        obtain ⟨x, rfl⟩ := collapseOneMap_surjective hAne y
        exact ⟨x, hsU hy, rfl⟩
      · intro y hy
        obtain ⟨x, rfl⟩ := collapseOneMap_surjective hAne y
        exact ⟨x, htV hy, rfl⟩
    · have hdisjA : Disjoint (collapseOneMap A ⁻¹' s) A := by
        rw [Set.disjoint_left]
        intro a haS haA
        have : CollapseOne.pt ∈ s := collapseOneMap_eq_pt_iff.2 haA ▸ haS
        exact hns this
      have hdisjB : Disjoint (collapseOneMap A ⁻¹' t) A := by
        rw [Set.disjoint_left]
        intro a haT haA
        have : CollapseOne.pt ∈ t := collapseOneMap_eq_pt_iff.2 haA ▸ haT
        exact hnt this
      refine ⟨collapseOneMap A '' (U \ A), collapseOneMap A '' (V \ A),
        isOpen_image_collapseOneMap_of_disjoint (hUo.sdiff hA) disjoint_sdiff_left,
        isOpen_image_collapseOneMap_of_disjoint (hVo.sdiff hA) disjoint_sdiff_left, ?_, ?_,
        disjoint_image_collapseOneMap_of_disjoint
          (hUV.mono sdiff_subset sdiff_subset) disjoint_sdiff_left⟩
      · intro y hy
        obtain ⟨x, rfl⟩ := collapseOneMap_surjective hAne y
        exact ⟨x, ⟨hsU hy, disjoint_left.1 hdisjA hy⟩, rfl⟩
      · intro y hy
        obtain ⟨x, rfl⟩ := collapseOneMap_surjective hAne y
        exact ⟨x, ⟨htV hy, disjoint_left.1 hdisjB hy⟩, rfl⟩

theorem perfectlyNormalSpace_collapseOne [PerfectlyNormalSpace X] {A : Set X}
    (hA : IsClosed A) (hAne : A.Nonempty) : PerfectlyNormalSpace (CollapseOne X A) := by
  have : NormalSpace (CollapseOne X A) := normalSpace_collapseOne hA hAne
  refine ⟨fun F hF ↦ ?_⟩
  have hF' : IsClosed (collapseOneMap A ⁻¹' F) := isClosed_collapseOne_iff.1 hF
  obtain ⟨U, hUo, hUeq⟩ := isGδ_iff_eq_iInter_nat.1 hF'.isGδ
  by_cases hnF : (CollapseOne.pt : CollapseOne X A) ∈ F
  · have hAF : A ⊆ collapseOneMap A ⁻¹' F := fun a ha ↦ by
      change collapseOneMap A a ∈ F
      rwa [collapseOneMap_eq_pt_iff.2 ha]
    have hAU : ∀ n, A ⊆ U n := fun n ↦ hAF.trans (hUeq.symm ▸ iInter_subset U n)
    have hFeq : F = ⋂ n, collapseOneMap A '' U n := by
      ext y
      obtain ⟨x, rfl⟩ := collapseOneMap_surjective hAne y
      simp only [mem_iInter]
      constructor
      · intro hx n
        exact ⟨x, (hUeq.symm ▸ iInter_subset U n) hx, rfl⟩
      · intro hx
        have hx' : x ∈ ⋂ n, U n := mem_iInter.2 fun n ↦ by
          have hmem : x ∈ collapseOneMap A ⁻¹' (collapseOneMap A '' U n) := hx n
          rwa [preimage_image_collapseOneMap_of_subset (hAU n)] at hmem
        have : x ∈ collapseOneMap A ⁻¹' F := hUeq.symm ▸ hx'
        exact this
    rw [hFeq]
    exact IsGδ.iInter_of_isOpen fun n ↦ isOpen_image_collapseOneMap_of_subset (hUo n) (hAU n)
  · have hdisj : Disjoint (collapseOneMap A ⁻¹' F) A := by
      rw [Set.disjoint_left]
      intro a haF haA
      have : CollapseOne.pt ∈ F := collapseOneMap_eq_pt_iff.2 haA ▸ haF
      exact hnF this
    obtain ⟨G, H, hGo, _, hFG, hAH, hGH⟩ := normal_separation hF' hA hdisj
    have hGA : Disjoint G A := hGH.mono_right hAH
    have hFeq : F = ⋂ n, collapseOneMap A '' (U n ∩ G) := by
      ext y
      obtain ⟨x, rfl⟩ := collapseOneMap_surjective hAne y
      simp only [mem_iInter]
      constructor
      · intro hx n
        exact ⟨x, ⟨(hUeq.symm ▸ iInter_subset U n) hx, hFG hx⟩, rfl⟩
      · intro hx
        have hx' : x ∈ ⋂ n, U n := mem_iInter.2 fun n ↦ by
          have hmem : x ∈ collapseOneMap A ⁻¹' (collapseOneMap A '' (U n ∩ G)) := hx n
          rw [preimage_image_collapseOneMap_of_disjoint (hGA.mono_left inter_subset_right)] at hmem
          exact hmem.1
        have : x ∈ collapseOneMap A ⁻¹' F := hUeq.symm ▸ hx'
        exact this
    rw [hFeq]
    exact IsGδ.iInter_of_isOpen fun n ↦
      isOpen_image_collapseOneMap_of_disjoint ((hUo n).inter hGo)
        (hGA.mono_left inter_subset_right)

theorem scatteredSpace_collapseOne [ScatteredSpace X] {A : Set X} (hA : IsClosed A) :
    ScatteredSpace (CollapseOne X A) := by
  refine scatteredSpace_iff_exists_isolated.2 fun S hS ↦ ?_
  by_cases hother : ∃ y : {x : X // x ∉ A}, (CollapseOne.of y : CollapseOne X A) ∈ S
  · let T : Set X := {x : X | ∃ hx : x ∉ A, (CollapseOne.of ⟨x, hx⟩ : CollapseOne X A) ∈ S}
    have hTne : T.Nonempty := by
      obtain ⟨⟨x, hx⟩, hxS⟩ := hother
      exact ⟨x, hx, hxS⟩
    obtain ⟨x, ⟨hxA, hxS⟩, W, hWnhds, hWT⟩ := ScatteredSpace.exists_isolated hTne
    obtain ⟨U, hUW, hUo, hxU⟩ := mem_nhds_iff.1 hWnhds
    let U' : Set X := U \ A
    have hU'o : IsOpen (collapseOneMap A '' U') :=
      isOpen_image_collapseOneMap_of_disjoint (hUo.sdiff hA) disjoint_sdiff_left
    have hxU' : (CollapseOne.of ⟨x, hxA⟩ : CollapseOne X A) ∈ collapseOneMap A '' U' :=
      ⟨x, ⟨hxU, hxA⟩, collapseOneMap_eq_of_iff.2 rfl⟩
    refine ⟨CollapseOne.of ⟨x, hxA⟩, hxS, collapseOneMap A '' U', hU'o.mem_nhds hxU', ?_⟩
    rintro z ⟨⟨w, ⟨hwU, hwA⟩, rfl⟩, hzS⟩
    have hwsome : collapseOneMap A w = .of ⟨w, hwA⟩ := collapseOneMap_eq_of_iff.2 rfl
    rw [hwsome] at hzS ⊢
    have hwT : w ∈ T := ⟨hwA, hzS⟩
    have hwx : w = x := mem_singleton_iff.1 (hWT ⟨hUW hwU, hwT⟩)
    exact congrArg CollapseOne.of (Subtype.ext hwx)
  · push Not at hother
    have hpt : (CollapseOne.pt : CollapseOne X A) ∈ S := by
      obtain ⟨z, hzS⟩ := hS
      rcases z with ⟨⟩ | y
      · exact hzS
      · exact (hother y hzS).elim
    refine ⟨.pt, hpt, univ, Filter.univ_mem, fun z hz ↦ ?_⟩
    rcases z with ⟨⟩ | y
    · rfl
    · exact (hother y hz.2).elim

theorem totallySeparatedSpace_collapseOne [ZeroDimensionalSpace X] [T1Space X] {A : Set X}
    (hA : IsClosed A) : TotallySeparatedSpace (CollapseOne X A) := by
  refine ⟨fun u _ v _ huv ↦ ?_⟩
  have sep_of : ∀ (x : {z : X // z ∉ A}) (w : CollapseOne X A), CollapseOne.of x ≠ w →
      ∃ U V : Set (CollapseOne X A), IsOpen U ∧ IsOpen V ∧
        CollapseOne.of x ∈ U ∧ w ∈ V ∧ univ ⊆ U ∪ V ∧ Disjoint U V := by
    intro ⟨x, hxA⟩ w hxw
    let K : Set X := A ∪ collapseOneMap A ⁻¹' {w}
    have hKcl : IsClosed K := by
      refine hA.union ?_
      rcases w with ⟨⟩ | ⟨y, hyA⟩
      · rw [collapseOneMap_preimage_pt]; exact hA
      · have heq : collapseOneMap A ⁻¹' {CollapseOne.of ⟨y, hyA⟩} = {y} := by
          ext z; simp [collapseOneMap_eq_of_iff]
        rw [heq]; exact isClosed_singleton
    have hxK : x ∉ K := by
      rintro (hx | hxw')
      · exact hxA hx
      · have h1 : collapseOneMap A x = .of ⟨x, hxA⟩ := collapseOneMap_eq_of_iff.2 rfl
        exact hxw (h1.symm.trans (mem_singleton_iff.1 hxw'))
    obtain ⟨C, ⟨hCclop, hxC⟩, hCK⟩ :=
      (zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.1 ‹_› x).mem_iff.1
        (hKcl.isOpen_compl.mem_nhds hxK)
    have hCA : Disjoint C A := by
      rw [Set.disjoint_left]
      intro z hzC hzA
      exact hCK hzC (Or.inl hzA)
    let U : Set (CollapseOne X A) := collapseOneMap A '' C
    have hUo : IsOpen U := isOpen_image_collapseOneMap_of_disjoint hCclop.isOpen hCA
    have hUc : IsClosed U := isClosed_image_collapseOneMap hA hCclop.isClosed
    have hxU : CollapseOne.of ⟨x, hxA⟩ ∈ U := ⟨x, hxC, collapseOneMap_eq_of_iff.2 rfl⟩
    have hwU : w ∉ U := by
      rintro ⟨z, hzC, rfl⟩
      exact hCK hzC (Or.inr rfl)
    exact ⟨U, Uᶜ, hUo, hUc.isOpen_compl, hxU, hwU, (union_compl_self U).symm.subset,
      disjoint_compl_right⟩
  rcases u with ⟨⟩ | x
  · rcases v with ⟨⟩ | y
    · exact (huv rfl).elim
    · obtain ⟨U, V, hUo, hVo, hyU, hnV, hcov, hdisj⟩ := sep_of y .pt huv.symm
      exact ⟨V, U, hVo, hUo, hnV, hyU, union_comm U V ▸ hcov, hdisj.symm⟩
  · exact sep_of x v huv

theorem not_zeroDimensionalSpace_collapseOne {A B : Set X}
    (hB : IsClosed B) (hAB : Disjoint A B)
    (hno : ¬ ∃ C : Set X, IsClopen C ∧ A ⊆ C ∧ Disjoint C B) :
    ¬ ZeroDimensionalSpace (CollapseOne X A) := by
  intro hzd
  let W : Set (CollapseOne X A) := (collapseOneMap A '' B)ᶜ
  have hWo : IsOpen W := by
    rw [isOpen_collapseOne_iff, preimage_compl, preimage_image_collapseOneMap_of_disjoint hAB.symm]
    exact hB.isOpen_compl
  have hnW : (CollapseOne.pt : CollapseOne X A) ∈ W := by
    rintro ⟨b, hbB, hbn⟩
    exact Set.disjoint_left.1 hAB (collapseOneMap_eq_pt_iff.1 hbn) hbB
  obtain ⟨K, ⟨hKclop, hnK⟩, hKW⟩ :=
    (zeroDimensionalSpace_iff_nhds_hasBasis_isClopen.1 hzd .pt).mem_iff.1 (hWo.mem_nhds hnW)
  apply hno
  refine ⟨collapseOneMap A ⁻¹' K,
    ⟨hKclop.isClosed.preimage (continuous_collapseOneMap A),
      hKclop.isOpen.preimage (continuous_collapseOneMap A)⟩, ?_, ?_⟩
  · intro a ha
    change collapseOneMap A a ∈ K
    rwa [collapseOneMap_eq_pt_iff.2 ha]
  · rw [Set.disjoint_left]
    intro b hbK hbB
    exact hKW hbK ⟨b, hbB, rfl⟩

end CollapseOne

section CollapseTwo

variable {X : Type*}

/-- The carrier obtained by collapsing two disjoint subsets `A` and `B` of `X` to two distinct
points `ptA` and `ptB`. -/
inductive CollapseTwo (X : Type*) (A B : Set X) : Type _
  /-- The collapsed point representing `A`. -/
  | ptA : CollapseTwo X A B
  /-- The collapsed point representing `B`. -/
  | ptB : CollapseTwo X A B
  /-- A point outside `A ∪ B`. -/
  | of : {x : X // x ∉ A ∧ x ∉ B} → CollapseTwo X A B

/-- The quotient projection collapsing `A` to `ptA` and `B` to `ptB`. -/
def collapseTwoMap (A B : Set X) (x : X) : CollapseTwo X A B := by
  classical
  exact if hxA : x ∈ A then .ptA
    else if hxB : x ∈ B then .ptB
    else .of ⟨x, hxA, hxB⟩

theorem collapseTwoMap_eq_ptA_iff {A B : Set X} {x : X} :
    collapseTwoMap A B x = .ptA ↔ x ∈ A := by
  classical
  unfold collapseTwoMap
  split_ifs with hxA hxB <;> simp [hxA]

theorem collapseTwoMap_eq_ptB_iff {A B : Set X} (hAB : Disjoint A B) {x : X} :
    collapseTwoMap A B x = .ptB ↔ x ∈ B := by
  classical
  unfold collapseTwoMap
  split_ifs with hxA hxB
  · simp [Set.disjoint_left.1 hAB hxA]
  · simp [hxB]
  · simp [hxB]

theorem collapseTwoMap_eq_of_iff {A B : Set X} {x : X}
    {y : Subtype (fun z : X ↦ z ∉ A ∧ z ∉ B)} :
    collapseTwoMap A B x = .of y ↔ x = y.val := by
  classical
  unfold collapseTwoMap
  split_ifs with hxA hxB
  · constructor
    · intro h; cases h
    · rintro rfl; exact (y.property.1 hxA).elim
  · constructor
    · intro h; cases h
    · rintro rfl; exact (y.property.2 hxB).elim
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; rfl

theorem collapseTwoMap_surjective {A B : Set X}
    (hAB : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    Surjective (collapseTwoMap A B) := by
  rintro (⟨⟩ | ⟨⟩ | ⟨x, hx⟩)
  · obtain ⟨a, ha⟩ := hAne
    exact ⟨a, collapseTwoMap_eq_ptA_iff.2 ha⟩
  · obtain ⟨b, hb⟩ := hBne
    exact ⟨b, (collapseTwoMap_eq_ptB_iff hAB).2 hb⟩
  · exact ⟨x, collapseTwoMap_eq_of_iff.2 rfl⟩

theorem preimage_image_collapseTwoMap_of_saturated {A B U : Set X} (hAB : Disjoint A B)
    (hA : A ⊆ U ∨ Disjoint U A) (hB : B ⊆ U ∨ Disjoint U B) :
    collapseTwoMap A B ⁻¹' (collapseTwoMap A B '' U) = U := by
  ext x
  constructor
  · rintro ⟨y, hyU, hyx⟩
    by_cases hxA : x ∈ A
    · have hyA : y ∈ A := collapseTwoMap_eq_ptA_iff.1
        (hyx.trans (collapseTwoMap_eq_ptA_iff.2 hxA))
      rcases hA with hAU | hUA
      · exact hAU hxA
      · exact (Set.disjoint_left.1 hUA hyU hyA).elim
    · by_cases hxB : x ∈ B
      · have hyB : y ∈ B := (collapseTwoMap_eq_ptB_iff hAB).1
          (hyx.trans ((collapseTwoMap_eq_ptB_iff hAB).2 hxB))
        rcases hB with hBU | hUB
        · exact hBU hxB
        · exact (Set.disjoint_left.1 hUB hyU hyB).elim
      · have hyA : y ∉ A := fun hyA ↦ hxA (collapseTwoMap_eq_ptA_iff.1
          (hyx.symm.trans (collapseTwoMap_eq_ptA_iff.2 hyA)))
        have hyB : y ∉ B := fun hyB ↦ hxB ((collapseTwoMap_eq_ptB_iff hAB).1
          (hyx.symm.trans ((collapseTwoMap_eq_ptB_iff hAB).2 hyB)))
        have h1 : collapseTwoMap A B y = .of ⟨y, hyA, hyB⟩ := collapseTwoMap_eq_of_iff.2 rfl
        have h2 : collapseTwoMap A B x = .of ⟨x, hxA, hxB⟩ := collapseTwoMap_eq_of_iff.2 rfl
        rw [h1, h2] at hyx
        have hxy : y = x := congrArg Subtype.val (CollapseTwo.of.inj hyx)
        exact hxy ▸ hyU
  · exact fun hx ↦ ⟨x, hx, rfl⟩

theorem disjoint_image_collapseTwoMap_of_saturated {A B U V : Set X} (hAB : Disjoint A B)
    (hUV : Disjoint U V) (hVA : A ⊆ V ∨ Disjoint V A) (hVB : B ⊆ V ∨ Disjoint V B) :
    Disjoint (collapseTwoMap A B '' U) (collapseTwoMap A B '' V) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hxU, rfl⟩ ⟨y, hyV, hyx⟩
  have hx : x ∈ collapseTwoMap A B ⁻¹' (collapseTwoMap A B '' V) := ⟨y, hyV, hyx⟩
  rw [preimage_image_collapseTwoMap_of_saturated hAB hVA hVB] at hx
  exact Set.disjoint_left.1 hUV hxU hx

variable [TopologicalSpace X]

/-- The quotient topology on `CollapseTwo X A B`. -/
instance instTopologicalSpaceCollapseTwo (A B : Set X) : TopologicalSpace (CollapseTwo X A B) :=
  TopologicalSpace.coinduced (collapseTwoMap A B) inferInstance

theorem continuous_collapseTwoMap (A B : Set X) : Continuous (collapseTwoMap A B) :=
  continuous_coinduced_rng

theorem isOpen_collapseTwo_iff {A B : Set X} {U : Set (CollapseTwo X A B)} :
    IsOpen U ↔ IsOpen (collapseTwoMap A B ⁻¹' U) :=
  Iff.rfl

theorem isClosed_collapseTwo_iff {A B : Set X} {F : Set (CollapseTwo X A B)} :
    IsClosed F ↔ IsClosed (collapseTwoMap A B ⁻¹' F) := by
  rw [← isOpen_compl_iff, ← isOpen_compl_iff, isOpen_collapseTwo_iff, preimage_compl]

theorem isOpen_image_collapseTwoMap_of_saturated {A B U : Set X} (hAB : Disjoint A B)
    (hUo : IsOpen U) (hA : A ⊆ U ∨ Disjoint U A) (hB : B ⊆ U ∨ Disjoint U B) :
    IsOpen (collapseTwoMap A B '' U) := by
  rw [isOpen_collapseTwo_iff, preimage_image_collapseTwoMap_of_saturated hAB hA hB]
  exact hUo

theorem t2Space_collapseTwo [NormalSpace X] [T1Space X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : T2Space (CollapseTwo X A B) := by
  classical
  refine ⟨fun u v huv ↦ ?_⟩
  let fiber : CollapseTwo X A B → Set X := fun w ↦ collapseTwoMap A B ⁻¹' {w}
  have hfiber_closed : ∀ w, IsClosed (fiber w) := fun w ↦ by
    rcases w with ⟨⟩ | ⟨⟩ | ⟨x, hxA, hxB⟩
    · have : fiber .ptA = A := by ext z; simp [fiber, collapseTwoMap_eq_ptA_iff]
      rw [this]; exact hA
    · have : fiber .ptB = B := by ext z; simp [fiber, collapseTwoMap_eq_ptB_iff hAB]
      rw [this]; exact hB
    · have : fiber (.of ⟨x, hxA, hxB⟩) = {x} := by
        ext z; simp [fiber, collapseTwoMap_eq_of_iff]
      rw [this]; exact isClosed_singleton
  have hfiber_ne : ∀ w, (fiber w).Nonempty := fun w ↦ by
    obtain ⟨x, rfl⟩ := collapseTwoMap_surjective hAB hAne hBne w
    exact ⟨x, rfl⟩
  let extra : Set X :=
    (if u ≠ .ptA ∧ v ≠ .ptA then A else ∅) ∪
    (if u ≠ .ptB ∧ v ≠ .ptB then B else ∅)
  have hextra_cl : IsClosed extra := by
    refine IsClosed.union ?_ ?_
    · split_ifs <;> [exact hA; exact isClosed_empty]
    · split_ifs <;> [exact hB; exact isClosed_empty]
  have hdisj : Disjoint (fiber u) (fiber v ∪ extra) := by
    rw [Set.disjoint_left]
    intro x hxu hxve
    rcases hxve with hxv | (hxA | hxB)
    · exact huv ((mem_singleton_iff.1 hxu).symm.trans (mem_singleton_iff.1 hxv))
    · split_ifs at hxA with h
      · exact h.1 ((mem_singleton_iff.1 hxu).symm.trans (collapseTwoMap_eq_ptA_iff.2 hxA))
      · exact hxA
    · split_ifs at hxB with h
      · exact h.1 ((mem_singleton_iff.1 hxu).symm.trans ((collapseTwoMap_eq_ptB_iff hAB).2 hxB))
      · exact hxB
  obtain ⟨U, V, hUo, hVo, huU, hvV, hUV⟩ :=
    normal_separation (hfiber_closed u) ((hfiber_closed v).union hextra_cl) hdisj
  let V' : Set X := V \ extra
  have hV'o : IsOpen V' := hVo.sdiff hextra_cl
  have hvV' : fiber v ⊆ V' := fun x hxv ↦ ⟨hvV (Or.inl hxv), by
    rintro (hxA | hxB)
    · split_ifs at hxA with h
      · exact h.2 ((mem_singleton_iff.1 hxv).symm.trans (collapseTwoMap_eq_ptA_iff.2 hxA))
      · exact hxA
    · split_ifs at hxB with h
      · exact h.2 ((mem_singleton_iff.1 hxv).symm.trans ((collapseTwoMap_eq_ptB_iff hAB).2 hxB))
      · exact hxB⟩
  have hU_satA : A ⊆ U ∨ Disjoint U A := by
    by_cases huf : u = .ptA
    · left; intro a ha; apply huU; change collapseTwoMap A B a = u
      rw [huf, collapseTwoMap_eq_ptA_iff.2 ha]
    · right
      by_cases hvf : v = .ptA
      · exact hUV.mono_right (fun a ha ↦ hvV (Or.inl (by
          change collapseTwoMap A B a = v; rw [hvf, collapseTwoMap_eq_ptA_iff.2 ha])))
      · exact hUV.mono_right (fun a ha ↦ hvV (Or.inr (Or.inl (by simp [huf, hvf, ha]))))
  have hU_satB : B ⊆ U ∨ Disjoint U B := by
    by_cases hut : u = .ptB
    · left; intro b hb; apply huU; change collapseTwoMap A B b = u
      rw [hut, (collapseTwoMap_eq_ptB_iff hAB).2 hb]
    · right
      by_cases hvt : v = .ptB
      · exact hUV.mono_right (fun b hb ↦ hvV (Or.inl (by
          change collapseTwoMap A B b = v; rw [hvt, (collapseTwoMap_eq_ptB_iff hAB).2 hb])))
      · exact hUV.mono_right (fun b hb ↦ hvV (Or.inr (Or.inr (by simp [hut, hvt, hb]))))
  have hV'_satA : A ⊆ V' ∨ Disjoint V' A := by
    by_cases hvf : v = .ptA
    · left; intro a ha; apply hvV'; change collapseTwoMap A B a = v
      rw [hvf, collapseTwoMap_eq_ptA_iff.2 ha]
    · right
      by_cases huf : u = .ptA
      · exact (hUV.mono_right sdiff_subset).symm.mono_right (fun a ha ↦ huU (by
          change collapseTwoMap A B a = u; rw [huf, collapseTwoMap_eq_ptA_iff.2 ha]))
      · rw [Set.disjoint_left]
        intro a haV' haA
        exact haV'.2 (Or.inl (by simp [huf, hvf, haA]))
  have hV'_satB : B ⊆ V' ∨ Disjoint V' B := by
    by_cases hvt : v = .ptB
    · left; intro b hb; apply hvV'; change collapseTwoMap A B b = v
      rw [hvt, (collapseTwoMap_eq_ptB_iff hAB).2 hb]
    · right
      by_cases hut : u = .ptB
      · exact (hUV.mono_right sdiff_subset).symm.mono_right (fun b hb ↦ huU (by
          change collapseTwoMap A B b = u; rw [hut, (collapseTwoMap_eq_ptB_iff hAB).2 hb]))
      · rw [Set.disjoint_left]
        intro b hbV' hbB
        exact hbV'.2 (Or.inr (by simp [hut, hvt, hbB]))
  obtain ⟨xu, hxu⟩ := hfiber_ne u
  obtain ⟨xv, hxv⟩ := hfiber_ne v
  exact ⟨collapseTwoMap A B '' U, collapseTwoMap A B '' V',
    isOpen_image_collapseTwoMap_of_saturated hAB hUo hU_satA hU_satB,
    isOpen_image_collapseTwoMap_of_saturated hAB hV'o hV'_satA hV'_satB,
    ⟨xu, huU hxu, hxu⟩, ⟨xv, hvV' hxv, hxv⟩,
    disjoint_image_collapseTwoMap_of_saturated hAB (hUV.mono_right sdiff_subset) hV'_satA hV'_satB⟩

theorem normalSpace_collapseTwo [NormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : NormalSpace (CollapseTwo X A B) := by
  classical
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  have hs' : IsClosed (collapseTwoMap A B ⁻¹' s) := isClosed_collapseTwo_iff.1 hs
  have ht' : IsClosed (collapseTwoMap A B ⁻¹' t) := isClosed_collapseTwo_iff.1 ht
  let extra : Set X :=
    (if (CollapseTwo.ptA : CollapseTwo X A B) ∉ s ∧ CollapseTwo.ptA ∉ t then A else ∅) ∪
    (if (CollapseTwo.ptB : CollapseTwo X A B) ∉ s ∧ CollapseTwo.ptB ∉ t then B else ∅)
  have hextra_cl : IsClosed extra := by
    refine IsClosed.union ?_ ?_
    · split_ifs <;> [exact hA; exact isClosed_empty]
    · split_ifs <;> [exact hB; exact isClosed_empty]
  have hdisj : Disjoint (collapseTwoMap A B ⁻¹' s) (collapseTwoMap A B ⁻¹' t ∪ extra) := by
    rw [Set.disjoint_left]
    intro x hxs hxte
    rcases hxte with hxt | (hxA | hxB)
    · exact Set.disjoint_left.1 hst hxs hxt
    · split_ifs at hxA with h
      · have : CollapseTwo.ptA ∈ s := collapseTwoMap_eq_ptA_iff.2 hxA ▸ hxs
        exact h.1 this
      · exact hxA
    · split_ifs at hxB with h
      · have : CollapseTwo.ptB ∈ s := (collapseTwoMap_eq_ptB_iff hAB).2 hxB ▸ hxs
        exact h.1 this
      · exact hxB
  obtain ⟨U, V, hUo, hVo, hsU, htV, hUV⟩ :=
    normal_separation hs' (ht'.union hextra_cl) hdisj
  let V' : Set X := V \ extra
  have hV'o : IsOpen V' := hVo.sdiff hextra_cl
  have htV' : collapseTwoMap A B ⁻¹' t ⊆ V' := fun x hxt ↦ ⟨htV (Or.inl hxt), by
    rintro (hxA | hxB)
    · split_ifs at hxA with h
      · have : CollapseTwo.ptA ∈ t := collapseTwoMap_eq_ptA_iff.2 hxA ▸ hxt
        exact h.2 this
      · exact hxA
    · split_ifs at hxB with h
      · have : CollapseTwo.ptB ∈ t := (collapseTwoMap_eq_ptB_iff hAB).2 hxB ▸ hxt
        exact h.2 this
      · exact hxB⟩
  have hU_satA : A ⊆ U ∨ Disjoint U A := by
    by_cases hfs : (CollapseTwo.ptA : CollapseTwo X A B) ∈ s
    · left; intro a ha; exact hsU (by
        change collapseTwoMap A B a ∈ s; rwa [collapseTwoMap_eq_ptA_iff.2 ha])
    · right
      by_cases hft : (CollapseTwo.ptA : CollapseTwo X A B) ∈ t
      · exact hUV.mono_right (fun a ha ↦ htV (Or.inl (by
          change collapseTwoMap A B a ∈ t; rwa [collapseTwoMap_eq_ptA_iff.2 ha])))
      · exact hUV.mono_right (fun a ha ↦ htV (Or.inr (Or.inl (by simp [hfs, hft, ha]))))
  have hU_satB : B ⊆ U ∨ Disjoint U B := by
    by_cases hts : (CollapseTwo.ptB : CollapseTwo X A B) ∈ s
    · left; intro b hb; exact hsU (by
        change collapseTwoMap A B b ∈ s; rwa [(collapseTwoMap_eq_ptB_iff hAB).2 hb])
    · right
      by_cases htt : (CollapseTwo.ptB : CollapseTwo X A B) ∈ t
      · exact hUV.mono_right (fun b hb ↦ htV (Or.inl (by
          change collapseTwoMap A B b ∈ t; rwa [(collapseTwoMap_eq_ptB_iff hAB).2 hb])))
      · exact hUV.mono_right (fun b hb ↦ htV (Or.inr (Or.inr (by simp [hts, htt, hb]))))
  have hV'_satA : A ⊆ V' ∨ Disjoint V' A := by
    by_cases hft : (CollapseTwo.ptA : CollapseTwo X A B) ∈ t
    · left; intro a ha; exact htV' (by
        change collapseTwoMap A B a ∈ t; rwa [collapseTwoMap_eq_ptA_iff.2 ha])
    · right
      by_cases hfs : (CollapseTwo.ptA : CollapseTwo X A B) ∈ s
      · exact (hUV.mono_right sdiff_subset).symm.mono_right (fun a ha ↦ hsU (by
          change collapseTwoMap A B a ∈ s; rwa [collapseTwoMap_eq_ptA_iff.2 ha]))
      · rw [Set.disjoint_left]
        intro a haV' haA
        exact haV'.2 (Or.inl (by simp [hfs, hft, haA]))
  have hV'_satB : B ⊆ V' ∨ Disjoint V' B := by
    by_cases htt : (CollapseTwo.ptB : CollapseTwo X A B) ∈ t
    · left; intro b hb; exact htV' (by
        change collapseTwoMap A B b ∈ t; rwa [(collapseTwoMap_eq_ptB_iff hAB).2 hb])
    · right
      by_cases hts : (CollapseTwo.ptB : CollapseTwo X A B) ∈ s
      · exact (hUV.mono_right sdiff_subset).symm.mono_right (fun b hb ↦ hsU (by
          change collapseTwoMap A B b ∈ s; rwa [(collapseTwoMap_eq_ptB_iff hAB).2 hb]))
      · rw [Set.disjoint_left]
        intro b hbV' hbB
        exact hbV'.2 (Or.inr (by simp [hts, htt, hbB]))
  refine ⟨collapseTwoMap A B '' U, collapseTwoMap A B '' V',
    isOpen_image_collapseTwoMap_of_saturated hAB hUo hU_satA hU_satB,
    isOpen_image_collapseTwoMap_of_saturated hAB hV'o hV'_satA hV'_satB, ?_, ?_,
    disjoint_image_collapseTwoMap_of_saturated hAB (hUV.mono_right sdiff_subset) hV'_satA hV'_satB⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := collapseTwoMap_surjective hAB hAne hBne y
    exact ⟨x, hsU hy, rfl⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := collapseTwoMap_surjective hAB hAne hBne y
    exact ⟨x, htV' hy, rfl⟩

theorem perfectlyNormalSpace_collapseTwo [PerfectlyNormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : PerfectlyNormalSpace (CollapseTwo X A B) := by
  classical
  have : NormalSpace (CollapseTwo X A B) := normalSpace_collapseTwo hA hB hAB hAne hBne
  refine ⟨fun F hF ↦ ?_⟩
  have hF' : IsClosed (collapseTwoMap A B ⁻¹' F) := isClosed_collapseTwo_iff.1 hF
  obtain ⟨U, hUo, hUeq⟩ := isGδ_iff_eq_iInter_nat.1 hF'.isGδ
  let D : Set X :=
    (if (CollapseTwo.ptA : CollapseTwo X A B) ∈ F then ∅ else A) ∪
    (if (CollapseTwo.ptB : CollapseTwo X A B) ∈ F then ∅ else B)
  have hDcl : IsClosed D := by
    refine IsClosed.union ?_ ?_
    · split_ifs <;> [exact isClosed_empty; exact hA]
    · split_ifs <;> [exact isClosed_empty; exact hB]
  have hdisj : Disjoint (collapseTwoMap A B ⁻¹' F) D := by
    rw [Set.disjoint_left]
    intro x hxF hxD
    rcases hxD with hxA | hxB
    · split_ifs at hxA with h
      · exact hxA
      · have : CollapseTwo.ptA ∈ F := collapseTwoMap_eq_ptA_iff.2 hxA ▸ hxF
        exact h this
    · split_ifs at hxB with h
      · exact hxB
      · have : CollapseTwo.ptB ∈ F := (collapseTwoMap_eq_ptB_iff hAB).2 hxB ▸ hxF
        exact h this
  obtain ⟨G, H, hGo, _, hFG, hDH, hGH⟩ := normal_separation hF' hDcl hdisj
  have hGD : Disjoint G D := hGH.mono_right hDH
  have hsatA : ∀ n, A ⊆ U n ∩ G ∨ Disjoint (U n ∩ G) A := fun n ↦ by
    by_cases hf : (CollapseTwo.ptA : CollapseTwo X A B) ∈ F
    · left
      intro a ha
      have haF : a ∈ collapseTwoMap A B ⁻¹' F := by
        change collapseTwoMap A B a ∈ F; rwa [collapseTwoMap_eq_ptA_iff.2 ha]
      exact ⟨(hUeq.symm ▸ iInter_subset U n) haF, hFG haF⟩
    · right
      exact hGD.mono inter_subset_right (fun a ha ↦ Or.inl (by simp [hf, ha]))
  have hsatB : ∀ n, B ⊆ U n ∩ G ∨ Disjoint (U n ∩ G) B := fun n ↦ by
    by_cases ht : (CollapseTwo.ptB : CollapseTwo X A B) ∈ F
    · left
      intro b hb
      have hbF : b ∈ collapseTwoMap A B ⁻¹' F := by
        change collapseTwoMap A B b ∈ F; rwa [(collapseTwoMap_eq_ptB_iff hAB).2 hb]
      exact ⟨(hUeq.symm ▸ iInter_subset U n) hbF, hFG hbF⟩
    · right
      exact hGD.mono inter_subset_right (fun b hb ↦ Or.inr (by simp [ht, hb]))
  have hFeq : F = ⋂ n, collapseTwoMap A B '' (U n ∩ G) := by
    ext y
    obtain ⟨x, rfl⟩ := collapseTwoMap_surjective hAB hAne hBne y
    simp only [mem_iInter]
    constructor
    · intro hx n
      exact ⟨x, ⟨(hUeq.symm ▸ iInter_subset U n) hx, hFG hx⟩, rfl⟩
    · intro hx
      have hx' : x ∈ ⋂ n, U n := mem_iInter.2 fun n ↦ by
        have hmem : x ∈ collapseTwoMap A B ⁻¹' (collapseTwoMap A B '' (U n ∩ G)) := hx n
        rw [preimage_image_collapseTwoMap_of_saturated hAB (hsatA n) (hsatB n)] at hmem
        exact hmem.1
      have : x ∈ collapseTwoMap A B ⁻¹' F := hUeq.symm ▸ hx'
      exact this
  rw [hFeq]
  exact IsGδ.iInter_of_isOpen fun n ↦
    isOpen_image_collapseTwoMap_of_saturated hAB ((hUo n).inter hGo) (hsatA n) (hsatB n)

theorem scatteredSpace_collapseTwo [ScatteredSpace X] [NormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : ScatteredSpace (CollapseTwo X A B) := by
  refine scatteredSpace_iff_exists_isolated.2 fun S hS ↦ ?_
  by_cases hother : ∃ y : {x : X // x ∉ A ∧ x ∉ B}, (CollapseTwo.of y : CollapseTwo X A B) ∈ S
  · let T : Set X := {x : X | ∃ hx : x ∉ A ∧ x ∉ B,
      (CollapseTwo.of ⟨x, hx⟩ : CollapseTwo X A B) ∈ S}
    have hTne : T.Nonempty := by
      obtain ⟨⟨x, hx⟩, hxS⟩ := hother
      exact ⟨x, hx, hxS⟩
    obtain ⟨x, ⟨hxAB, hxS⟩, W, hWnhds, hWT⟩ := ScatteredSpace.exists_isolated hTne
    obtain ⟨U, hUW, hUo, hxU⟩ := mem_nhds_iff.1 hWnhds
    let U' : Set X := U \ (A ∪ B)
    have hU'A : Disjoint U' A := disjoint_sdiff_left.mono_right subset_union_left
    have hU'B : Disjoint U' B := disjoint_sdiff_left.mono_right subset_union_right
    have hU'o : IsOpen (collapseTwoMap A B '' U') :=
      isOpen_image_collapseTwoMap_of_saturated hAB (hUo.sdiff (hA.union hB))
        (Or.inr hU'A) (Or.inr hU'B)
    have hxU' : (CollapseTwo.of ⟨x, hxAB⟩ : CollapseTwo X A B) ∈ collapseTwoMap A B '' U' :=
      ⟨x, ⟨hxU, by rintro (h | h) <;> [exact hxAB.1 h; exact hxAB.2 h]⟩,
        collapseTwoMap_eq_of_iff.2 rfl⟩
    refine ⟨CollapseTwo.of ⟨x, hxAB⟩, hxS, collapseTwoMap A B '' U', hU'o.mem_nhds hxU', ?_⟩
    rintro z ⟨⟨w, ⟨hwU, hwAB⟩, rfl⟩, hzS⟩
    have hwAB' : w ∉ A ∧ w ∉ B := ⟨fun h ↦ hwAB (Or.inl h), fun h ↦ hwAB (Or.inr h)⟩
    have hwinr : collapseTwoMap A B w = .of ⟨w, hwAB'⟩ := collapseTwoMap_eq_of_iff.2 rfl
    rw [hwinr] at hzS ⊢
    have hwT : w ∈ T := ⟨hwAB', hzS⟩
    have hwx : w = x := mem_singleton_iff.1 (hWT ⟨hUW hwU, hwT⟩)
    exact congrArg CollapseTwo.of (Subtype.ext hwx)
  · push Not at hother
    obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := normal_separation hA hB hAB
    have hU_open : IsOpen (collapseTwoMap A B '' U) :=
      isOpen_image_collapseTwoMap_of_saturated hAB hUo (Or.inl hAU) (Or.inr (hUV.mono_right hBV))
    have hV_open : IsOpen (collapseTwoMap A B '' V) :=
      isOpen_image_collapseTwoMap_of_saturated hAB hVo
        (Or.inr (hUV.symm.mono_right hAU)) (Or.inl hBV)
    by_cases hf : (CollapseTwo.ptA : CollapseTwo X A B) ∈ S
    · obtain ⟨a, ha⟩ := hAne
      refine ⟨.ptA, hf, collapseTwoMap A B '' U,
        hU_open.mem_nhds ⟨a, hAU ha, collapseTwoMap_eq_ptA_iff.2 ha⟩, ?_⟩
      rintro z ⟨⟨w, hwU, rfl⟩, hzS⟩
      by_cases hwA : w ∈ A
      · exact collapseTwoMap_eq_ptA_iff.2 hwA
      · by_cases hwB : w ∈ B
        · exact (Set.disjoint_left.1 hUV hwU (hBV hwB)).elim
        · have hof : collapseTwoMap A B w = .of ⟨w, hwA, hwB⟩ := collapseTwoMap_eq_of_iff.2 rfl
          rw [hof] at hzS
          exact (hother ⟨w, hwA, hwB⟩ hzS).elim
    · have ht : (CollapseTwo.ptB : CollapseTwo X A B) ∈ S := by
        obtain ⟨z, hzS⟩ := hS
        rcases z with ⟨⟩ | ⟨⟩ | y
        · exact (hf hzS).elim
        · exact hzS
        · exact (hother y hzS).elim
      obtain ⟨b, hb⟩ := hBne
      refine ⟨.ptB, ht, collapseTwoMap A B '' V,
        hV_open.mem_nhds ⟨b, hBV hb, (collapseTwoMap_eq_ptB_iff hAB).2 hb⟩, ?_⟩
      rintro z ⟨⟨w, hwV, rfl⟩, hzS⟩
      by_cases hwB : w ∈ B
      · exact (collapseTwoMap_eq_ptB_iff hAB).2 hwB
      · by_cases hwA : w ∈ A
        · exact (Set.disjoint_left.1 hUV (hAU hwA) hwV).elim
        · have hof : collapseTwoMap A B w = .of ⟨w, hwA, hwB⟩ := collapseTwoMap_eq_of_iff.2 rfl
          rw [hof] at hzS
          exact (hother ⟨w, hwA, hwB⟩ hzS).elim

theorem not_totallySeparatedSpace_collapseTwo {A B : Set X}
    (hAB : Disjoint A B)
    (hno : ¬ ∃ C : Set X, IsClopen C ∧ A ⊆ C ∧ Disjoint C B) :
    ¬ TotallySeparatedSpace (CollapseTwo X A B) := by
  intro hts
  have hne : (CollapseTwo.ptA : CollapseTwo X A B) ≠ CollapseTwo.ptB := by intro h; cases h
  obtain ⟨U, V, hUo, hVo, hfU, htV, hcov, hUV⟩ :=
    TotallySeparatedSpace.isTotallySeparated_univ (x := (CollapseTwo.ptA : CollapseTwo X A B))
      (mem_univ _) (y := CollapseTwo.ptB) (mem_univ _) hne
  have hUcl : IsClosed U := by
    have heq : Uᶜ = V := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hzV hzU ↦ Set.disjoint_left.1 hUV hzU hzV⟩
      rcases hcov (mem_univ z) with h | h
      · exact (hz h).elim
      · exact h
    rw [← isOpen_compl_iff, heq]
    exact hVo
  apply hno
  refine ⟨collapseTwoMap A B ⁻¹' U,
    ⟨hUcl.preimage (continuous_collapseTwoMap A B), hUo.preimage (continuous_collapseTwoMap A B)⟩,
    ?_, ?_⟩
  · intro a ha
    change collapseTwoMap A B a ∈ U
    rwa [collapseTwoMap_eq_ptA_iff.2 ha]
  · rw [Set.disjoint_left]
    intro b hbU hbB
    have hbt : collapseTwoMap A B b = .ptB := (collapseTwoMap_eq_ptB_iff hAB).2 hbB
    have hmem : (CollapseTwo.ptB : CollapseTwo X A B) ∈ U := hbt ▸ hbU
    exact Set.disjoint_left.1 hUV hmem htV

theorem not_zeroDimensionalSpace_collapseTwo [NormalSpace X] [T1Space X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hno : ¬ ∃ C : Set X, IsClopen C ∧ A ⊆ C ∧ Disjoint C B) :
    ¬ ZeroDimensionalSpace (CollapseTwo X A B) := by
  intro hzd
  have : T2Space (CollapseTwo X A B) := t2Space_collapseTwo hA hB hAB hAne hBne
  have : TotallySeparatedSpace (CollapseTwo X A B) := inferInstance
  exact not_totallySeparatedSpace_collapseTwo hAB hno ‹_›

end CollapseTwo

end TopologyByExample.Conj3ScatteredNormalZD
