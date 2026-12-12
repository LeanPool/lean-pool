/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import LeanPool.TopologyByExample.Spaces.RudinPart04
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.NormalCountablyMetacompact

/-!
# Ultrafilter closed extension of Rudin's Dowker space

Given a topological space `R` and an ultrafilter `F` on `ℕ`, the *ultrafilter closed extension*
`TopologyByExample.UltrafilterClosedExtension R F` is the disjoint union `R ⊕ ℕ` in which a set
`U` is open if and only if either `U = ∅`, or `inl ⁻¹' U` is open in `R` and `inr ⁻¹' U ∈ F`.

For any `T₁`, totally disconnected, non-countably metacompact space `R` and any free ultrafilter
`F` on `ℕ`:

* `UltrafilterClosedExtension R F` is hyperconnected (`PreirreducibleSpace`), hence connected,
  locally connected, and strongly connected;
* it is `T₁`;
* it is biconnected (`BiconnectedSpace`) without a dispersion point (`¬HasDispersionPoint`);
* `R` embeds into it as a closed subspace, so it is not countably metacompact
  (`¬CountablyMetacompactSpace`).

Instantiating this construction with `R = TopologyByExample.RudinDowker.Space` and
`F = Filter.hyperfilter ℕ` yields `TopologyByExample.UltrafilterRudinDowker`, a ZFC example of a
`T₁`, non-Hausdorff, locally connected, strongly connected, dispersion-free biconnected, totally
path disconnected space that is not countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample

/-- The ultrafilter closed extension of a topological space `R` by an ultrafilter `F` on `ℕ`:
a disjoint union of a closed copy of `R` and a copy of `ℕ` whose nonempty open sets are the sets
whose restriction to `R` is open in `R` and whose restriction to `ℕ` belongs to `F`. -/
inductive UltrafilterClosedExtension (R : Type) (F : Ultrafilter ℕ) : Type where
  /-- A point of the closed copy of `R`. -/
  | inl (r : R)
  /-- A point of the `ℕ` ultrafilter part. -/
  | inr (n : ℕ)

namespace UltrafilterClosedExtension

section Basic

variable {R : Type} {F : Ultrafilter ℕ}

/-- `inl` is injective. -/
theorem inl_injective : Function.Injective (inl (R := R) (F := F)) :=
  fun _ _ h ↦ by cases h; rfl

/-- `inr` is injective. -/
theorem inr_injective : Function.Injective (inr (R := R) (F := F)) :=
  fun _ _ h ↦ by cases h; rfl

/-- The complement of `range inl` is `range inr`. -/
theorem compl_range_inl : (range (inl (R := R) (F := F)))ᶜ = range (inr (R := R) (F := F)) := by
  ext x
  cases x with
  | inl r => simp
  | inr n => simp

/-- `UltrafilterClosedExtension R F` is nonempty. -/
instance : Nonempty (UltrafilterClosedExtension R F) := ⟨inr 0⟩

/-- `UltrafilterClosedExtension R F` is nontrivial. -/
instance : Nontrivial (UltrafilterClosedExtension R F) :=
  ⟨⟨inr 0, inr 1, fun h ↦ by cases h⟩⟩

end Basic

section Topology

variable {R : Type} [TopologicalSpace R] {F : Ultrafilter ℕ}

/-- The topology on `UltrafilterClosedExtension R F`: a set `s` is open if and only if `s = ∅`,
or `inl ⁻¹' s` is open in `R` and `inr ⁻¹' s ∈ F`. -/
instance : TopologicalSpace (UltrafilterClosedExtension R F) where
  IsOpen s := s = ∅ ∨ (IsOpen (inl ⁻¹' s) ∧ inr ⁻¹' s ∈ F)
  isOpen_univ := Or.inr ⟨isOpen_univ, univ_mem⟩
  isOpen_inter s t := by
    rintro (rfl | ⟨hsR, hsF⟩) (rfl | ⟨htR, htF⟩)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (inter_empty _)
    · exact Or.inr ⟨hsR.inter htR, inter_mem hsF htF⟩
  isOpen_sUnion S hS := by
    by_cases hne : ∃ s ∈ S, s ≠ ∅
    · refine Or.inr ⟨?_, ?_⟩
      · rw [preimage_sUnion]
        refine isOpen_biUnion fun s hs ↦ ?_
        rcases hS s hs with rfl | ⟨hsR, _⟩
        · exact isOpen_empty
        · exact hsR
      · obtain ⟨s, hsS, hsne⟩ := hne
        have hsF : inr ⁻¹' s ∈ F := (hS s hsS).resolve_left hsne |>.2
        exact mem_of_superset hsF (preimage_mono (subset_sUnion_of_mem hsS))
    · push Not at hne
      exact Or.inl (sUnion_eq_empty.mpr hne)

/-- Characterisation of open sets in `UltrafilterClosedExtension R F`. -/
theorem isOpen_iff {s : Set (UltrafilterClosedExtension R F)} :
    IsOpen s ↔ s = ∅ ∨ (IsOpen (inl ⁻¹' s) ∧ inr ⁻¹' s ∈ F) :=
  Iff.rfl

/-- Every open set has open preimage in `R`. -/
theorem isOpen_preimage_inl {s : Set (UltrafilterClosedExtension R F)} (hs : IsOpen s) :
    IsOpen (inl ⁻¹' s) := by
  rcases isOpen_iff.mp hs with rfl | ⟨hsR, _⟩
  · exact isOpen_empty
  · exact hsR

/-- Every nonempty open set has `ℕ`-preimage belonging to `F`. -/
theorem preimage_inr_mem_of_isOpen {s : Set (UltrafilterClosedExtension R F)} (hs : IsOpen s)
    (hne : s.Nonempty) : inr ⁻¹' s ∈ F :=
  (isOpen_iff.mp hs).resolve_left hne.ne_empty |>.2

/-- Every subset of `range inr` whose `ℕ`-preimage belongs to `F` is open. -/
theorem isOpen_image_inr {A : Set ℕ} (hA : A ∈ F) :
    IsOpen (inr (R := R) (F := F) '' A) := by
  refine Or.inr ⟨?_, ?_⟩
  · have hpre : inl (R := R) (F := F) ⁻¹' (inr '' A) = ∅ := by
      ext r
      simp
    rw [hpre]
    exact isOpen_empty
  · rwa [preimage_image_eq _ inr_injective]

/-- `UltrafilterClosedExtension R F` is hyperconnected for every ultrafilter `F`. -/
theorem preirreducibleSpace : PreirreducibleSpace (UltrafilterClosedExtension R F) := by
  refine ⟨fun u v hu hv hu' hv' ↦ ?_⟩
  rw [univ_inter] at hu' hv' ⊢
  obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem
    (inter_mem (preimage_inr_mem_of_isOpen hu hu') (preimage_inr_mem_of_isOpen hv hv'))
  exact ⟨inr n, hn⟩

/-- The inclusion `inl : R → UltrafilterClosedExtension R F` is a closed topological embedding. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding (inl (R := R) (F := F)) := by
  refine ⟨⟨⟨?_⟩, inl_injective⟩, ?_⟩
  · ext t
    constructor
    · intro ht
      refine ⟨inl '' t ∪ range inr, Or.inr ⟨?_, ?_⟩, ?_⟩
      · have hpre : inl (R := R) (F := F) ⁻¹' (inl '' t ∪ range inr) = t := by
          ext r
          simp
        rwa [hpre]
      · have hpre : inr (R := R) (F := F) ⁻¹' (inl '' t ∪ range inr) = univ := by
          ext n
          simp
        rw [hpre]
        exact univ_mem
      · ext r
        simp
    · rintro ⟨s, hs, rfl⟩
      exact isOpen_preimage_inl hs
  · rw [← isOpen_compl_iff, compl_range_inl]
    simpa [image_univ] using isOpen_image_inr (R := R) (F := F) (A := univ) univ_mem

/-- If `R` is not countably metacompact, neither is `UltrafilterClosedExtension R F`. -/
theorem not_countablyMetacompactSpace_of_not (hR : ¬CountablyMetacompactSpace R) :
    ¬CountablyMetacompactSpace (UltrafilterClosedExtension R F) := fun _ ↦
  hR (isClosedEmbedding_inl (R := R) (F := F)).countablyMetacompactSpace

section Free

variable (hF : (F : Filter ℕ) ≤ cofinite)
include hF

/-- For a free ultrafilter `F`, the complement of any `inr n` is open. -/
theorem isOpen_compl_singleton_inr (n : ℕ) :
    IsOpen ({inr (R := R) (F := F) n}ᶜ : Set (UltrafilterClosedExtension R F)) := by
  refine Or.inr ⟨?_, ?_⟩
  · have hpre : inl (R := R) (F := F) ⁻¹' ({inr n}ᶜ) = univ := by
      ext r
      simp
    rw [hpre]
    exact isOpen_univ
  · have hpre : inr (R := R) (F := F) ⁻¹' ({inr n}ᶜ) = {n}ᶜ := by
      ext m
      simp
    rw [hpre]
    exact hF (finite_singleton n).compl_mem_cofinite

/-- For a free ultrafilter `F` and a `T₁` space `R`, `UltrafilterClosedExtension R F` is `T₁`. -/
theorem t1Space [T1Space R] : T1Space (UltrafilterClosedExtension R F) := by
  refine ⟨fun x ↦ ?_⟩
  rw [← isOpen_compl_iff]
  cases x with
  | inl r =>
    refine Or.inr ⟨?_, ?_⟩
    · have hpre : inl (R := R) (F := F) ⁻¹' ({inl r}ᶜ) = {r}ᶜ := by
        ext r'
        simp
      rw [hpre]
      exact isClosed_singleton.isOpen_compl
    · have hpre : inr (R := R) (F := F) ⁻¹' ({inl r}ᶜ) = univ := by
        ext n
        simp
      rw [hpre]
      exact univ_mem
  | inr n => exact isOpen_compl_singleton_inr hF n

/-- Every nondegenerate preconnected subset of `UltrafilterClosedExtension R F` meets `ℕ` in a
member of `F`, when `R` is totally disconnected and `F` is free. -/
theorem preimage_inr_mem_of_isPreconnected [TotallyDisconnectedSpace R]
    {s : Set (UltrafilterClosedExtension R F)} (hs : IsPreconnected s) (hns : ¬s.Subsingleton) :
    inr ⁻¹' s ∈ F := by
  by_contra hnot
  have hcompl : (inr (R := R) (F := F) ⁻¹' s)ᶜ ∈ F :=
    Ultrafilter.compl_mem_iff_notMem.mpr hnot
  by_cases hne : (inr (R := R) (F := F) ⁻¹' s).Nonempty
  · obtain ⟨n, hn⟩ := hne
    set O : Set (UltrafilterClosedExtension R F) := inr '' insert n (inr ⁻¹' s)ᶜ
    have hO : IsOpen O := isOpen_image_inr (mem_of_superset hcompl (subset_insert n _))
    have hO' : IsOpen ({inr (R := R) (F := F) n}ᶜ : Set (UltrafilterClosedExtension R F)) :=
      isOpen_compl_singleton_inr hF n
    have hcov : s ⊆ O ∪ {inr n}ᶜ := by
      intro x _
      by_cases hx : x = inr n
      · exact Or.inl ⟨n, mem_insert _ _, hx.symm⟩
      · exact Or.inr hx
    have hsO : (s ∩ O).Nonempty := ⟨inr n, hn, ⟨n, mem_insert _ _, rfl⟩⟩
    have hsO' : (s ∩ {inr n}ᶜ).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      refine hns fun x hx y hy ↦ ?_
      have hx' : x = inr n := by
        by_contra hxn
        exact eq_empty_iff_forall_notMem.mp hempty x ⟨hx, hxn⟩
      have hy' : y = inr n := by
        by_contra hyn
        exact eq_empty_iff_forall_notMem.mp hempty y ⟨hy, hyn⟩
      exact hx'.trans hy'.symm
    obtain ⟨x, hxs, ⟨m, hm, rfl⟩, hxne⟩ := hs O {inr n}ᶜ hO hO' hcov hsO hsO'
    rcases mem_insert_iff.mp hm with rfl | hmc
    · exact hxne rfl
    · exact hmc hxs
  · rw [not_nonempty_iff_eq_empty] at hne
    have hsub : s ⊆ range (inl (R := R) (F := F)) := by
      intro x hx
      cases x with
      | inl r => exact ⟨r, rfl⟩
      | inr n => exact absurd hx (eq_empty_iff_forall_notMem.mp hne n)
    have htd : IsTotallyDisconnected (range (inl (R := R) (F := F))) := by
      rw [← image_univ]
      exact isClosedEmbedding_inl.isEmbedding.isTotallyDisconnected_image.mpr
        (TotallyDisconnectedSpace.isTotallyDisconnected_univ (α := R))
    exact hns (htd s hsub hs)

/-- For a free ultrafilter `F` and a totally disconnected space `R`,
`UltrafilterClosedExtension R F` is biconnected. -/
theorem biconnectedSpace [TotallyDisconnectedSpace R] :
    BiconnectedSpace (UltrafilterClosedExtension R F) := by
  have : PreirreducibleSpace (UltrafilterClosedExtension R F) := preirreducibleSpace
  refine { isPreconnected_univ := PreconnectedSpace.isPreconnected_univ
           partition_subsingleton := fun s t hs ht hdisj _ ↦ ?_ }
  by_contra hboth
  push Not at hboth
  have hsF := preimage_inr_mem_of_isPreconnected hF hs hboth.1.not_subsingleton
  have htF := preimage_inr_mem_of_isPreconnected hF ht hboth.2.not_subsingleton
  obtain ⟨n, hns, hnt⟩ := Ultrafilter.nonempty_of_mem (inter_mem hsF htF)
  exact Set.disjoint_left.mp hdisj hns hnt

/-- For a free ultrafilter `F`, `UltrafilterClosedExtension R F` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint (UltrafilterClosedExtension R F) := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_point
  set S : Set (UltrafilterClosedExtension R F) := range inr \ {p}
  have hSsub : S ⊆ {p}ᶜ := fun _ hx ↦ hx.2
  have hSpre : IsPreconnected S := by
    intro u v hu hv _ hSu hSv
    have huF : inr ⁻¹' u ∈ F := preimage_inr_mem_of_isOpen hu (hSu.mono inter_subset_right)
    have hvF : inr ⁻¹' v ∈ F := preimage_inr_mem_of_isOpen hv (hSv.mono inter_subset_right)
    have hpF : inr (R := R) (F := F) ⁻¹' ({p}ᶜ) ∈ F := by
      cases p with
      | inl r =>
        have hpre : inr (R := R) (F := F) ⁻¹' ({inl r}ᶜ) = univ := by
          ext n
          simp
        rw [hpre]
        exact univ_mem
      | inr k =>
        have hpre : inr (R := R) (F := F) ⁻¹' ({inr k}ᶜ) = {k}ᶜ := by
          ext n
          simp
        rw [hpre]
        exact hF (finite_singleton k).compl_mem_cofinite
    obtain ⟨n, ⟨hnu, hnv⟩, hnp⟩ := Ultrafilter.nonempty_of_mem (inter_mem (inter_mem huF hvF) hpF)
    exact ⟨inr n, ⟨⟨n, rfl⟩, hnp⟩, hnu, hnv⟩
  have hSss : S.Subsingleton := hp S hSsub hSpre
  cases p with
  | inl r =>
    have h01 : inr (R := R) (F := F) 0 = inr 1 :=
      hSss ⟨⟨0, rfl⟩, fun h ↦ by cases h⟩ ⟨⟨1, rfl⟩, fun h ↦ by cases h⟩
    cases h01
  | inr k =>
    have h12 : inr (R := R) (F := F) (k + 1) = inr (k + 2) :=
      hSss ⟨⟨k + 1, rfl⟩, fun h ↦ by have := inr_injective h; omega⟩
        ⟨⟨k + 2, rfl⟩, fun h ↦ by have := inr_injective h; omega⟩
    have := inr_injective h12
    omega

end Free

end Topology

end UltrafilterClosedExtension

/-- The ultrafilter closed extension of Rudin's Dowker space by `Filter.hyperfilter ℕ`. -/
abbrev UltrafilterRudinDowker : Type :=
  UltrafilterClosedExtension RudinDowker.Space (Filter.hyperfilter ℕ)

namespace UltrafilterRudinDowker

private theorem totallySeparatedSpace_rudin : TotallySeparatedSpace RudinDowker.Space := by
  refine ⟨fun x _ y _ hxy ↦ ?_⟩
  have hne : ∃ n : ℕ, x.coord n ≠ y.coord n := by
    by_contra hall
    push Not at hall
    exact hxy (RudinDowker.Space.ext (funext hall))
  obtain ⟨n, hn⟩ := hne
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hcl := RudinDowker.isClopen_coordinate_le n (x.coord n)
    refine ⟨{z : RudinDowker.Space | z.coord n ≤ x.coord n},
      {z : RudinDowker.Space | z.coord n ≤ x.coord n}ᶜ,
      hcl.isOpen, hcl.isClosed.isOpen_compl,
      show x.coord n ≤ x.coord n from le_rfl,
      show ¬y.coord n ≤ x.coord n from not_le.mpr hlt,
      by simp, disjoint_compl_right⟩
  · have hcl := RudinDowker.isClopen_coordinate_le n (y.coord n)
    refine ⟨{z : RudinDowker.Space | z.coord n ≤ y.coord n}ᶜ,
      {z : RudinDowker.Space | z.coord n ≤ y.coord n},
      hcl.isClosed.isOpen_compl, hcl.isOpen,
      show ¬x.coord n ≤ y.coord n from not_le.mpr hgt,
      show y.coord n ≤ y.coord n from le_rfl,
      by simp, disjoint_compl_left⟩

/-- `UltrafilterRudinDowker` is nonempty. -/
theorem nonempty : Nonempty UltrafilterRudinDowker := inferInstance

/-- `UltrafilterRudinDowker` is nontrivial. -/
theorem nontrivial : Nontrivial UltrafilterRudinDowker := inferInstance

/-- `UltrafilterRudinDowker` is hyperconnected. -/
theorem preirreducibleSpace : PreirreducibleSpace UltrafilterRudinDowker :=
  UltrafilterClosedExtension.preirreducibleSpace

/-- `UltrafilterRudinDowker` is `T₁`. -/
theorem t1Space : T1Space UltrafilterRudinDowker :=
  UltrafilterClosedExtension.t1Space hyperfilter_le_cofinite

/-- `UltrafilterRudinDowker` is biconnected. -/
theorem biconnectedSpace : BiconnectedSpace UltrafilterRudinDowker := by
  let _ := totallySeparatedSpace_rudin
  exact UltrafilterClosedExtension.biconnectedSpace hyperfilter_le_cofinite

/-- `UltrafilterRudinDowker` has no dispersion point. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint UltrafilterRudinDowker :=
  UltrafilterClosedExtension.not_hasDispersionPoint hyperfilter_le_cofinite

/-- `UltrafilterRudinDowker` is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace UltrafilterRudinDowker := by
  refine UltrafilterClosedExtension.not_countablyMetacompactSpace_of_not fun h ↦ ?_
  let _ := h
  exact RudinDowker.not_countablyParacompactSpace
    countablyParacompactSpace_of_normal_countablyMetacompact

end UltrafilterRudinDowker

end TopologyByExample
