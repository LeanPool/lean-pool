/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.SierpinskiContinuum
public import LeanPool.TopologyByExample.Theorems.CompactAvoidance
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Compact, locally compact, and Polish biconnected spaces

This file proves the compact Hausdorff biconnectedness obstruction, extends it
to locally compact Hausdorff and σ-compact normal Hausdorff spaces, proves
Miller's finite-removal theorem for dispersion-free biconnected spaces, and
establishes a ZFC structural obstruction for Polish biconnected spaces.

## Main results

* `subsingleton_of_compactSpace_of_t2Space_of_biconnectedSpace`:
  every compact Hausdorff biconnected space has at most one point.
* `isTotallyDisconnected_of_isCompact_of_biconnectedSpace`:
  every compact subset of a Hausdorff biconnected space is totally disconnected.
* `subsingleton_of_sigmaCompactSpace_of_t2Space_of_normalSpace_of_biconnectedSpace`:
  every σ-compact normal Hausdorff biconnected space has at most one point.
* `subsingleton_of_weaklyLocallyCompactSpace_of_t2Space_of_biconnectedSpace`:
  every weakly locally compact Hausdorff biconnected space has at most one point.
* `isPreconnected_compl_finite_of_t1_nontrivial_biconnected_not_dispersion`:
  in a nontrivial T₁ biconnected space without a dispersion point, the complement
  of any finite set is connected (Miller 1932, Theorem 4).
* `exists_countable_closedSeparator_of_polishSpace_biconnected`:
  every nontrivial Polish biconnected space admits a countable closed separator.
* `not_countable_setOf_countable_closedSeparator_of_polishSpace_biconnected_not_dispersion`:
  a nontrivial Polish biconnected space without a dispersion point must have
  uncountably many countably infinite closed separators.

This file was written by Gemini (Google's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace Cardinal Ordinal Filter

namespace TopologyByExample

section CompactAndLocallyCompact

variable {X : Type*} [TopologicalSpace X]

/-- In a compact Hausdorff connected space, any closed neighbourhood of `x` avoiding `y`
contains a nondegenerate connected subset containing `x`. -/
private theorem exists_nontrivial_preconnected_of_mem_nhds_closed [T2Space X] [CompactSpace X]
    [PreconnectedSpace X] {x y : X} {F : Set X} (hFc : IsClosed F) (hFx : F ∈ 𝓝 x)
    (hyF : y ∉ F) : ∃ A ⊆ F, IsPreconnected A ∧ ¬A.Subsingleton := by
  let U := Fᶜ
  have hU : IsOpen U := hFc.isOpen_compl
  have hyU : y ∈ U := hyF
  have hx : x ∈ (univ : Set X) \ U := by simpa [U] using mem_of_mem_nhds hFx
  obtain ⟨z, hzC, hzU⟩ := connectedComponentIn_diff_inter_closure_nonempty
    isPreconnected_univ isCompact_univ hU ⟨y, trivial, hyU⟩ hx
  let A := connectedComponentIn ((univ : Set X) \ U) x
  have hAF : A ⊆ F := by
    simpa [A, U] using connectedComponentIn_subset ((univ : Set X) \ U) x
  have hzint : z ∉ interior F := by
    have : closure U = (interior F)ᶜ := closure_compl
    rwa [this] at hzU
  refine ⟨A, hAF, isPreconnected_connectedComponentIn, ?_⟩
  intro hs
  have hzx : z = x := hs hzC (mem_connectedComponentIn hx)
  exact hzint (hzx ▸ mem_interior_iff_mem_nhds.mpr hFx)

/-- Every compact Hausdorff biconnected space has at most one point. -/
theorem subsingleton_of_compactSpace_of_t2Space_of_biconnectedSpace [CompactSpace X] [T2Space X]
    [BiconnectedSpace X] : Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨F, hFx, hFc, hFU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  obtain ⟨G, hGy, hGc, hGV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hyV)
  have hyF : y ∉ F := fun hy ↦ Set.disjoint_left.mp hUV (hFU hy) hyV
  have hxG : x ∉ G := fun hx ↦ Set.disjoint_left.mp hUV hxU (hGV hx)
  obtain ⟨A, hAF, hAc, hAn⟩ := exists_nontrivial_preconnected_of_mem_nhds_closed hFc hFx hyF
  obtain ⟨B, hBG, hBc, hBn⟩ := exists_nontrivial_preconnected_of_mem_nhds_closed hGc hGy hxG
  have hdisj : Disjoint A B := hUV.mono (hAF.trans hFU) (hBG.trans hGV)
  exact (BiconnectedSpace.subsingleton_or_subsingleton hAc hBc hdisj).elim hAn hBn

/-- A preconnected subset of a biconnected space is biconnected as a subspace. -/
theorem biconnectedSpace_of_isPreconnected [BiconnectedSpace X] {s : Set X}
    (hs : IsPreconnected s) : BiconnectedSpace s where
  isPreconnected_univ := (isPreconnected_iff_preconnectedSpace.mp hs).isPreconnected_univ
  partition_subsingleton a b ha hb hdisj _ := by
    have hdisj' : Disjoint ((↑) '' a : Set X) ((↑) '' b : Set X) :=
      Set.disjoint_image_of_injective Subtype.val_injective hdisj
    rcases BiconnectedSpace.subsingleton_or_subsingleton
        (ha.image Subtype.val continuous_subtype_val.continuousOn)
        (hb.image Subtype.val continuous_subtype_val.continuousOn) hdisj' with ha' | hb'
    · left
      intro x hx y hy
      exact Subtype.ext (ha' (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
    · right
      intro x hx y hy
      exact Subtype.ext (hb' (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))

/-- Every Hausdorff biconnected space is punctiform: every compact subset is totally
disconnected. -/
theorem isTotallyDisconnected_of_isCompact_of_biconnectedSpace [T2Space X] [BiconnectedSpace X]
    {K : Set X} (hK : IsCompact K) : IsTotallyDisconnected K := by
  intro s hsK hsc x hx y hy
  have hclK : closure s ⊆ K := closure_minimal hsK hK.isClosed
  have hclCompact : IsCompact (closure s) := hK.of_isClosed_subset isClosed_closure hclK
  let : CompactSpace (closure s) := isCompact_iff_compactSpace.mp hclCompact
  let : BiconnectedSpace (closure s) := biconnectedSpace_of_isPreconnected hsc.closure
  have hsub : Subsingleton (closure s) :=
    subsingleton_of_compactSpace_of_t2Space_of_biconnectedSpace
  exact congrArg Subtype.val
    (hsub.elim ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩)

/-- Every σ-compact normal Hausdorff biconnected space has at most one point. -/
theorem subsingleton_of_sigmaCompactSpace_of_t2Space_of_normalSpace_of_biconnectedSpace
    [SigmaCompactSpace X] [T2Space X] [NormalSpace X] [BiconnectedSpace X] : Subsingleton X := by
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  obtain ⟨K, hK, hcover⟩ := SigmaCompactSpace.exists_compact_covering (X := X)
  exact CompactAvoidance.subsingleton_of_preconnected_compact_cover K hK
    (fun n ↦ isTotallyDisconnected_of_isCompact_of_biconnectedSpace (hK n)) hcover

/-- Every weakly locally compact Hausdorff biconnected space has at most one point. -/
theorem subsingleton_of_weaklyLocallyCompactSpace_of_t2Space_of_biconnectedSpace
    [WeaklyLocallyCompactSpace X] [T2Space X] [BiconnectedSpace X] : Subsingleton X := by
  by_cases hcomp : CompactSpace X
  · exact subsingleton_of_compactSpace_of_t2Space_of_biconnectedSpace
  have : NoncompactSpace X := ⟨fun h ↦ hcomp ⟨h⟩⟩
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  have : T2Space (OnePoint X) := inferInstance
  have : ConnectedSpace (OnePoint X) := inferInstance
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨L, hLc, hLy⟩ := exists_compact_mem_nhds y
  obtain ⟨F, hFx, hFc, hFU⟩ := exists_mem_nhds_isClosed_subset
    (Filter.inter_mem (hU.mem_nhds hxU) hKx)
  obtain ⟨G, hGy, hGc, hGV⟩ := exists_mem_nhds_isClosed_subset
    (Filter.inter_mem (hV.mem_nhds hyV) hLy)
  have hFcomp : IsCompact F := hKc.of_isClosed_subset hFc (hFU.trans inter_subset_right)
  have hGcomp : IsCompact G := hLc.of_isClosed_subset hGc (hGV.trans inter_subset_right)
  have hFimg_closed : IsClosed (((↑) : X → OnePoint X) '' F) :=
    (OnePoint.isClosed_image_coe).mpr ⟨hFc, hFcomp⟩
  have hGimg_closed : IsClosed (((↑) : X → OnePoint X) '' G) :=
    (OnePoint.isClosed_image_coe).mpr ⟨hGc, hGcomp⟩
  have hFimg_nhds : (((↑) : X → OnePoint X) '' F) ∈ 𝓝 (x : OnePoint X) := by
    rw [OnePoint.nhds_coe_eq]
    exact Filter.image_mem_map hFx
  have hGimg_nhds : (((↑) : X → OnePoint X) '' G) ∈ 𝓝 (y : OnePoint X) := by
    rw [OnePoint.nhds_coe_eq]
    exact Filter.image_mem_map hGy
  obtain ⟨A', hA'F, hA'c, hA'n⟩ := exists_nontrivial_preconnected_of_mem_nhds_closed
    hFimg_closed hFimg_nhds OnePoint.infty_notMem_image_coe
  obtain ⟨B', hB'G, hB'c, hB'n⟩ := exists_nontrivial_preconnected_of_mem_nhds_closed
    hGimg_closed hGimg_nhds OnePoint.infty_notMem_image_coe
  let A : Set X := ((↑) : X → OnePoint X) ⁻¹' A'
  let B : Set X := ((↑) : X → OnePoint X) ⁻¹' B'
  have hAimg : ((↑) : X → OnePoint X) '' A = A' := by
    apply image_preimage_eq_of_subset
    exact hA'F.trans (image_subset_range _ _)
  have hBimg : ((↑) : X → OnePoint X) '' B = B' := by
    apply image_preimage_eq_of_subset
    exact hB'G.trans (image_subset_range _ _)
  have hAc : IsPreconnected A := by
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, hAimg]
    exact hA'c
  have hBc : IsPreconnected B := by
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, hBimg]
    exact hB'c
  have hAn : ¬A.Subsingleton := fun hs ↦ hA'n (hAimg ▸ hs.image _)
  have hBn : ¬B.Subsingleton := fun hs ↦ hB'n (hBimg ▸ hs.image _)
  have hAF : A ⊆ F := fun z hz ↦ by
    obtain ⟨w, hwF, hwe⟩ := hA'F hz
    exact OnePoint.coe_injective hwe ▸ hwF
  have hBG : B ⊆ G := fun z hz ↦ by
    obtain ⟨w, hwG, hwe⟩ := hB'G hz
    exact OnePoint.coe_injective hwe ▸ hwG
  have hdisj : Disjoint A B :=
    hUV.mono (hAF.trans (hFU.trans inter_subset_left)) (hBG.trans (hGV.trans inter_subset_left))
  exact (BiconnectedSpace.subsingleton_or_subsingleton hAc hBc hdisj).elim hAn hBn

end CompactAndLocallyCompact

section FiniteRemoval

variable {X : Type*} [TopologicalSpace X]

private def SeparatedPair (a b : Set X) : Prop :=
  Disjoint a (closure b) ∧ Disjoint b (closure a)

private theorem exists_separatedPair {s : Set X} (hs : ¬IsPreconnected s) :
    ∃ a b, a.Nonempty ∧ b.Nonempty ∧ a ∪ b = s ∧ SeparatedPair a b := by
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hs
  push Not at hs
  obtain ⟨u, v, hu, hv, hcov, hd, hnu, hnv⟩ := hs
  obtain ⟨x, hxs, hxv⟩ := Set.not_subset.mp hnv
  obtain ⟨y, hys, hyu⟩ := Set.not_subset.mp hnu
  have hdis {z : X} (hz : z ∈ s) (hzu : z ∈ u) (hzv : z ∈ v) : False := by
    have h : z ∈ s ∩ (u ∩ v) := ⟨hz, hzu, hzv⟩
    rwa [hd] at h
  refine ⟨s ∩ u, s ∩ v, ⟨x, hxs, (hcov hxs).resolve_right hxv⟩,
    ⟨y, hys, (hcov hys).resolve_left hyu⟩, by grind, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ ha hb ↦
      hdis ha.1 ha.2 (closure_minimal inter_subset_right hv hb)
  · exact Set.disjoint_left.mpr fun _ hb ha ↦
      hdis hb.1 (closure_minimal inter_subset_right hu ha) hb.2

private theorem subset_left_or_right_of_separatedPair {s a b : Set X} (hs : IsPreconnected s)
    (hcov : s ⊆ a ∪ b) (hd : SeparatedPair a b) : s ⊆ a ∨ s ⊆ b := by
  have ha := Set.disjoint_left.mp hd.1
  have hb := Set.disjoint_left.mp hd.2
  have hc : s ⊆ closure a ∪ closure b :=
    hcov.trans (union_subset_union subset_closure subset_closure)
  have hi : s ∩ (closure a ∩ closure b) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x ⟨hx, hxa, hxb⟩
    exact (hcov hx).elim (fun h ↦ ha h hxb) (fun h ↦ hb h hxa)
  exact (isPreconnected_iff_subset_of_disjoint_closed.mp hs _ _ isClosed_closure
    isClosed_closure hc hi).imp
    (fun h _ hx ↦ (hcov hx).resolve_right (fun hs' ↦ hb hs' (h hx)))
    (fun h _ hx ↦ (hcov hx).resolve_left (fun hs' ↦ ha hs' (h hx)))

private theorem isPreconnected_insert_of_separatedPair [PreconnectedSpace X] {p : X} {a b : Set X}
    (hc : a ∪ b = {p}ᶜ) (hd : SeparatedPair a b) : IsPreconnected (insert p b) := by
  by_contra hn
  obtain ⟨c, d, hcn, hdn, hcd, hsep⟩ := exists_separatedPair hn
  have contra {c d : Set X} (hcn : c.Nonempty) (hdn : d.Nonempty) (hcd : c ∪ d = insert p b)
      (hsep : SeparatedPair c d) (hpc : p ∈ c) : False := by
    have hdb : d ⊆ b := by
      intro x hx
      have hxb : x ∈ insert p b := hcd ▸ Or.inr hx
      exact hxb.resolve_left fun hxp ↦
        Set.disjoint_left.mp hsep.1 (hxp ▸ hpc) (subset_closure hx)
    have hse : SeparatedPair (a ∪ c) d := by
      constructor
      · exact disjoint_union_left.mpr ⟨hd.1.mono_right (closure_mono hdb), hsep.1⟩
      · rw [closure_union]
        exact disjoint_union_right.mpr ⟨hd.2.mono_left hdb, hsep.2⟩
    have hall : (univ : Set X) ⊆ (a ∪ c) ∪ d := by
      intro x _
      by_cases hxp : x = p
      · exact Or.inl (Or.inr (hxp ▸ hpc))
      have hab : x ∈ a ∪ b := hc.symm ▸ hxp
      rcases hab with ha | hb
      · exact Or.inl (Or.inl ha)
      · have hcd' : x ∈ c ∪ d := hcd.symm ▸ Or.inr hb
        exact hcd'.imp_left Or.inr
    rcases subset_left_or_right_of_separatedPair isPreconnected_univ hall hse with hl | hr
    · obtain ⟨x, hx⟩ := hdn
      exact Set.disjoint_left.mp hse.1 (hl trivial) (subset_closure hx)
    · obtain ⟨x, hx⟩ := hcn
      exact Set.disjoint_left.mp hse.1 (Or.inr hx) (subset_closure (hr trivial))
  have hpcd : p ∈ c ∪ d := hcd.symm ▸ mem_insert p b
  rcases hpcd with hpc | hpd
  · exact contra hcn hdn hcd hsep hpc
  · exact contra hdn hcn ((union_comm d c).trans hcd) ⟨hsep.2, hsep.1⟩ hpd

/-- A biconnected space without a dispersion point has no cut points. -/
theorem isPreconnected_compl_singleton_of_biconnected_not_dispersion [BiconnectedSpace X]
    (hnd : ¬HasDispersionPoint X) (p : X) : IsPreconnected ({p}ᶜ : Set X) := by
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  by_contra hn
  obtain ⟨a, b, han, hbn, hab, hsep⟩ := exists_separatedPair hn
  have hnot_td : ¬IsTotallyDisconnected ({p}ᶜ : Set X) := fun htd ↦
    hnd ⟨p, htd⟩
  rw [IsTotallyDisconnected] at hnot_td
  push Not at hnot_td
  obtain ⟨C, hCp, hCc, hCn⟩ := hnot_td
  have hpa : p ∉ a := fun h ↦ by
    have : p ∈ ({p}ᶜ : Set X) := hab ▸ Or.inl h
    exact this rfl
  have hpb : p ∉ b := fun h ↦ by
    have : p ∈ ({p}ᶜ : Set X) := hab ▸ Or.inr h
    exact this rfl
  have hdis_ab : Disjoint a b := hsep.1.mono_right subset_closure
  rcases subset_left_or_right_of_separatedPair hCc (hab.symm ▸ hCp) hsep with hCa | hCb
  · have hpc : IsPreconnected (insert p b) := isPreconnected_insert_of_separatedPair hab hsep
    have hdisj : Disjoint C (insert p b) := by
      refine disjoint_insert_right.mpr ⟨fun h ↦ hCp h rfl, hdis_ab.mono_left hCa⟩
    obtain ⟨y, hyb⟩ := hbn
    have hpn : ¬(insert p b).Subsingleton := fun hs ↦
      hpb (hs (mem_insert p b) (mem_insert_of_mem p hyb) ▸ hyb)
    exact (BiconnectedSpace.subsingleton_or_subsingleton hCc hpc hdisj).elim
      hCn.not_subsingleton hpn
  · have hpc : IsPreconnected (insert p a) :=
      isPreconnected_insert_of_separatedPair ((union_comm b a).trans hab) ⟨hsep.2, hsep.1⟩
    have hdisj : Disjoint C (insert p a) := by
      refine disjoint_insert_right.mpr ⟨fun h ↦ hCp h rfl, hdis_ab.symm.mono_left hCb⟩
    obtain ⟨x, hxa⟩ := han
    have hpn : ¬(insert p a).Subsingleton := fun hs ↦
      hpa (hs (mem_insert p a) (mem_insert_of_mem p hxa) ▸ hxa)
    exact (BiconnectedSpace.subsingleton_or_subsingleton hCc hpc hdisj).elim
      hCn.not_subsingleton hpn

/-- Removing a single point from an infinite biconnected space without a dispersion point
still leaves a space with no dispersion point. -/
theorem not_hasDispersionPoint_compl_singleton_of_biconnected_not_dispersion [BiconnectedSpace X]
    [Infinite X] (hnd : ¬HasDispersionPoint X) (p : X) :
    ¬HasDispersionPoint ({p}ᶜ : Set X) := by
  intro hd
  obtain ⟨⟨q, hqp⟩, hqtd⟩ := hd.exists_point
  have hD_td : IsTotallyDisconnected ({p, q}ᶜ : Set X) := by
    intro s hs hsc x hx y hy
    let t : Set ({p}ᶜ : Set X) := Subtype.val ⁻¹' s
    have hts : t ⊆ ({⟨q, hqp⟩}ᶜ : Set ({p}ᶜ : Set X)) := by
      intro z hz hzq
      have hze : z.val = q := congrArg Subtype.val hzq
      exact hs hz (Or.inr hze)
    have htc : IsPreconnected t := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      have himg : Subtype.val '' t = s := by
        apply image_preimage_eq_of_subset
        intro z hz
        exact ⟨⟨z, fun hzp ↦ hs hz (Or.inl hzp)⟩, rfl⟩
      rwa [himg]
    have hxp : x ∈ ({p}ᶜ : Set X) := fun h ↦ hs hx (Or.inl h)
    have hyp : y ∈ ({p}ᶜ : Set X) := fun h ↦ hs hy (Or.inl h)
    exact congrArg Subtype.val (hqtd t hts htc (x := ⟨x, hxp⟩) hx (y := ⟨y, hyp⟩) hy)
  have hD_inf : ({p, q}ᶜ : Set X).Infinite := ((Set.finite_singleton q).insert p).infinite_compl
  have hD_nontriv : ({p, q}ᶜ : Set X).Nontrivial := hD_inf.nontrivial
  have hD_not_conn : ¬IsPreconnected ({p, q}ᶜ : Set X) := fun hconn ↦
    let ⟨a, ha, b, hb, hab⟩ := hD_nontriv
    hab (hD_td _ subset_rfl hconn ha hb)
  obtain ⟨a, b, han, hbn, hab, hsep⟩ := exists_separatedPair hD_not_conn
  have hdis_ab : Disjoint a b := hsep.1.mono_right subset_closure
  have ha_sub : a ⊆ {p, q}ᶜ := hab ▸ subset_union_left
  have hb_sub : b ⊆ {p, q}ᶜ := hab ▸ subset_union_right
  -- `insert p a` is preconnected inside the connected space `{q}ᶜ`.
  have hq_conn : IsPreconnected ({q}ᶜ : Set X) :=
    isPreconnected_compl_singleton_of_biconnected_not_dispersion hnd q
  have hp_conn : IsPreconnected ({p}ᶜ : Set X) :=
    isPreconnected_compl_singleton_of_biconnected_not_dispersion hnd p
  have hpa_conn : IsPreconnected (insert p a) := by
    let : PreconnectedSpace ({q}ᶜ : Set X) := isPreconnected_iff_preconnectedSpace.mp hq_conn
    have hpq : p ∈ ({q}ᶜ : Set X) := fun h ↦ hqp h.symm
    let a' : Set ({q}ᶜ : Set X) := Subtype.val ⁻¹' a
    let b' : Set ({q}ᶜ : Set X) := Subtype.val ⁻¹' b
    have hcov' : b' ∪ a' = ({⟨p, hpq⟩}ᶜ : Set ({q}ᶜ : Set X)) := by
      ext ⟨z, hzq⟩
      simp only [mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, Subtype.mk.injEq,
        a', b']
      constructor
      · rintro (hzb | hza) hzp
        · exact hb_sub hzb (Or.inl hzp)
        · exact ha_sub hza (Or.inl hzp)
      · intro hzp
        have hzD : z ∈ ({p, q}ᶜ : Set X) := by
          rintro (rfl | rfl)
          · exact hzp rfl
          · exact hzq rfl
        exact (hab.symm ▸ hzD).symm
    have hsep' : SeparatedPair b' a' := by
      constructor
      · refine Set.disjoint_left.mpr fun z hzb hza ↦
          Set.disjoint_left.mp hsep.2 hzb ?_
        have := IsInducing.subtypeVal.closure_eq_preimage_closure_image a'
        rw [this] at hza
        exact closure_mono (image_preimage_subset _ _) hza
      · refine Set.disjoint_left.mpr fun z hza hzb ↦
          Set.disjoint_left.mp hsep.1 hza ?_
        have := IsInducing.subtypeVal.closure_eq_preimage_closure_image b'
        rw [this] at hzb
        exact closure_mono (image_preimage_subset _ _) hzb
    have hconn' := isPreconnected_insert_of_separatedPair hcov' hsep'
    have himg : Subtype.val '' insert (⟨p, hpq⟩ : ({q}ᶜ : Set X)) a' = insert p a := by
      ext z
      simp only [mem_image, mem_insert_iff, mem_preimage, a']
      constructor
      · rintro ⟨w, hw | hwa, rfl⟩
        · exact Or.inl (congrArg Subtype.val hw)
        · exact Or.inr hwa
      · rintro (hzp | hza)
        · exact ⟨⟨p, hpq⟩, Or.inl rfl, hzp.symm⟩
        · exact ⟨⟨z, fun h ↦ ha_sub hza (Or.inr h)⟩, Or.inr hza, rfl⟩
    rw [← himg]
    exact hconn'.image Subtype.val continuous_subtype_val.continuousOn
  -- Symmetrically, `insert q b` is preconnected inside `{p}ᶜ`.
  have hqb_conn : IsPreconnected (insert q b) := by
    let : PreconnectedSpace ({p}ᶜ : Set X) := isPreconnected_iff_preconnectedSpace.mp hp_conn
    let a' : Set ({p}ᶜ : Set X) := Subtype.val ⁻¹' a
    let b' : Set ({p}ᶜ : Set X) := Subtype.val ⁻¹' b
    have hcov' : a' ∪ b' = ({⟨q, hqp⟩}ᶜ : Set ({p}ᶜ : Set X)) := by
      ext ⟨z, hzp⟩
      simp only [mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, Subtype.mk.injEq,
        a', b']
      constructor
      · rintro (hza | hzb) hzq
        · exact ha_sub hza (Or.inr hzq)
        · exact hb_sub hzb (Or.inr hzq)
      · intro hzq
        have hzD : z ∈ ({p, q}ᶜ : Set X) := by
          rintro (rfl | rfl)
          · exact hzp rfl
          · exact hzq rfl
        have hzab : z ∈ a ∪ b := hab.symm ▸ hzD
        exact hzab
    have hsep' : SeparatedPair a' b' := by
      constructor
      · refine Set.disjoint_left.mpr fun z hza hzb ↦
          Set.disjoint_left.mp hsep.1 hza ?_
        have := IsInducing.subtypeVal.closure_eq_preimage_closure_image b'
        rw [this] at hzb
        exact closure_mono (image_preimage_subset _ _) hzb
      · refine Set.disjoint_left.mpr fun z hzb hza ↦
          Set.disjoint_left.mp hsep.2 hzb ?_
        have := IsInducing.subtypeVal.closure_eq_preimage_closure_image a'
        rw [this] at hza
        exact closure_mono (image_preimage_subset _ _) hza
    have hconn' := isPreconnected_insert_of_separatedPair hcov' hsep'
    have himg : Subtype.val '' insert (⟨q, hqp⟩ : ({p}ᶜ : Set X)) b' = insert q b := by
      ext z
      simp only [mem_image, mem_insert_iff, mem_preimage, b']
      constructor
      · rintro ⟨w, hw | hwb, rfl⟩
        · exact Or.inl (congrArg Subtype.val hw)
        · exact Or.inr hwb
      · rintro (hzq | hzb)
        · exact ⟨⟨q, hqp⟩, Or.inl rfl, hzq.symm⟩
        · exact ⟨⟨z, fun h ↦ hb_sub hzb (Or.inl h)⟩, Or.inr hzb, rfl⟩
    rw [← himg]
    exact hconn'.image Subtype.val continuous_subtype_val.continuousOn
  have hdisj : Disjoint (insert p a) (insert q b) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, ?_, hdis_ab⟩
    · rintro (hpq | hpb)
      · exact hqp hpq.symm
      · exact hb_sub hpb (Or.inl rfl)
    · exact fun hqa ↦ ha_sub hqa (Or.inr rfl)
  obtain ⟨x, hxa⟩ := han
  obtain ⟨y, hyb⟩ := hbn
  have hpa_n : ¬(insert p a).Subsingleton := fun hs ↦
    ha_sub hxa (Or.inl (hs (mem_insert_of_mem p hxa) (mem_insert p a)))
  have hqb_n : ¬(insert q b).Subsingleton := fun hs ↦
    hb_sub hyb (Or.inr (hs (mem_insert_of_mem q hyb) (mem_insert q b)))
  exact (BiconnectedSpace.subsingleton_or_subsingleton hpa_conn hqb_conn hdisj).elim hpa_n hqb_n

/-- **Miller's Theorem 4 (1932):** Removing any finite subset from an infinite biconnected
space without a dispersion point leaves a connected space without a dispersion point. -/
theorem isPreconnected_and_not_hasDispersionPoint_compl_finite [BiconnectedSpace X] [Infinite X]
    (hnd : ¬HasDispersionPoint X) {F : Set X} (hF : F.Finite) :
    IsPreconnected Fᶜ ∧ ¬HasDispersionPoint (Fᶜ : Set X) := by
  refine Set.Finite.induction_on F hF ?_ ?_
  · have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
    refine ⟨by simpa using isPreconnected_univ, fun hd ↦ hnd ?_⟩
    exact hasDispersionPoint_of_homeomorph
      ((Homeomorph.setCongr (by simp : (∅ : Set X)ᶜ = Set.univ)).trans
        (Homeomorph.Set.univ X)) hd
  · intro p s hps hs ih
    obtain ⟨hs_conn, hs_nd⟩ := ih
    let : BiconnectedSpace (sᶜ : Set X) := biconnectedSpace_of_isPreconnected hs_conn
    let : Infinite (sᶜ : Set X) := hs.infinite_compl.to_subtype
    have hsub_conn : IsPreconnected (({⟨p, hps⟩}ᶜ : Set (sᶜ : Set X))) :=
      isPreconnected_compl_singleton_of_biconnected_not_dispersion hs_nd ⟨p, hps⟩
    have hsub_nd : ¬HasDispersionPoint (({⟨p, hps⟩}ᶜ : Set (sᶜ : Set X))) :=
      not_hasDispersionPoint_compl_singleton_of_biconnected_not_dispersion hs_nd ⟨p, hps⟩
    have himg : Subtype.val '' ({⟨p, hps⟩}ᶜ : Set (sᶜ : Set X)) = (insert p s)ᶜ := by
      ext x
      simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff, not_or]
      constructor
      · rintro ⟨⟨y, hys⟩, hyp, rfl⟩
        exact ⟨fun h ↦ hyp (Subtype.ext h), hys⟩
      · rintro ⟨hxp, hxs⟩
        exact ⟨⟨x, hxs⟩, fun h ↦ hxp (congrArg Subtype.val h), rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← himg]
      exact hsub_conn.image Subtype.val continuous_subtype_val.continuousOn
    · intro hd
      let e : ({⟨p, hps⟩}ᶜ : Set (sᶜ : Set X)) ≃ₜ ((insert p s)ᶜ : Set X) :=
        { toFun := fun z ↦ ⟨z.val.val, by
            rintro (hzp | h)
            · exact z.property (Subtype.ext hzp)
            · exact z.val.property h⟩
          invFun := fun z ↦ ⟨⟨z.val, fun h ↦ z.property (Or.inr h)⟩,
            fun h ↦ z.property (Or.inl (congrArg Subtype.val h))⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact hsub_nd (hasDispersionPoint_of_homeomorph e.symm hd)

/-- Every nontrivial connected T₁ space is infinite. -/
theorem infinite_of_t1_nontrivial_preconnected [T1Space X] [Nontrivial X]
    [PreconnectedSpace X] : Infinite X := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have : DiscreteTopology X := Finite.instDiscreteTopology
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hall : ({x} : Set X) = Set.univ := (isClopen_discrete {x}).eq_univ ⟨x, rfl⟩
  have hyx : y ∈ ({x} : Set X) := hall ▸ mem_univ y
  exact hxy hyx.symm

/-- In a nontrivial T₁ biconnected space without a dispersion point, the complement of
every finite set is connected. -/
theorem isPreconnected_compl_finite_of_t1_nontrivial_biconnected_not_dispersion
    [T1Space X] [Nontrivial X] [BiconnectedSpace X] (hnd : ¬HasDispersionPoint X)
    {F : Set X} (hF : F.Finite) : IsPreconnected Fᶜ := by
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  have : Infinite X := infinite_of_t1_nontrivial_preconnected
  exact (isPreconnected_and_not_hasDispersionPoint_compl_finite hnd hF).1

end FiniteRemoval

section PolishCountableSeparators

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A closed separator of `X` is a closed set whose complement is the union of two
disjoint nonempty open sets. -/
def ClosedSeparator (S : Set X) : Prop :=
  IsClosed S ∧ ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    U.Nonempty ∧ V.Nonempty ∧ U ∪ V = Sᶜ

/-- In a completely normal space, any subset meeting every closed separator is
preconnected. -/
theorem isPreconnected_of_forall_closedSeparator_inter_nonempty [CompletelyNormalSpace X]
    {A : Set X} (hA : ∀ S : Set X, ClosedSeparator S → (A ∩ S).Nonempty) :
    IsPreconnected A := by
  by_contra hn
  obtain ⟨a, b, han, hbn, hab, hsep⟩ := exists_separatedPair hn
  have hdisj_nhds : Disjoint (𝓝ˢ a) (𝓝ˢ b) :=
    completely_normal hsep.2.symm hsep.1
  obtain ⟨U, hUa, V, hVb, hUV⟩ := Filter.disjoint_iff.mp hdisj_nhds
  obtain ⟨U₀, hU₀_open, haU₀, hU₀U⟩ := mem_nhdsSet_iff_exists.mp hUa
  obtain ⟨V₀, hV₀_open, hbV₀, hV₀V⟩ := mem_nhdsSet_iff_exists.mp hVb
  have hdisj₀ : Disjoint U₀ V₀ := hUV.mono hU₀U hV₀V
  let S : Set X := (U₀ ∪ V₀)ᶜ
  have hS : ClosedSeparator S := by
    refine ⟨(hU₀_open.union hV₀_open).isClosed_compl, U₀, V₀, hU₀_open, hV₀_open, hdisj₀,
      han.mono haU₀, hbn.mono hbV₀, (compl_compl (U₀ ∪ V₀)).symm⟩
  obtain ⟨x, hxA, hxS⟩ := hA S hS
  have hxab : x ∈ a ∪ b := hab.symm ▸ hxA
  exact hxS (hxab.elim (fun h ↦ Or.inl (haU₀ h)) (fun h ↦ Or.inr (hbV₀ h)))

/-- In a second-countable space, there are at most continuum many closed sets. -/
private theorem mk_closed_le_continuum [SecondCountableTopology X] :
    #{S : Set X // IsClosed S} ≤ continuum.{u} := by
  obtain ⟨b, hbc, _, hb⟩ := TopologicalSpace.exists_countable_basis X
  let : Countable b := hbc.to_subtype
  let f : {S : Set X // IsClosed S} → Set b := fun S ↦ {U | (U : Set X) ⊆ S.valᶜ}
  have hf : Function.Injective f := by
    intro S T hST
    apply Subtype.ext
    rw [← compl_inj_iff]
    have hSopen : IsOpen S.valᶜ := S.property.isOpen_compl
    have hTopen : IsOpen T.valᶜ := T.property.isOpen_compl
    ext x
    constructor
    · intro hx
      obtain ⟨U, hUb, hxU, hUS⟩ := hb.exists_subset_of_mem_open hx hSopen
      have hUT : (⟨U, hUb⟩ : b) ∈ f T := hST ▸ hUS
      exact hUT hxU
    · intro hx
      obtain ⟨U, hUb, hxU, hUT⟩ := hb.exists_subset_of_mem_open hx hTopen
      have hUS : (⟨U, hUb⟩ : b) ∈ f S := hST.symm ▸ hUT
      exact hUS hxU
  calc
    #{S : Set X // IsClosed S} ≤ #(Set b) := Cardinal.mk_le_of_injective hf
    _ = 2 ^ #b := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
    _ = continuum.{u} := Cardinal.two_power_aleph0

/-- Every uncountable closed subset of a Polish space has cardinality at least continuum. -/
private theorem continuum_le_mk_of_isClosed_not_countable [PolishSpace X] {S : Set X}
    (hS : IsClosed S) (hunc : ¬S.Countable) : continuum.{u} ≤ #S := by
  obtain ⟨f, hfS, -, hfinj⟩ := hS.exists_nat_bool_injection_of_not_countable hunc
  let g : ULift.{u} (ℕ → Bool) → S := fun x ↦ ⟨f x.down, hfS (mem_range_self _)⟩
  have hginj : Function.Injective g := fun x y h ↦
    ULift.ext (hfinj (congrArg Subtype.val h))
  have hcard : #(ULift.{u} (ℕ → Bool)) = continuum.{u} := by
    rw [Cardinal.mk_uLift]
    have hnb : #(ℕ → Bool) = continuum.{0} := by
      simp [Cardinal.mk_pi, Cardinal.two_power_aleph0]
    rw [hnb, Cardinal.lift_continuum]
  rw [← hcard]
  exact Cardinal.mk_le_of_injective hginj

omit [TopologicalSpace X] in
/-- Given disjoint countable seed sets `A₀, B₀` and a family of at most continuum many
sets each of size at least continuum, we can extend `A₀, B₀` to disjoint sets `A, B`
both meeting every set in the family. -/
private theorem exists_disjoint_transversals_of_continuum_family
    {A₀ B₀ : Set X} (hdisj₀ : Disjoint A₀ B₀) (hA₀ : A₀.Countable) (hB₀ : B₀.Countable)
    {𝒢 : Set (Set X)} (h𝒢card : #𝒢 ≤ continuum.{u})
    (h𝒢size : ∀ S ∈ 𝒢, continuum.{u} ≤ #S) :
    ∃ A B : Set X, A₀ ⊆ A ∧ B₀ ⊆ B ∧ Disjoint A B ∧
      ∀ S ∈ 𝒢, (A ∩ S).Nonempty ∧ (B ∩ S).Nonempty := by
  rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢ne
  · exact ⟨A₀, B₀, subset_rfl, subset_rfl, hdisj₀, fun _ h ↦ h.elim⟩
  let Idx : Type u := (continuum.{u}).ord.ToType
  have hIdx_card : #Idx = continuum.{u} := Cardinal.mk_ord_toType _
  have hIdx_init : ∀ a : Idx, #(Iio a) < continuum.{u} := fun a ↦ by
    have h : Cardinal.ord #Idx = typeLT Idx := by
      rw [hIdx_card, Ordinal.type_toType]
    simpa only [hIdx_card] using Cardinal.mk_Iio_lt a h
  have : Nonempty 𝒢 := h𝒢ne.to_subtype
  obtain ⟨f⟩ := (Cardinal.le_def 𝒢 Idx).mp (h𝒢card.trans_eq hIdx_card.symm)
  obtain ⟨e, he_inv⟩ := f.injective.hasLeftInverse
  have he : Function.Surjective e := he_inv.surjective
  let C : Idx → Set X := fun a ↦ (e a).val
  have hC : ∀ a : Idx, continuum.{u} ≤ #(C a) := fun a ↦ h𝒢size _ (e a).property
  have hseed : #(A₀ ∪ B₀ : Set X) < continuum.{u} :=
    ((hA₀.union hB₀).le_aleph0).trans_lt Cardinal.aleph0_lt_continuum
  have step : ∀ (a : Idx) (old : ∀ b, b < a → X × X),
      ∃ p : X × X, p.1 ∈ C a ∧ p.2 ∈ C a ∧ p.1 ≠ p.2 ∧
        p.1 ∉ A₀ ∪ B₀ ∧ p.2 ∉ A₀ ∪ B₀ ∧
        ∀ b (hb : b < a), p.1 ≠ (old b hb).1 ∧ p.1 ≠ (old b hb).2 ∧
          p.2 ≠ (old b hb).1 ∧ p.2 ≠ (old b hb).2 := by
    intro a old
    let M : Set X := (A₀ ∪ B₀) ∪
      (range (fun b : Iio a ↦ (old b b.property).1) ∪
        range (fun b : Iio a ↦ (old b b.property).2))
    have hM : #M < continuum.{u} := by
      refine (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le hseed ?_)
      exact (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt Cardinal.aleph0_lt_continuum.le
          (Cardinal.mk_range_le.trans_lt (hIdx_init a))
          (Cardinal.mk_range_le.trans_lt (hIdx_init a)))
    have hex {N : Set X} (hN : #N < continuum.{u}) : ∃ x ∈ C a, x ∉ N := by
      by_contra hn
      have hsub : C a ⊆ N := fun x hx ↦ by
        by_contra hxn
        exact hn ⟨x, hx, hxn⟩
      exact hN.not_ge ((hC a).trans (Cardinal.mk_le_mk_of_subset hsub))
    obtain ⟨x, hxC, hxM⟩ := hex hM
    have hM' : #(insert x M : Set X) < continuum.{u} :=
      Cardinal.mk_insert_le.trans_lt
        (Cardinal.add_one_lt_of_lt Cardinal.aleph0_lt_continuum.le hM)
    obtain ⟨y, hyC, hyM⟩ := hex hM'
    refine ⟨(x, y), hxC, hyC, fun hxy ↦ hyM (Or.inl hxy.symm),
      fun h ↦ hxM (Or.inl h), fun h ↦ hyM (Or.inr (Or.inl h)), fun b hb ↦ ?_⟩
    exact ⟨fun h ↦ hxM (Or.inr (Or.inl ⟨⟨b, hb⟩, h.symm⟩)),
      fun h ↦ hxM (Or.inr (Or.inr ⟨⟨b, hb⟩, h.symm⟩)),
      fun h ↦ hyM (Or.inr (Or.inr (Or.inl ⟨⟨b, hb⟩, h.symm⟩))),
      fun h ↦ hyM (Or.inr (Or.inr (Or.inr ⟨⟨b, hb⟩, h.symm⟩)))⟩
  let q : Idx → X × X := wellFounded_lt.fix fun a old ↦ (step a old).choose
  have hq : ∀ a : Idx, (q a).1 ∈ C a ∧ (q a).2 ∈ C a ∧ (q a).1 ≠ (q a).2 ∧
      (q a).1 ∉ A₀ ∪ B₀ ∧ (q a).2 ∉ A₀ ∪ B₀ ∧
      ∀ b < a, (q a).1 ≠ (q b).1 ∧ (q a).1 ≠ (q b).2 ∧
        (q a).2 ≠ (q b).1 ∧ (q a).2 ≠ (q b).2 := fun a ↦ by
    have hfix : q a = (step a (fun b _ ↦ q b)).choose := by
      dsimp only [q]
      rw [WellFounded.fix_eq]
    rw [hfix]
    exact (step a (fun b _ ↦ q b)).choose_spec
  let A : Set X := A₀ ∪ range (fun a ↦ (q a).1)
  let B : Set X := B₀ ∪ range (fun a ↦ (q a).2)
  refine ⟨A, B, subset_union_left, subset_union_left, ?_, ?_⟩
  · refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hdisj₀, ?_⟩,
      disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · refine Set.disjoint_left.mpr fun x hxA₀ ⟨a, ha⟩ ↦ ?_
      dsimp only at ha
      rw [← ha] at hxA₀
      exact (hq a).2.2.2.2.1 (Or.inl hxA₀)
    · refine Set.disjoint_left.mpr fun x ⟨a, ha⟩ hxB₀ ↦ ?_
      dsimp only at ha
      rw [← ha] at hxB₀
      exact (hq a).2.2.2.1 (Or.inr hxB₀)
    · refine Set.disjoint_left.mpr fun x ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
      rcases lt_trichotomy a b with h | rfl | h
      · exact ((hq b).2.2.2.2.2 a h).2.2.1 (hb.trans ha.symm)
      · exact (hq a).2.2.1 (ha.trans hb.symm)
      · exact ((hq a).2.2.2.2.2 b h).2.1 (ha.trans hb.symm)
  · intro S hS
    obtain ⟨a, ha⟩ := he ⟨S, hS⟩
    have hCa : C a = S := congrArg Subtype.val ha
    exact ⟨⟨(q a).1, Or.inr ⟨a, rfl⟩, hCa ▸ (hq a).1⟩,
      ⟨(q a).2, Or.inr ⟨a, rfl⟩, hCa ▸ (hq a).2.1⟩⟩

omit [TopologicalSpace X] in
/-- Given a countable family of infinite sets in an infinite type, there exist disjoint
countable nondegenerate sets `A₀, B₀` both meeting every member of the family. -/
private theorem exists_disjoint_countable_transversals_of_countable_infinite
    [Infinite X] {ℱ : Set (Set X)} (hℱ : ℱ.Countable) (hinf : ∀ S ∈ ℱ, S.Infinite) :
    ∃ A₀ B₀ : Set X, Disjoint A₀ B₀ ∧ A₀.Countable ∧ B₀.Countable ∧
      ¬A₀.Subsingleton ∧ ¬B₀.Subsingleton ∧
      ∀ S ∈ ℱ, (A₀ ∩ S).Nonempty ∧ (B₀ ∩ S).Nonempty := by
  classical
  -- Start with four distinct points in `X` so both sets are nondegenerate.
  obtain ⟨x₁, x₂, hx₁₂⟩ := exists_pair_ne X
  have hpair_fin : ({x₁, x₂} : Set X).Finite := (Set.finite_singleton x₂).insert x₁
  obtain ⟨y₁, hy₁⟩ := hpair_fin.infinite_compl.nonempty
  obtain ⟨y₂, hy₂⟩ := (hpair_fin.insert y₁).infinite_compl.nonempty
  let baseA : Set X := {x₁, x₂}
  let baseB : Set X := {y₁, y₂}
  have hbaseA_fin : baseA.Finite := hpair_fin
  have hbaseB_fin : baseB.Finite := (Set.finite_singleton y₂).insert y₁
  have hbase_disj : Disjoint baseA baseB := by
    refine Set.disjoint_left.mpr fun z hza hzb ↦ ?_
    rcases hzb with rfl | rfl
    · exact hy₁ hza
    · exact hy₂ (Or.inr hza)
  have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hy₂ (Or.inl h.symm)
  have hbaseA_ns : ¬baseA.Subsingleton := fun hs ↦
    hx₁₂ (hs (Or.inl rfl) (Or.inr rfl))
  have hbaseB_ns : ¬baseB.Subsingleton := fun hs ↦
    hy₁₂ (hs (Or.inl rfl) (Or.inr rfl))
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱne
  · exact ⟨baseA, baseB, hbase_disj, hbaseA_fin.countable,
      hbaseB_fin.countable, hbaseA_ns, hbaseB_ns, fun _ h ↦ h.elim⟩
  obtain ⟨e, he⟩ := hℱ.exists_eq_range hℱne
  have he_inf : ∀ n : ℕ, (e n).Infinite := fun n ↦ hinf (e n) (he ▸ mem_range_self n)
  let base : Set X := baseA ∪ baseB
  have hbase_fin : base.Finite := hbaseA_fin.union hbaseB_fin
  let pick : ℕ → List (X × X) := Nat.rec [] fun n prev ↦
    let used : Set X := base ∪ {z | ∃ p ∈ prev, z = p.1 ∨ z = p.2}
    have hused_fin : used.Finite := by
      refine hbase_fin.union ?_
      have hsub : {z : X | ∃ p ∈ prev, z = p.1 ∨ z = p.2} ⊆
          ((prev.map Prod.fst).toFinset : Set X) ∪ ((prev.map Prod.snd).toFinset : Set X) := by
        rintro z ⟨p, hp, rfl | rfl⟩
        · exact Or.inl (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
        · exact Or.inr (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      exact ((Finset.finite_toSet _).union (Finset.finite_toSet _)).subset hsub
    let a : X := ((he_inf n).sdiff hused_fin).nonempty.some
    let b : X := ((he_inf n).sdiff (hused_fin.insert a)).nonempty.some
    (a, b) :: prev
  have hpick_spec : ∀ n : ℕ,
      (∀ p ∈ pick n, p.1 ≠ p.2 ∧ p.1 ∉ base ∧ p.2 ∉ base) ∧
      (∀ p ∈ pick n, ∀ q ∈ pick n, p.1 ≠ q.2) ∧
      (∀ k < n, ∃ p ∈ pick n, p.1 ∈ e k ∧ p.2 ∈ e k) := by
    intro n
    induction n with
    | zero =>
      simp [pick]
    | succ n ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      let prev := pick n
      let used : Set X := base ∪ {z | ∃ p ∈ prev, z = p.1 ∨ z = p.2}
      have hused_fin : used.Finite := by
        refine hbase_fin.union ?_
        have hsub : {z : X | ∃ p ∈ prev, z = p.1 ∨ z = p.2} ⊆
            ((prev.map Prod.fst).toFinset : Set X) ∪ ((prev.map Prod.snd).toFinset : Set X) := by
          rintro z ⟨p, hp, rfl | rfl⟩
          · exact Or.inl
              (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
          · exact Or.inr
              (Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
        exact ((Finset.finite_toSet _).union (Finset.finite_toSet _)).subset hsub
      let a : X := ((he_inf n).sdiff hused_fin).nonempty.some
      let b : X := ((he_inf n).sdiff (hused_fin.insert a)).nonempty.some
      have ha_mem : a ∈ e n \ used := ((he_inf n).sdiff hused_fin).nonempty.some_mem
      have hb_mem : b ∈ e n \ insert a used :=
        ((he_inf n).sdiff (hused_fin.insert a)).nonempty.some_mem
      have hab_ne : a ≠ b := fun h ↦ hb_mem.2 (Or.inl h.symm)
      have ha_base : a ∉ base := fun h ↦ ha_mem.2 (Or.inl h)
      have hb_base : b ∉ base := fun h ↦ hb_mem.2 (Or.inr (Or.inl h))
      have ha_prev : ∀ q ∈ prev, a ≠ q.2 := fun q hq h ↦
        ha_mem.2 (Or.inr ⟨q, hq, Or.inr h⟩)
      have hb_prev : ∀ p ∈ prev, p.1 ≠ b := fun p hp h ↦
        hb_mem.2 (Or.inr (Or.inr ⟨p, hp, Or.inl h.symm⟩))
      change (∀ p ∈ (a, b) :: prev, p.1 ≠ p.2 ∧ p.1 ∉ base ∧ p.2 ∉ base) ∧
        (∀ p ∈ (a, b) :: prev, ∀ q ∈ (a, b) :: prev, p.1 ≠ q.2) ∧
        (∀ k < n + 1, ∃ p ∈ (a, b) :: prev, p.1 ∈ e k ∧ p.2 ∈ e k)
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hab_ne, ha_base, hb_base⟩
        · exact ih1 p hp'
      · intro p hp q hq
        rcases List.mem_cons.mp hp with rfl | hp' <;>
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hab_ne
        · exact ha_prev q hq'
        · exact hb_prev p hp'
        · exact ih2 p hp' q hq'
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · obtain ⟨p, hp, h1, h2⟩ := ih3 k hlt
          exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
        · exact ⟨(a, b), List.mem_cons_self, ha_mem.1, hb_mem.1⟩
  have hpick_mono : ∀ {m n : ℕ}, m ≤ n → ∀ p ∈ pick m, p ∈ pick n := by
    intro m n hmn p hp
    induction hmn with
    | refl => exact hp
    | step _ ih => exact List.mem_cons_of_mem _ ih
  let A₀ : Set X := baseA ∪ ⋃ n : ℕ, {x | ∃ p ∈ pick n, x = p.1}
  let B₀ : Set X := baseB ∪ ⋃ n : ℕ, {x | ∃ p ∈ pick n, x = p.2}
  refine ⟨A₀, B₀, ?_, ?_, ?_, fun hs ↦ hbaseA_ns (hs.anti subset_union_left),
    fun hs ↦ hbaseB_ns (hs.anti subset_union_left), ?_⟩
  · refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hbase_disj, ?_⟩,
      disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · refine Set.disjoint_left.mpr fun x hxa hxB ↦ ?_
      obtain ⟨n, p, hp, rfl⟩ := by simpa only [mem_iUnion, mem_ofPred_eq] using hxB
      exact (hpick_spec n).1 p hp |>.2.2 (Or.inl hxa)
    · refine Set.disjoint_left.mpr fun x hxA hxb ↦ ?_
      obtain ⟨n, p, hp, rfl⟩ := by simpa only [mem_iUnion, mem_ofPred_eq] using hxA
      exact (hpick_spec n).1 p hp |>.2.1 (Or.inr hxb)
    · refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
      obtain ⟨m, p, hp, rfl⟩ := by simpa only [mem_iUnion, mem_ofPred_eq] using hxA
      obtain ⟨n, q, hq, heq⟩ := by simpa only [mem_iUnion, mem_ofPred_eq] using hxB
      let k := max m n
      exact (hpick_spec k).2.1 p (hpick_mono (le_max_left m n) p hp)
        q (hpick_mono (le_max_right m n) q hq) heq
  · refine hbaseA_fin.countable.union (countable_iUnion fun n ↦ ?_)
    have hsub : {x : X | ∃ p ∈ pick n, x = p.1} ⊆ ((pick n).map Prod.fst).toFinset := by
      rintro x ⟨p, hp, rfl⟩
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    exact (Finset.finite_toSet _).countable.mono hsub
  · refine hbaseB_fin.countable.union (countable_iUnion fun n ↦ ?_)
    have hsub : {x : X | ∃ p ∈ pick n, x = p.2} ⊆ ((pick n).map Prod.snd).toFinset := by
      rintro x ⟨p, hp, rfl⟩
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    exact (Finset.finite_toSet _).countable.mono hsub
  · intro S hS
    rw [he] at hS
    obtain ⟨k, rfl⟩ := hS
    obtain ⟨p, hp, hp1, hp2⟩ := (hpick_spec (k + 1)).2.2 k (Nat.lt_succ_self k)
    refine ⟨⟨p.1, Or.inr (mem_iUnion.mpr ⟨k + 1, p, hp, rfl⟩), hp1⟩,
      ⟨p.2, Or.inr (mem_iUnion.mpr ⟨k + 1, p, hp, rfl⟩), hp2⟩⟩

/-- **ZFC structural obstruction for Polish biconnected spaces without a dispersion point:**
any nontrivial Polish biconnected space without a dispersion point must possess
uncountably many countably infinite closed separators. -/
theorem not_countable_setOf_countable_closedSeparator_of_polishSpace_biconnected_not_dispersion
    [PolishSpace X] [Nontrivial X] [BiconnectedSpace X] (hnd : ¬HasDispersionPoint X) :
    ¬({S : Set X | ClosedSeparator S ∧ S.Countable}).Countable := by
  intro hℱ
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  have : Infinite X := infinite_of_t1_nontrivial_preconnected
  let ℱ : Set (Set X) := {S : Set X | ClosedSeparator S ∧ S.Countable}
  have hℱ_inf : ∀ S ∈ ℱ, S.Infinite := by
    rintro S ⟨⟨_, U, V, hU, hV, hUV, hUne, hVne, hcov⟩, _⟩ hfin
    have hconn : IsPreconnected Sᶜ :=
      isPreconnected_compl_finite_of_t1_nontrivial_biconnected_not_dispersion hnd hfin
    obtain ⟨x, _, hxU, hxV⟩ := hconn U V hU hV (by rw [hcov])
      (hUne.mono fun z hz ↦ ⟨by rw [← hcov]; exact Or.inl hz, hz⟩)
      (hVne.mono fun z hz ↦ ⟨by rw [← hcov]; exact Or.inr hz, hz⟩)
    exact Set.disjoint_left.mp hUV hxU hxV
  obtain ⟨A₀, B₀, hdisj₀, hA₀, hB₀, hA₀ns, hB₀ns, hhit₀⟩ :=
    exists_disjoint_countable_transversals_of_countable_infinite hℱ hℱ_inf
  let 𝒢 : Set (Set X) := {S : Set X | ClosedSeparator S ∧ ¬S.Countable}
  have h𝒢card : #𝒢 ≤ continuum.{u} := by
    let f : 𝒢 → {S : Set X // IsClosed S} := fun S ↦ ⟨S.val, S.property.1.1⟩
    have hf : Function.Injective f := fun S T h ↦
      Subtype.ext (congrArg (Subtype.val : {S : Set X // IsClosed S} → Set X) h)
    exact (Cardinal.mk_le_of_injective hf).trans mk_closed_le_continuum
  have h𝒢size : ∀ S ∈ 𝒢, continuum.{u} ≤ #S := fun S hS ↦
    continuum_le_mk_of_isClosed_not_countable hS.1.1 hS.2
  obtain ⟨A, B, hA₀A, hB₀B, hdisj, hhit₁⟩ :=
    exists_disjoint_transversals_of_continuum_family hdisj₀ hA₀ hB₀ h𝒢card h𝒢size
  have hA_conn : IsPreconnected A := by
    refine isPreconnected_of_forall_closedSeparator_inter_nonempty fun S hS ↦ ?_
    by_cases hSc : S.Countable
    · exact ((hhit₀ S ⟨hS, hSc⟩).1).mono (inter_subset_inter_left S hA₀A)
    · exact (hhit₁ S ⟨hS, hSc⟩).1
  have hB_conn : IsPreconnected B := by
    refine isPreconnected_of_forall_closedSeparator_inter_nonempty fun S hS ↦ ?_
    by_cases hSc : S.Countable
    · exact ((hhit₀ S ⟨hS, hSc⟩).2).mono (inter_subset_inter_left S hB₀B)
    · exact (hhit₁ S ⟨hS, hSc⟩).2
  exact (BiconnectedSpace.subsingleton_or_subsingleton hA_conn hB_conn hdisj).elim
    (fun hs ↦ hA₀ns (hs.anti hA₀A)) (fun hs ↦ hB₀ns (hs.anti hB₀B))

/-- Every nontrivial Polish biconnected space admits a countable closed separator. -/
theorem exists_countable_closedSeparator_of_polishSpace_biconnected
    [PolishSpace X] [Nontrivial X] [BiconnectedSpace X] :
    ∃ S : Set X, ClosedSeparator S ∧ S.Countable := by
  by_cases hnd : HasDispersionPoint X
  · obtain ⟨p, hp⟩ := hnd.exists_point
    have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
    have : Infinite X := infinite_of_t1_nontrivial_preconnected
    have hnot_conn : ¬IsPreconnected ({p}ᶜ : Set X) := fun hc ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := (Set.finite_singleton p).infinite_compl.nontrivial
      exact hab (hp _ subset_rfl hc ha hb)
    obtain ⟨a, b, han, hbn, hab, hsep⟩ := exists_separatedPair hnot_conn
    have hdisj_nhds : Disjoint (𝓝ˢ a) (𝓝ˢ b) :=
      completely_normal hsep.2.symm hsep.1
    obtain ⟨U, hUa, V, hVb, hUV⟩ := Filter.disjoint_iff.mp hdisj_nhds
    obtain ⟨U₀, hU₀_open, haU₀, hU₀U⟩ := mem_nhdsSet_iff_exists.mp hUa
    obtain ⟨V₀, hV₀_open, hbV₀, hV₀V⟩ := mem_nhdsSet_iff_exists.mp hVb
    have hdisj₀ : Disjoint U₀ V₀ := hUV.mono hU₀U hV₀V
    let U₁ := U₀ \ {p}
    let V₁ := V₀ \ {p}
    have hU₁ : IsOpen U₁ := hU₀_open.sdiff isClosed_singleton
    have hV₁ : IsOpen V₁ := hV₀_open.sdiff isClosed_singleton
    have hcov : U₁ ∪ V₁ = ({p} : Set X)ᶜ := by
      ext z
      simp only [mem_union, Set.mem_sdiff, mem_singleton_iff, mem_compl_iff, U₁, V₁]
      constructor
      · rintro (⟨_, hzp⟩ | ⟨_, hzp⟩)
        · exact hzp
        · exact hzp
      · intro hzp
        have hzab : z ∈ a ∪ b := hab.symm ▸ hzp
        exact hzab.imp (fun h ↦ ⟨haU₀ h, hzp⟩) (fun h ↦ ⟨hbV₀ h, hzp⟩)
    refine ⟨{p}, ⟨isClosed_singleton, U₁, V₁, hU₁, hV₁,
      hdisj₀.mono sdiff_subset sdiff_subset, ?_, ?_, hcov⟩, countable_singleton p⟩
    · obtain ⟨x, hxa⟩ := han
      exact ⟨x, haU₀ hxa, fun h ↦ by have : x ∈ ({p}ᶜ : Set X) := hab ▸ Or.inl hxa; exact this h⟩
    · obtain ⟨y, hyb⟩ := hbn
      exact ⟨y, hbV₀ hyb, fun h ↦ by have : y ∈ ({p}ᶜ : Set X) := hab ▸ Or.inr hyb; exact this h⟩
  · have hunc :=
      not_countable_setOf_countable_closedSeparator_of_polishSpace_biconnected_not_dispersion hnd
    by_contra hnone
    push Not at hnone
    have hempty : {S : Set X | ClosedSeparator S ∧ S.Countable} = ∅ := by
      ext S
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact hnone S
    rw [hempty] at hunc
    exact hunc countable_empty

/-- Every nontrivial Polish biconnected space without a dispersion point admits a countably
infinite closed separator. -/
theorem exists_countablyInfinite_closedSeparator_of_polishSpace_biconnected_not_dispersion
    [PolishSpace X] [Nontrivial X] [BiconnectedSpace X] (hnd : ¬HasDispersionPoint X) :
    ∃ S : Set X, ClosedSeparator S ∧ S.Countable ∧ S.Infinite := by
  obtain ⟨S, hS, hSc⟩ := exists_countable_closedSeparator_of_polishSpace_biconnected (X := X)
  refine ⟨S, hS, hSc, ?_⟩
  intro hfin
  obtain ⟨_, U, V, hU, hV, hUV, hUne, hVne, hcov⟩ := hS
  have hconn : IsPreconnected Sᶜ :=
    isPreconnected_compl_finite_of_t1_nontrivial_biconnected_not_dispersion hnd hfin
  obtain ⟨x, _, hxU, hxV⟩ := hconn U V hU hV (by rw [hcov])
    (hUne.mono fun z hz ↦ ⟨by rw [← hcov]; exact Or.inl hz, hz⟩)
    (hVne.mono fun z hz ↦ ⟨by rw [← hcov]; exact Or.inr hz, hz⟩)
  exact Set.disjoint_left.mp hUV hxU hxV

end PolishCountableSeparators

end TopologyByExample
