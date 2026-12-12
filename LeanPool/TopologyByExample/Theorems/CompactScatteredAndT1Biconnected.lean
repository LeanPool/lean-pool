/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Order.Zorn
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# Covering, scattered, and biconnected obstructions

This file proves three ZFC implication theorems used in the 30-property study:

* `TopologyByExample.stronglyConnectedSpace_of_compactSpace_of_scatteredSpace`:
  every compact connected scattered space is strongly connected.
* `TopologyByExample.preirreducibleSpace_of_t1Space_of_locallyConnectedSpace_of_biconnectedSpace`:
  every T₁, locally connected, biconnected space is hyperconnected (`PreirreducibleSpace`).
* `TopologyByExample.compactSpace_of_paracompactSpace_of_scatteredSpace_of_hasDispersionPoint`:
  every paracompact scattered space with a dispersion point is compact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-! ### Compact connected scattered spaces are strongly connected -/

/-- Every compact connected scattered space is strongly connected. -/
theorem stronglyConnectedSpace_of_compactSpace_of_scatteredSpace [CompactSpace X]
    [PreconnectedSpace X] [ScatteredSpace X] : StronglyConnectedSpace X := by
  refine ⟨fun f x₁ x₂ ↦ ?_⟩
  by_contra hne
  wlog hlt : f x₁ < f x₂ generalizing x₁ x₂
  · exact this x₂ x₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  set a : ℝ := f x₁
  set b : ℝ := f x₂
  have hIcc_sub : Icc a b ⊆ range f := by
    have hpc : IsPreconnected (range f) :=
      isPreconnected_univ.image f f.continuous.continuousOn |> fun h ↦ by simpa using h
    exact hpc.Icc_subset ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
  let ℱ : Set (Set X) := {K | IsClosed K ∧ Icc a b ⊆ f '' K}
  have huniv_mem : (univ : Set X) ∈ ℱ := ⟨isClosed_univ, by simpa using hIcc_sub⟩
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊇ ·) c → c.Nonempty →
      ∃ lb ∈ ℱ, ∀ K ∈ c, lb ⊆ K := by
    intro c hc hch hc_ne
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun K hK ↦ (hc hK).1, ?_⟩,
      fun K hK ↦ sInter_subset_of_mem hK⟩
    intro y hy
    have hclosed : ∀ K : c, IsClosed (K.val ∩ f ⁻¹' {y}) := fun K ↦
      (hc K.property).1.inter (isClosed_singleton.preimage f.continuous)
    have hfip : ∀ t : Finset c, (⋂ K ∈ t, K.val ∩ f ⁻¹' {y}).Nonempty := by
      intro t
      rcases t.eq_empty_or_nonempty with rfl | ht_ne
      · obtain ⟨x, hx⟩ := hIcc_sub hy
        exact ⟨x, by simp⟩
      obtain ⟨K₀, hK₀t, hK₀min⟩ :=
        Finset.exists_minimalFor (f := fun K : c ↦ K.val) t ht_ne
      obtain ⟨x, hxK₀, hfx⟩ := (hc K₀.property).2 hy
      refine ⟨x, mem_iInter₂.mpr fun K hKt ↦ ⟨?_, hfx⟩⟩
      by_cases hEq : K = K₀
      · subst hEq; exact hxK₀
      · rcases hch K.property K₀.property (fun h ↦ hEq (Subtype.ext h)) with hsub | hsub
        · exact hsub hxK₀
        · exact (hK₀min hKt hsub) hxK₀
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (ι := Finset c)
      (t := fun t ↦ ⋂ K ∈ t, K.val ∩ f ⁻¹' {y})
      (by
        intro t₁ t₂
        classical
        refine ⟨t₁ ∪ t₂, ?_, ?_⟩
        · intro x hx
          simp only [mem_iInter] at hx ⊢
          intro K hK
          exact hx K (Finset.mem_union_left t₂ hK)
        · intro x hx
          simp only [mem_iInter] at hx ⊢
          intro K hK
          exact hx K (Finset.mem_union_right t₁ hK))
      hfip
      (fun t ↦ (isClosed_biInter fun K _ ↦ hclosed K).isCompact)
      (fun t ↦ isClosed_biInter fun K _ ↦ hclosed K)
    obtain ⟨K₀, hK₀⟩ := hc_ne
    have hmem : ∀ K ∈ c, x ∈ K ∧ f x = y := by
      intro K hK
      have hx' := mem_iInter.mp hx ({⟨K, hK⟩} : Finset c)
      exact mem_iInter₂.mp hx' ⟨K, hK⟩ (Finset.mem_singleton_self _)
    exact ⟨x, mem_sInter.mpr fun K hK ↦ (hmem K hK).1, (hmem K₀ hK₀).2⟩
  obtain ⟨K, -, hKmin⟩ := zorn_superset_nonempty ℱ
    (fun c hc hch hc_ne ↦ hchain c hc (fun A hA B hB hAB ↦ (hch hA hB hAB).symm) hc_ne)
    univ huniv_mem
  have hKℱ : K ∈ ℱ := hKmin.prop
  have hKne : K.Nonempty := by
    obtain ⟨x, hxK, _⟩ := hKℱ.2 (left_mem_Icc.mpr hlt.le)
    exact ⟨x, hxK⟩
  obtain ⟨x₀, hx₀K, U, hUnhds, hUK⟩ := ScatteredSpace.exists_isolated hKne
  obtain ⟨O, hOU, hOo, hx₀O⟩ := mem_nhds_iff.mp hUnhds
  let K' : Set X := K \ {x₀}
  have hK'closed : IsClosed K' := by
    have heq : K' = K ∩ Oᶜ := by
      ext x
      simp only [K', Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
      constructor
      · rintro ⟨hxK, hxne⟩
        exact ⟨hxK, fun hxO ↦ hxne (mem_singleton_iff.mp (hUK ⟨hOU hxO, hxK⟩))⟩
      · rintro ⟨hxK, hxO⟩
        refine ⟨hxK, fun h ↦ hxO (h ▸ hx₀O)⟩
    rw [heq]
    exact hKℱ.1.inter hOo.isClosed_compl
  have hK'sub : K' ⊆ K := sdiff_subset
  have hK'ne : K' ≠ K := fun h ↦ by
    have : x₀ ∈ K' := h ▸ hx₀K
    exact this.2 rfl
  have hnot_mem : K' ∉ ℱ := fun hmem ↦
    hK'ne (subset_antisymm hK'sub (hKmin.2 hmem hK'sub))
  have hnot_Icc : ¬ Icc a b ⊆ f '' K' := fun hsub ↦ hnot_mem ⟨hK'closed, hsub⟩
  rw [not_subset] at hnot_Icc
  obtain ⟨y, hyIcc, hy_not⟩ := hnot_Icc
  have hfy : f x₀ = y := by
    obtain ⟨x, hxK, hfx⟩ := hKℱ.2 hyIcc
    by_cases hx : x = x₀
    · exact hx ▸ hfx
    · exact (hy_not ⟨x, ⟨hxK, hx⟩, hfx⟩).elim
  have hclosed_img : IsClosed (f '' K') :=
    (hK'closed.isCompact.image f.continuous).isClosed
  have hopen_compl : IsOpen ((f '' K')ᶜ) := hclosed_img.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_compl y hy_not
  have h_exists_near : ∃ z ∈ Icc a b, z ≠ y ∧ dist z y < ε := by
    by_cases hya : a < y
    · let δ : ℝ := min (ε / 2) ((y - a) / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hya))
      refine ⟨y - δ, ⟨by linarith [min_le_right (ε / 2) ((y - a) / 2)],
        by linarith [hyIcc.2]⟩, by linarith, ?_⟩
      rw [Real.dist_eq, show y - δ - y = -δ by ring, abs_neg, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · have hya_eq : y = a := le_antisymm (not_lt.mp hya) hyIcc.1
      let δ : ℝ := min (ε / 2) ((b - a) / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt))
      refine ⟨y + δ, ⟨by linarith [hyIcc.1],
        by linarith [min_le_right (ε / 2) ((b - a) / 2), hya_eq]⟩, by linarith, ?_⟩
      rw [Real.dist_eq, show y + δ - y = δ by ring, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨z, hzIcc, hzne, hzdist⟩ := h_exists_near
  have hz_not : z ∉ f '' K' := hball hzdist
  obtain ⟨x, hxK, hfx⟩ := hKℱ.2 hzIcc
  have hxx₀ : x ≠ x₀ := fun h ↦ hzne (by rw [← hfx, h, hfy])
  exact hz_not ⟨x, ⟨hxK, hxx₀⟩, hfx⟩

/-! ### T₁ locally connected biconnected spaces are hyperconnected -/

/-- Every T₁, locally connected, biconnected space is hyperconnected. -/
theorem preirreducibleSpace_of_t1Space_of_locallyConnectedSpace_of_biconnectedSpace [T1Space X]
    [LocallyConnectedSpace X] [BiconnectedSpace X] : PreirreducibleSpace X := by
  have : PreconnectedSpace X := BiconnectedSpace.toPreconnectedSpace
  refine ⟨fun U V hUo hVo hUne hVne ↦ ?_⟩
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty, univ_inter] at hdisj
  rw [univ_inter] at hUne hVne
  obtain ⟨u, huU⟩ := hUne
  obtain ⟨v, hvV⟩ := hVne
  have huv : u ≠ v := fun h ↦ by
    subst h
    have : u ∈ U ∩ V := ⟨huU, hvV⟩
    rw [hdisj] at this
    exact this
  have hno_iso : ∀ x : X, ¬ IsOpen ({x} : Set X) := by
    intro x hx
    have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hx⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exact (singleton_nonempty x).ne_empty hemp
    · have hu_eq : u = x := mem_singleton_iff.mp (huniv ▸ mem_univ u)
      have hv_eq : v = x := mem_singleton_iff.mp (huniv ▸ mem_univ v)
      exact huv (hu_eq.trans hv_eq.symm)
  let U₀ : Set X := connectedComponentIn U u
  let V₀ : Set X := connectedComponentIn V v
  have hU₀o : IsOpen U₀ := hUo.connectedComponentIn
  have hV₀o : IsOpen V₀ := hVo.connectedComponentIn
  have huU₀ : u ∈ U₀ := mem_connectedComponentIn huU
  have hvV₀ : v ∈ V₀ := mem_connectedComponentIn hvV
  have hU₀sub : U₀ ⊆ U := connectedComponentIn_subset U u
  have hV₀sub : V₀ ⊆ V := connectedComponentIn_subset V v
  have hU₀pc : IsPreconnected U₀ := isPreconnected_connectedComponentIn
  have hV₀pc : IsPreconnected V₀ := isPreconnected_connectedComponentIn
  have hU₀V₀ : Disjoint U₀ V₀ := disjoint_iff_inter_eq_empty.mpr <|
    eq_empty_of_subset (inter_subset_inter hU₀sub hV₀sub) hdisj
  have hU₀nontriv : ¬ U₀.Subsingleton := fun hs ↦ by
    have heq : U₀ = {u} :=
      Set.Subset.antisymm (fun x hx ↦ hs hx huU₀) (singleton_subset_iff.mpr huU₀)
    exact hno_iso u (heq ▸ hU₀o)
  have hV₀nontriv : ¬ V₀.Subsingleton := fun hs ↦ by
    have heq : V₀ = {v} :=
      Set.Subset.antisymm (fun x hx ↦ hs hx hvV₀) (singleton_subset_iff.mpr hvV₀)
    exact hno_iso v (heq ▸ hV₀o)
  have hV₀sub_compl : V₀ ⊆ U₀ᶜ := hU₀V₀.subset_compl_left
  let C : Set X := connectedComponentIn (U₀ᶜ) v
  have hvC : v ∈ C := mem_connectedComponentIn (hV₀sub_compl hvV₀)
  have hCsub : C ⊆ U₀ᶜ := connectedComponentIn_subset (U₀ᶜ) v
  have hV₀subC : V₀ ⊆ C :=
    hV₀pc.subset_connectedComponentIn hvV₀ hV₀sub_compl
  have hCpc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCnontriv : ¬ C.Subsingleton := fun hs ↦ hV₀nontriv (hs.anti hV₀subC)
  have hCclosed : IsClosed C := by
    dsimp only [C]
    rw [connectedComponentIn_eq_image (hV₀sub_compl hvV₀)]
    exact hU₀o.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  have hU₀sub_complC : U₀ ⊆ Cᶜ := fun x hx hxC ↦ hCsub hxC hx
  have hcomplC_nontriv : ¬ (Cᶜ : Set X).Subsingleton := fun hs ↦ hU₀nontriv (hs.anti hU₀sub_complC)
  have hcomplC_pc : IsPreconnected (Cᶜ : Set X) := by
    intro G H hGo hHo hsub hGne hHne
    by_contra hGH
    rw [not_nonempty_iff_eq_empty] at hGH
    have hG'o : IsOpen (G ∩ Cᶜ) := hGo.inter hCclosed.isOpen_compl
    have hH'o : IsOpen (H ∩ Cᶜ) := hHo.inter hCclosed.isOpen_compl
    have hU₀_or : U₀ ⊆ G ∨ U₀ ⊆ H := by
      rcases hU₀pc.subset_or_subset hG'o hH'o
        (by
          rw [Set.disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
          rintro x ⟨⟨hxG, hxC⟩, ⟨hxH, -⟩⟩
          have : x ∈ Cᶜ ∩ (G ∩ H) := ⟨hxC, hxG, hxH⟩
          rw [hGH] at this
          exact this)
        (fun x hxU₀ ↦ by
          rcases hsub (hU₀sub_complC hxU₀) with hxG | hxH
          · exact Or.inl ⟨hxG, hU₀sub_complC hxU₀⟩
          · exact Or.inr ⟨hxH, hU₀sub_complC hxU₀⟩) with h1 | h2
      · exact Or.inl (h1.trans inter_subset_left)
      · exact Or.inr (h2.trans inter_subset_left)
    wlog hU₀G : U₀ ⊆ G generalizing G H
    · exact this H G hHo hGo (by rwa [union_comm]) hHne hGne (by rwa [inter_comm H G])
        hH'o hG'o hU₀_or.symm (hU₀_or.resolve_left hU₀G)
    obtain ⟨h₀, hh₀C, hh₀H⟩ := hHne
    let H' : Set X := H ∩ Cᶜ
    let G' : Set X := G ∩ Cᶜ
    have hh₀H' : h₀ ∈ H' := ⟨hh₀H, hh₀C⟩
    let K : Set X := connectedComponentIn H' h₀
    have hKo : IsOpen K := hH'o.connectedComponentIn
    have hh₀K : h₀ ∈ K := mem_connectedComponentIn hh₀H'
    have hKsubH' : K ⊆ H' := connectedComponentIn_subset H' h₀
    have hKpc : IsPreconnected K := isPreconnected_connectedComponentIn
    have hKdisjG' : Disjoint K G' := by
      rw [Set.disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      rintro x ⟨hxK, hxG'⟩
      have hxH' := hKsubH' hxK
      have : x ∈ Cᶜ ∩ (G ∩ H) := ⟨hxH'.2, hxG'.1, hxH'.1⟩
      rw [hGH] at this
      exact this
    have hKsubU₀c : K ⊆ U₀ᶜ := fun x hxK hxU₀ ↦
      Set.disjoint_left.mp hKdisjG' hxK ⟨hU₀G hxU₀, hU₀sub_complC hxU₀⟩
    have hKclosed_in_H' : ∀ x ∈ H', x ∈ closure K → x ∈ K := by
      intro x hxH' hxcl
      have hKcl : IsClosed ((Subtype.val : H' → X) ⁻¹' K) := by
        have hcomp : ((Subtype.val : H' → X) ⁻¹' K) =
            connectedComponent (⟨h₀, hh₀H'⟩ : H') := by
          ext ⟨y, hy⟩
          change (y ∈ connectedComponentIn H' h₀) ↔ _
          rw [connectedComponentIn_eq_image hh₀H']
          exact ⟨fun ⟨a, ha, hay⟩ ↦ (show a = ⟨y, hy⟩ from Subtype.ext hay) ▸ ha,
            fun hyc ↦ ⟨⟨y, hy⟩, hyc, rfl⟩⟩
        rw [hcomp]
        exact isClosed_connectedComponent
      have hmem_cl : (⟨x, hxH'⟩ : H') ∈ closure ((Subtype.val : H' → X) ⁻¹' K) := by
        rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
        have himg : Subtype.val '' ((Subtype.val : H' → X) ⁻¹' K) = K := by
          ext y
          simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hKsubH' hy, hy⟩⟩
        rw [himg]
        exact hxcl
      rw [hKcl.closure_eq] at hmem_cl
      exact hmem_cl
    have hcl_sub : closure K ⊆ C ∪ K := by
      intro x hxcl
      by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · rcases hsub hxC with hxG | hxH
        · exfalso
          have hxG' : x ∈ G' := ⟨hxG, hxC⟩
          obtain ⟨y, hyG', hyK⟩ := mem_closure_iff.mp hxcl G' hG'o hxG'
          exact Set.disjoint_left.mp hKdisjG' hyK hyG'
        · exact Or.inr (hKclosed_in_H' x ⟨hxH, hxC⟩ hxcl)
    have hcl_meets_C : (closure K ∩ C).Nonempty := by
      by_contra hno
      rw [not_nonempty_iff_eq_empty] at hno
      have hKclosed : IsClosed K := by
        rw [← closure_eq_iff_isClosed]
        apply subset_antisymm _ subset_closure
        intro x hxcl
        rcases hcl_sub hxcl with hxC | hxK
        · exfalso
          have : x ∈ closure K ∩ C := ⟨hxcl, hxC⟩
          rw [hno] at this
          exact this
        · exact hxK
      rcases isClopen_iff.mp ⟨hKclosed, hKo⟩ with hemp | huniv
      · exact (hemp ▸ hh₀K).elim
      · have : v ∈ K := huniv ▸ mem_univ v
        exact (hKsubH' this).2 hvC
    have hCK_pc : IsPreconnected (C ∪ K) := by
      have hKcl_pc : IsPreconnected (closure K) := hKpc.closure
      have hC_cl_pc : IsPreconnected (C ∪ closure K) :=
        hCpc.union' (inter_comm C (closure K) ▸ hcl_meets_C) hKcl_pc
      have heq : C ∪ closure K = C ∪ K := by
        apply subset_antisymm
        · exact union_subset subset_union_left hcl_sub
        · exact union_subset_union_right C subset_closure
      exact heq ▸ hC_cl_pc
    have hCK_sub : C ∪ K ⊆ U₀ᶜ := union_subset hCsub hKsubU₀c
    have hKsubC : K ⊆ C :=
      subset_union_right.trans (hCK_pc.subset_connectedComponentIn (Or.inl hvC) hCK_sub)
    exact (hKsubH' hh₀K).2 (hKsubC hh₀K)
  exact (BiconnectedSpace.partition_subsingleton C (Cᶜ) hCpc hcomplC_pc
    disjoint_compl_right (union_compl_self C)).elim hCnontriv hcomplC_nontriv

/-! ### Paracompact scattered spaces with a dispersion point are compact -/

/-- Every paracompact scattered space with a dispersion point is compact. -/
theorem compactSpace_of_paracompactSpace_of_scatteredSpace_of_hasDispersionPoint
    [ParacompactSpace X] [ScatteredSpace X] [HasDispersionPoint X] : CompactSpace X := by
  have : PreconnectedSpace X := HasDispersionPoint.toPreconnectedSpace
  obtain ⟨p, hp⟩ := HasDispersionPoint.exists_point (X := X)
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hUo hUcov
  by_contra hno_fin
  obtain ⟨V, hVo, hVcov, hVlf, hVref⟩ :=
    paracompactSpace_iff_sets.mp ‹ParacompactSpace X› (range U)
      (by rintro _ ⟨i, rfl⟩; exact hUo i)
      (by simpa only [sUnion_range] using eq_univ_of_univ_subset hUcov)
  obtain ⟨Np, hNp_nhds, hNp_fin⟩ := hVlf p
  obtain ⟨N, hNsub, hNo, hpN⟩ := mem_nhds_iff.mp hNp_nhds
  let V₀ : Set (Set X) := {v ∈ V | (v ∩ N).Nonempty}
  have hV₀_fin : V₀.Finite := by
    have hsub : V₀ ⊆ Subtype.val '' {v : V | (v.val ∩ Np).Nonempty} := by
      rintro v ⟨hvV, x, hxv, hxN⟩
      exact ⟨⟨v, hvV⟩, ⟨x, hxv, hNsub hxN⟩, rfl⟩
    exact (hNp_fin.image Subtype.val).subset hsub
  have hnot_cov : ⋃₀ V₀ ≠ univ := by
    intro hcov
    have hchoice : ∀ v : V₀, ∃ i : ι, v.val ⊆ U i := by
      rintro ⟨v, hvV, -⟩
      obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hVref v hvV
      exact ⟨i, hvi⟩
    choose f hf using hchoice
    classical
    let s : Finset ι :=
      hV₀_fin.toFinset.attach.image (fun v ↦ f ⟨v.val, hV₀_fin.mem_toFinset.mp v.property⟩)
    apply hno_fin
    refine ⟨s, fun x _ ↦ ?_⟩
    obtain ⟨v, hvV₀, hxv⟩ := mem_sUnion.mp (hcov ▸ mem_univ x)
    refine mem_iUnion₂.mpr ⟨f ⟨v, hvV₀⟩, ?_, hf ⟨v, hvV₀⟩ hxv⟩
    exact Finset.mem_image.mpr ⟨⟨v, hV₀_fin.mem_toFinset.mpr hvV₀⟩, Finset.mem_attach _ _, rfl⟩
  have hne_compl : (⋃₀ V₀)ᶜ.Nonempty := nonempty_compl.mpr hnot_cov
  obtain ⟨z, hz⟩ := hne_compl
  obtain ⟨W, hWV, hzW⟩ := mem_sUnion.mp (hVcov ▸ mem_univ z)
  have hW_disj : Disjoint W N := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    exact hz (mem_sUnion.mpr ⟨W, ⟨hWV, (nonempty_iff_ne_empty.symm).mp hne⟩, hzW⟩)
  have hWo : IsOpen W := hVo W hWV
  obtain ⟨x₀, hx₀W, G, hGnhds, hGW⟩ := ScatteredSpace.exists_isolated (s := W) ⟨z, hzW⟩
  obtain ⟨O, hOG, hOo, hx₀O⟩ := mem_nhds_iff.mp hGnhds
  have hx₀_eq : O ∩ W = {x₀} :=
    subset_antisymm (fun y ⟨hyO, hyW⟩ ↦ hGW ⟨hOG hyO, hyW⟩)
      (singleton_subset_iff.mpr ⟨hx₀O, hx₀W⟩)
  have hx₀_open : IsOpen ({x₀} : Set X) := hx₀_eq ▸ hOo.inter hWo
  have hx₀_ne_p : x₀ ≠ p := fun h ↦ by
    subst h
    exact Set.disjoint_left.mp hW_disj hx₀W hpN
  have hx₀_closed : IsClosed ({x₀} : Set X) := by
    rw [← closure_eq_iff_isClosed]
    apply subset_antisymm _ subset_closure
    intro y hycl
    have hyp : y ≠ p := fun h ↦ by
      subst h
      obtain ⟨w, hwN, hwx₀⟩ := mem_closure_iff.mp hycl N hNo hpN
      rw [mem_singleton_iff] at hwx₀
      subst hwx₀
      exact Set.disjoint_left.mp hW_disj hx₀W hwN
    have hpc_pair : IsPreconnected ({x₀, y} : Set X) := by
      intro A B hAo hBo hsub hAne hBne
      by_cases hyA : y ∈ A
      · obtain ⟨w, hwA, hwx₀⟩ := mem_closure_iff.mp hycl A hAo hyA
        have hwx₀' : w = x₀ := mem_singleton_iff.mp hwx₀
        have hx₀A : x₀ ∈ A := hwx₀' ▸ hwA
        obtain ⟨b, hbpair, hbB⟩ := hBne
        rcases hbpair with hbx | hby
        · exact ⟨b, Or.inl hbx, hbx ▸ hx₀A, hbB⟩
        · exact ⟨b, Or.inr hby, hby ▸ hyA, hbB⟩
      · have hyB : y ∈ B := (hsub (Or.inr rfl)).resolve_left hyA
        obtain ⟨w, hwB, hwx₀⟩ := mem_closure_iff.mp hycl B hBo hyB
        have hwx₀' : w = x₀ := mem_singleton_iff.mp hwx₀
        have hx₀B : x₀ ∈ B := hwx₀' ▸ hwB
        obtain ⟨a, hapair, haA⟩ := hAne
        rcases hapair with hax | hay
        · exact ⟨a, Or.inl hax, haA, hax ▸ hx₀B⟩
        · exact (hyA (hay ▸ haA)).elim
    have hpair_sub : ({x₀, y} : Set X) ⊆ ({p}ᶜ : Set X) := by
      rintro w (rfl | rfl)
      · exact hx₀_ne_p
      · exact hyp
    have hss := hp ({x₀, y}) hpair_sub hpc_pair
    exact mem_singleton_iff.mpr (hss (Or.inr rfl) (Or.inl rfl))
  rcases isClopen_iff.mp ⟨hx₀_closed, hx₀_open⟩ with hemp | huniv
  · exact (singleton_nonempty x₀).ne_empty hemp
  · exact hx₀_ne_p (mem_singleton_iff.mp (huniv ▸ mem_univ p)).symm

end TopologyByExample
