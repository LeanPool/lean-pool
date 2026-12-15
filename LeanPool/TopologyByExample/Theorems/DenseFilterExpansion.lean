/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Topology.LocallyConstant.Basic
public import LeanPool.TopologyByExample.Theorems.DenseFilterData
public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactProducts

/-!
# Refining a topology by a maximal filter of dense sets

On a specified open region we adjoin the members of a dense filter. Basic open sets retain
the closure of their original open support. Maximality then controls the connected subsets.

This file was written by Codex (OpenAI's AI model) working under the direction of David R.
MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.DenseFilterExpansion.Data

variable {X : Type*} [TopologicalSpace X] (d : Data X) (s : Set X)

/-- A point of the refined space. The mask specifies where filter sets are adjoined. -/
def Space (_ : Data X) (_ : Set X) := X

/-- The underlying bijection to the original space. -/
def forget : d.Space s ≃ X := Equiv.refl _

instance [Nontrivial X] : Nontrivial (d.Space s) := (d.forget s).surjective.nontrivial

instance : TopologicalSpace (d.Space s) where
  IsOpen W := ∀ x ∈ W, ∃ O : Set X, IsOpen O ∧ d.forget s x ∈ O ∧
    ∃ H ∈ d.filter, d.forget s x ∈ H ∧ (d.forget s x ∉ s → H = univ) ∧
      (d.forget s) ⁻¹' (O ∩ H) ⊆ W
  isOpen_univ := fun _ _ ↦ ⟨univ, isOpen_univ, trivial, univ, univ_mem, trivial,
    fun _ ↦ rfl, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨O, hO, hxO, H, hH, hxH, hu, hsub⟩ := hU x hx.1
    obtain ⟨P, hP, hxP, K, hK, hxK, hv, hsub'⟩ := hV x hx.2
    refine ⟨O ∩ P, hO.inter hP, ⟨hxO,hxP⟩, H ∩ K, inter_mem hH hK, ⟨hxH,hxK⟩,
      fun h ↦ by simp [hu h, hv h], ?_⟩
    intro y hy
    exact ⟨hsub ⟨hy.1.1,hy.2.1⟩, hsub' ⟨hy.1.2,hy.2.2⟩⟩
  isOpen_sUnion := by
    intro a ha x hx
    obtain ⟨U, hUa, hxU⟩ := hx
    obtain ⟨O, hO, hxO, H, hH, hxH, hu, hsub⟩ := ha U hUa x hxU
    exact ⟨O,hO,hxO,H,hH,hxH,hu,hsub.trans (subset_sUnion_of_mem hUa)⟩

theorem continuous_forget : Continuous (d.forget s) :=
  continuous_def.mpr fun U hu _ hx ↦ ⟨U, hu, hx, univ, univ_mem, trivial, fun _ ↦ rfl,
    preimage_mono inter_subset_left⟩

instance [T2Space X] : T2Space (d.Space s) :=
  .of_injective_continuous (d.forget s).injective (d.continuous_forget s)

instance [T25Space X] : T25Space (d.Space s) :=
  .of_injective_continuous (d.forget s).injective (d.continuous_forget s)

theorem open_filter_inter {O H : Set X} (hO : IsOpen O) (hos : O ⊆ s) (hH : H ∈ d.filter) :
    IsOpen ((d.forget s) ⁻¹' (O ∩ H)) :=
  fun _ hx ↦ ⟨O,hO,hx.1,H,hH,hx.2,fun hn ↦ (hn (hos hx.1)).elim, Subset.rfl⟩

/-- The old support of a refined open set is covered by its closure. -/
theorem closure_support {O H : Set X} (hO : IsOpen O) (hH : H ∈ d.filter) :
    (d.forget s) ⁻¹' closure O ⊆ closure ((d.forget s) ⁻¹' (O ∩ H)) := by
  intro x hx
  rw [mem_closure_iff]
  intro W hW hxW
  obtain ⟨V, hV, hxV, K, hK, -, -, hsub⟩ := hW x hxW
  have hmeet : (V ∩ O).Nonempty :=
    (mem_closure_iff.mp (show d.forget s x ∈ closure O from hx)) V hV hxV
  obtain ⟨y, ⟨hyH,hyK⟩, hyV,hyO⟩ :=
    (d.dense_mem (inter_mem hH hK)).exists_mem_open (hV.inter hO) hmeet
  exact ⟨(d.forget s).symm y, hsub (show y ∈ V ∩ K from ⟨hyV,hyK⟩), hyO,hyH⟩

/-- A refined open neighbourhood contains the original support up to taking closure. -/
theorem support_of_nhds {W : Set (d.Space s)} {x : d.Space s} (hW : W ∈ 𝓝 x) :
    ∃ O : Set X, IsOpen O ∧ d.forget s x ∈ O ∧
      (d.forget s) ⁻¹' closure O ⊆ closure W := by
  obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.mp hW
  obtain ⟨O, hO, hxO, H, hH, -, -, hsub⟩ := hV x hxV
  exact ⟨O, hO, hxO, (d.closure_support s hO hH).trans (closure_mono (hsub.trans hVW))⟩

/-- Open neighbourhoods in the old topology suffice for maps to regular spaces. -/
theorem continuous_to_regular {Y : Type*} [TopologicalSpace Y] [RegularSpace Y]
    {f : d.Space s → Y} (hf : Continuous f) : Continuous (f ∘ (d.forget s).symm) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt]
  apply (closed_nhds_basis (f ((d.forget s).symm x))).tendsto_right_iff.mpr
  rintro C ⟨hC, hclosed⟩
  obtain ⟨O, ho, hx, hsub⟩ := d.support_of_nhds s (hf.continuousAt.preimage_mem_nhds hC)
  apply mem_of_superset (ho.mem_nhds hx)
  intro y hy
  change (d.forget s).symm y ∈ f ⁻¹' C
  rw [← (hclosed.preimage hf).closure_eq]
  exact hsub (a := (d.forget s).symm y) (show y ∈ closure O from subset_closure hy)

theorem functionallyHausdorff_iff :
    FunctionallyHausdorffSpace (d.Space s) ↔ FunctionallyHausdorffSpace X := by
  constructor <;> intro h
  · constructor
    intro x y hxy
    obtain ⟨f, hf, hg⟩ := h.exists_continuousMap ((d.forget s).symm x)
      ((d.forget s).symm y) ((d.forget s).symm.injective.ne hxy)
    exact ⟨⟨_, d.continuous_to_regular s f.continuous⟩, hf, hg⟩
  · constructor
    intro x y hxy
    obtain ⟨f, hf, hg⟩ := h.exists_continuousMap _ _ ((d.forget s).injective.ne hxy)
    exact ⟨⟨_, f.continuous.comp (d.continuous_forget s)⟩, hf, hg⟩

theorem not_stronglyConnected (h : ¬StronglyConnectedSpace X) :
    ¬StronglyConnectedSpace (d.Space s) := by
  intro h'
  apply h
  constructor
  intro f x y
  exact h'.apply_eq_apply ⟨_, f.continuous.comp (d.continuous_forget s)⟩
    ((d.forget s).symm x) ((d.forget s).symm y)

theorem t25Space_of_expansion [T25Space (d.Space s)] : T25Space X where
  t2_5 := by
    intro x y hxy
    obtain ⟨U,hU,V,hV,hdis⟩ :=
      exists_nhds_disjoint_closure ((d.forget s).symm.injective.ne hxy)
    obtain ⟨O, hO, hx, ho⟩ := d.support_of_nhds s hU
    obtain ⟨P, hP, hy, hp⟩ := d.support_of_nhds s hV
    apply ((𝓝 x).basis_sets.lift'_closure.disjoint_iff (𝓝 y).basis_sets.lift'_closure).2
    refine ⟨O,hO.mem_nhds hx,P,hP.mem_nhds hy,Set.disjoint_left.mpr ?_⟩
    intro z hz hz'
    exact Set.disjoint_left.mp hdis (ho (a := (d.forget s).symm z) hz)
      (hp (a := (d.forget s).symm z) hz')

theorem not_regular (hs : d.core ⊆ s) (hsopen : IsOpen s) [Nonempty X] :
    ¬RegularSpace (d.Space s) := by
  intro h
  have he := d.open_filter_inter s hsopen Subset.rfl (d.mem_tails 1)
  obtain ⟨a,ha⟩ := (d.dense_mem (d.mem_tails 1)).nonempty
  have hsa := hs (d.tails_subset 1 ha)
  have hmem := he.mem_nhds (x := (d.forget s).symm a) (show a ∈ s ∩ d.tails 1 from ⟨hsa,ha⟩)
  obtain ⟨V, hV, hVC, hsub⟩ := exists_mem_nhds_isClosed_subset hmem
  obtain ⟨O, ho, hx, hv⟩ := d.support_of_nhds s hV
  obtain ⟨z, hz, hoz⟩ := d.dense_compl_tail.exists_mem_open ho ⟨a,hx⟩
  have hcl := hv (a := (d.forget s).symm z) (show z ∈ closure O from subset_closure hoz)
  rw [hVC.closure_eq] at hcl
  exact hz (hsub hcl).2

theorem countablyMetacompactSpace : CountablyMetacompactSpace (d.Space univ) := by
  apply countablyMetacompactSpace_of_open_envelopes
  intro F _ hm hF
  let V (n : ℕ) : Set (d.Space univ) := (d.forget univ) ⁻¹' d.tails n ∪ F n
  refine ⟨V, fun n ↦ ?_, fun _ ↦ subset_union_right, ?_⟩
  · have hopen := d.open_filter_inter (univ : Set X) isOpen_univ Subset.rfl
      (mem_of_superset (d.mem_tails n) (subset_union_left (t := d.forget univ '' F n)))
    simpa [V, preimage_union] using hopen
  · refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨n,hn⟩ : ∃ n, d.forget univ x ∉ d.tails n := by
      by_contra! h
      exact d.iInter_tails.subset (mem_iInter.mpr h)
    obtain ⟨m,hm'⟩ : ∃ m, x ∉ F m := by
      by_contra! h
      exact hF.subset (mem_iInter.mpr h)
    rcases mem_iInter.mp hx (max n m) with h | h
    · exact hn (d.antitone_tails (le_max_left ..) h)
    · exact hm' (hm (le_max_right ..) h)

instance [PreconnectedSpace X] : PreconnectedSpace (d.Space s) := by
  apply preconnectedSpace_of_forall_constant
  intro f hf x y
  have hc := (IsLocallyConstant.iff_continuous _).mpr (d.continuous_to_regular s hf)
  exact hc.apply_eq_of_preconnectedSpace (d.forget s x) (d.forget s y)

/-- Closed embeddings disjoint from the region of refinement lift through the bijection. -/
theorem isClosedEmbedding_lift {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (hf : IsClosedEmbedding f) (hmiss : ∀ y, f y ∉ s) :
    IsClosedEmbedding ((d.forget s).symm ∘ f) := by
  have hcont : Continuous ((d.forget s).symm ∘ f) := by
    apply continuous_def.mpr
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨O, ho, hfo, H, -, -, hu, hsub⟩ := hU _ hy
    rw [hu (hmiss y)] at hsub
    apply mem_of_superset ((ho.preimage hf.continuous).mem_nhds hfo)
    exact fun z hz ↦ hsub (show f z ∈ O ∩ univ from ⟨hz,trivial⟩)
  refine ⟨IsEmbedding.of_comp hcont (d.continuous_forget s) hf.isEmbedding, ?_⟩
  have heq : range ((d.forget s).symm ∘ f) = (d.forget s) ⁻¹' range f := by
    ext z
    constructor <;> rintro ⟨y, rfl⟩ <;> exact ⟨y,rfl⟩
  exact heq ▸ hf.isClosed_range.preimage (d.continuous_forget s)

variable [T2Space X] [WidelyConnectedSpace X]

/-- Every nondegenerate connected subset of the expansion belongs to the maximal filter. -/
theorem image_mem_filter_of_preconnected (hs : d.core ⊆ s) {C : Set (d.Space s)}
    (hconn : IsPreconnected C) (hbig : ¬C.Subsingleton) :
    d.forget s '' C ∈ d.filter := by
  classical
  have hd : Dense (d.forget s '' C) :=
    WidelyConnectedSpace.dense_of_preconnected _
      (hconn.image _ (d.continuous_forget s).continuousOn) fun h ↦ hbig fun x hx y hy ↦
        (d.forget s).injective (h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  apply d.mem_of_inter_dense
  intro H hH
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  by_contra hmiss
  obtain ⟨_, ⟨x,hx,rfl⟩, hxUG⟩ := hd.exists_mem_open (hU.inter d.isOpen_core)
    (d.dense_core.inter_open_nonempty U hU hUne)
  let P := (d.forget s) ⁻¹' ((U ∩ d.core) ∩ (H ∪ {d.forget s x}))
  have hP : IsOpen P := d.open_filter_inter s (hU.inter d.isOpen_core)
    (inter_subset_right.trans hs) (mem_of_superset hH subset_union_left)
  have hxP : x ∈ P := ⟨hxUG, Or.inr rfl⟩
  have hsingle (y : d.Space s) (hy : y ∈ C) (hyP : y ∈ P) : y = x := by
    rcases hyP.2 with hyH | he
    · exact (hmiss ⟨_,hyP.1.1,hyH,mem_image_of_mem _ hy⟩).elim
    · exact (d.forget s).injective he
  have hcx : ∃ y ∈ C, y ≠ x := by
    by_contra! h
    exact hbig fun y hy z hz ↦ (h y hy).trans (h z hz).symm
  obtain ⟨y,hy,hyx⟩ := hcx
  obtain ⟨z, hz, hzP, hzx⟩ := hconn P {x}ᶜ hP isOpen_compl_singleton
    (by
      intro z _
      by_cases h : z = x
      · exact Or.inl (h ▸ hxP)
      · exact Or.inr h)
    ⟨x,hx,hxP⟩ ⟨y,hy,hyx⟩
  exact hzx (hsingle z hz hzP)

/-- Nondegenerate connected subsets remain dense in the expanded topology. -/
theorem widelyConnectedSpace (hs : d.core ⊆ s) : WidelyConnectedSpace (d.Space s) where
  dense_of_preconnected C hc hb := by
    have hm := d.image_mem_filter_of_preconnected s hs hc hb
    apply dense_iff_inter_open.mpr
    rintro W hW ⟨x,hx⟩
    obtain ⟨O, ho, hxO, H, hH, -, -, hsub⟩ := hW x hx
    obtain ⟨_, ⟨⟨y,hy,rfl⟩,hyH⟩,hyO⟩ :=
      (d.dense_mem (inter_mem hm hH)).exists_mem_open ho ⟨_,hxO⟩
    exact ⟨y,hsub ⟨hyO,hyH⟩,hy⟩

/-- Two nondegenerate connected subsets meet, so one part of any connected partition is a
singleton or empty. -/
theorem biconnectedSpace (hs : d.core ⊆ s) : BiconnectedSpace (d.Space s) where
  partition_subsingleton A B ha hb hdis _ := by
    classical
    by_cases h : A.Subsingleton
    · exact Or.inl h
    right
    by_contra hb'
    obtain ⟨a, -, -, -, -⟩ := Set.not_subsingleton_iff.mp h
    have : Nonempty X := ⟨d.forget s a⟩
    have hA := d.image_mem_filter_of_preconnected s hs ha h
    have hB := d.image_mem_filter_of_preconnected s hs hb hb'
    obtain ⟨_, ⟨x,hx,rfl⟩, ⟨y,hy,hyx⟩⟩ := (d.dense_mem (inter_mem hA hB)).nonempty
    exact Set.disjoint_left.mp hdis hx ((d.forget s).injective hyx ▸ hy)

theorem not_hasDispersionPoint [Nontrivial X] (hs : d.core ⊆ s) :
    ¬HasDispersionPoint (d.Space s) := by
  have := d.widelyConnectedSpace s hs
  exact WidelyConnectedSpace.not_hasDispersionPoint

end TopologyByExample.DenseFilterExpansion.Data
