/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Paracompactness

/-!
# Telgársky's theorem: paracompact Hausdorff scattered spaces are zero-dimensional

We prove the locally finite closed sum theorem for separation of disjoint closed sets by clopen
sets (ultranormality, `Ind X ≤ 0`), and deduce Telgársky's theorem: every paracompact Hausdorff
scattered space separates disjoint closed sets by clopen sets and is therefore zero-dimensional.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every pair of disjoint closed subsets of `X` is separated by a clopen set. -/
private def IsUltranormal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ {A B : Set X}, IsClosed A → IsClosed B → Disjoint A B →
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B

private theorem isUltranormal_of_isClosedEmbedding {e : X → Y} (he : IsClosedEmbedding e)
    (hY : IsUltranormal Y) : IsUltranormal X := by
  intro A B hA hB hAB
  obtain ⟨U, hUclop, hAU, hUB⟩ := hY (he.isClosedMap A hA) (he.isClosedMap B hB)
    (Set.disjoint_image_of_injective he.injective hAB)
  refine ⟨e ⁻¹' U, hUclop.preimage he.continuous, fun x hx ↦ hAU ⟨x, hx, rfl⟩, ?_⟩
  exact disjoint_left.mpr fun x hxU hxB ↦ disjoint_left.mp hUB hxU ⟨x, hxB, rfl⟩

/-- **Locally finite closed sum theorem for clopen separation.** If `X` has a locally finite closed
cover each member of which separates disjoint closed sets by clopen sets, then `X` itself separates
disjoint closed sets by clopen sets. -/
theorem exists_isClopen_separator_of_locallyFinite_closed_cover {ι : Type*}
    (F : ι → Set X) (hFc : ∀ i, IsClosed (F i)) (hFf : LocallyFinite F) (hFcov : ⋃ i, F i = univ)
    (hFu : ∀ i, ∀ {A B : Set (F i)}, IsClosed A → IsClosed B → Disjoint A B →
      ∃ U : Set (F i), IsClopen U ∧ A ⊆ U ∧ Disjoint U B)
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
  classical
  let r : ι → ι → Prop := WellOrderingRel
  have hwf : WellFounded r := (inferInstance : IsWellOrder ι WellOrderingRel).wf
  have htri : ∀ j k : ι, r j k ∨ j = k ∨ r k j :=
    fun j k ↦ trichotomous_of WellOrderingRel j k
  let step : ∀ i, (∀ j, r j i → Set X × Set X) → Set X × Set X := fun i rec ↦
    let Ai : Set X := A ∪ ⋃ (j : ι) (h : r j i), (rec j h).1
    let Bi : Set X := B ∪ ⋃ (j : ι) (h : r j i), (rec j h).2
    if h : IsClosed Ai ∧ IsClosed Bi ∧ Disjoint Ai Bi then
      let hsep := hFu i (h.1.preimage continuous_subtype_val)
        (h.2.1.preimage continuous_subtype_val)
        (h.2.2.preimage Subtype.val)
      (Subtype.val '' hsep.choose, Subtype.val '' (hsep.choose)ᶜ)
    else
      (∅, ∅)
  let P : ι → Set X × Set X := hwf.fix step
  have hP_inv : ∀ i,
      (P i).1 ⊆ F i ∧ (P i).2 ⊆ F i ∧ IsClosed (P i).1 ∧ IsClosed (P i).2 ∧
      Disjoint (P i).1 (P i).2 ∧ (P i).1 ∪ (P i).2 = F i ∧
      A ∩ F i ⊆ (P i).1 ∧ B ∩ F i ⊆ (P i).2 ∧
      ∀ j, r j i → (P j).1 ∩ F i ⊆ (P i).1 ∧ (P j).2 ∩ F i ⊆ (P i).2 := by
    intro i
    induction i using hwf.induction with
    | h i ih =>
      let Ai : Set X := A ∪ ⋃ (j : ι) (_ : r j i), (P j).1
      let Bi : Set X := B ∪ ⋃ (j : ι) (_ : r j i), (P j).2
      have hAi_cl : IsClosed Ai := by
        refine hA.union ?_
        have heq : (⋃ (j : ι) (_ : r j i), (P j).1) = ⋃ j : ι, if r j i then (P j).1 else ∅ := by
          ext x
          simp
        rw [heq]
        refine (hFf.subset fun j ↦ ?_).isClosed_iUnion fun j ↦ ?_
        · split_ifs with hji
          · exact (ih j hji).1
          · exact empty_subset _
        · split_ifs with hji
          · exact (ih j hji).2.2.1
          · exact isClosed_empty
      have hBi_cl : IsClosed Bi := by
        refine hB.union ?_
        have heq : (⋃ (j : ι) (_ : r j i), (P j).2) = ⋃ j : ι, if r j i then (P j).2 else ∅ := by
          ext x
          simp
        rw [heq]
        refine (hFf.subset fun j ↦ ?_).isClosed_iUnion fun j ↦ ?_
        · split_ifs with hji
          · exact (ih j hji).2.1
          · exact empty_subset _
        · split_ifs with hji
          · exact (ih j hji).2.2.2.1
          · exact isClosed_empty
      have hAiBi : Disjoint Ai Bi := by
        refine disjoint_left.mpr fun x hxA hxB ↦ ?_
        rcases hxA with hxA | hxA
        · rcases hxB with hxB | hxB
          · exact disjoint_left.mp hAB hxA hxB
          · obtain ⟨k, hki, hxk⟩ := mem_iUnion₂.mp hxB
            have hk := ih k hki
            exact disjoint_left.mp hk.2.2.2.2.1 (hk.2.2.2.2.2.2.1 ⟨hxA, hk.2.1 hxk⟩) hxk
        · obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hxA
          have hj := ih j hji
          rcases hxB with hxB | hxB
          · exact disjoint_left.mp hj.2.2.2.2.1 hxj (hj.2.2.2.2.2.2.2.1 ⟨hxB, hj.1 hxj⟩)
          · obtain ⟨k, hki, hxk⟩ := mem_iUnion₂.mp hxB
            have hk := ih k hki
            rcases htri j k with hjk | rfl | hkj
            · exact disjoint_left.mp hk.2.2.2.2.1
                ((hk.2.2.2.2.2.2.2.2 j hjk).1 ⟨hxj, hk.2.1 hxk⟩) hxk
            · exact disjoint_left.mp hj.2.2.2.2.1 hxj hxk
            · exact disjoint_left.mp hj.2.2.2.2.1 hxj
                ((hj.2.2.2.2.2.2.2.2 k hkj).2 ⟨hxk, hj.1 hxj⟩)
      have hcond : IsClosed Ai ∧ IsClosed Bi ∧ Disjoint Ai Bi := ⟨hAi_cl, hBi_cl, hAiBi⟩
      have hfix : P i = step i (fun j _ ↦ P j) := WellFounded.fix_eq hwf step i
      rw [hfix]
      dsimp only [step]
      split_ifs with hcond'
      swap
      · exact (hcond' hcond).elim
      set hsep := hFu i (hcond'.1.preimage continuous_subtype_val)
        (hcond'.2.1.preimage continuous_subtype_val) (hcond'.2.2.preimage Subtype.val)
      set U : Set (F i) := hsep.choose
      have hUclop : IsClopen U := hsep.choose_spec.1
      have hAU : Subtype.val ⁻¹' Ai ⊆ U := hsep.choose_spec.2.1
      have hUB : Disjoint U (Subtype.val ⁻¹' Bi) := hsep.choose_spec.2.2
      have hclosedMap : IsClosedMap (Subtype.val : F i → X) :=
        (hFc i).isClosedEmbedding_subtypeVal.isClosedMap
      refine ⟨Subtype.coe_image_subset (F i) U, Subtype.coe_image_subset (F i) Uᶜ,
        hclosedMap U hUclop.isClosed, hclosedMap Uᶜ hUclop.isOpen.isClosed_compl,
        Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_right, ?_,
        ?_, ?_, fun j hji ↦ ⟨?_, ?_⟩⟩
      · rw [← image_union, union_compl_self, Subtype.coe_image_univ]
      · rintro x ⟨hxA, hxF⟩
        exact ⟨⟨x, hxF⟩, hAU (Or.inl hxA), rfl⟩
      · rintro x ⟨hxB, hxF⟩
        refine ⟨⟨x, hxF⟩, fun hxU ↦ disjoint_left.mp hUB hxU (Or.inl hxB), rfl⟩
      · rintro x ⟨hxj, hxF⟩
        exact ⟨⟨x, hxF⟩, hAU (Or.inr (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)), rfl⟩
      · rintro x ⟨hxj, hxF⟩
        refine ⟨⟨x, hxF⟩, fun hxU ↦
          disjoint_left.mp hUB hxU (Or.inr (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)), rfl⟩
  let U : Set X := A ∪ ⋃ i, (P i).1
  let V : Set X := B ∪ ⋃ i, (P i).2
  have hUc : IsClosed U :=
    hA.union ((hFf.subset fun i ↦ (hP_inv i).1).isClosed_iUnion fun i ↦ (hP_inv i).2.2.1)
  have hVc : IsClosed V :=
    hB.union ((hFf.subset fun i ↦ (hP_inv i).2.1).isClosed_iUnion fun i ↦ (hP_inv i).2.2.2.1)
  have hUV : Disjoint U V := by
    refine disjoint_left.mpr fun x hxU hxV ↦ ?_
    rcases hxU with hxA | hxU
    · rcases hxV with hxB | hxV
      · exact disjoint_left.mp hAB hxA hxB
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp hxV
        have hk := hP_inv k
        exact disjoint_left.mp hk.2.2.2.2.1 (hk.2.2.2.2.2.2.1 ⟨hxA, hk.2.1 hxk⟩) hxk
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
      have hj := hP_inv j
      rcases hxV with hxB | hxV
      · exact disjoint_left.mp hj.2.2.2.2.1 hxj (hj.2.2.2.2.2.2.2.1 ⟨hxB, hj.1 hxj⟩)
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp hxV
        have hk := hP_inv k
        rcases htri j k with hjk | rfl | hkj
        · exact disjoint_left.mp hk.2.2.2.2.1
            ((hk.2.2.2.2.2.2.2.2 j hjk).1 ⟨hxj, hk.2.1 hxk⟩) hxk
        · exact disjoint_left.mp hj.2.2.2.2.1 hxj hxk
        · exact disjoint_left.mp hj.2.2.2.2.1 hxj
            ((hj.2.2.2.2.2.2.2.2 k hkj).2 ⟨hxk, hj.1 hxj⟩)
  have hcov : U ∪ V = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hFcov.symm ▸ mem_univ x : x ∈ ⋃ i, F i)
    rw [← (hP_inv i).2.2.2.2.2.1] at hxi
    rcases hxi with h1 | h2
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, h1⟩))
    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨i, h2⟩))
  have hcompl : Uᶜ = V := by
    ext x
    constructor
    · intro hxU
      exact (show x ∈ U ∪ V from hcov ▸ mem_univ x).resolve_left hxU
    · intro hxV hxU
      exact disjoint_left.mp hUV hxU hxV
  refine ⟨U, ⟨hUc, isClosed_compl_iff.mp ?_⟩, subset_union_left, hUV.mono_right subset_union_left⟩
  rwa [hcompl]

private theorem isUltranormal_closed_subset_loc [ParacompactSpace X] {C : Set X} (hC : IsClosed C)
    (hCO : ∀ x ∈ C, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsUltranormal (closure U)) :
    IsUltranormal C := by
  classical
  have : ParacompactSpace C := hC.isClosedEmbedding_subtypeVal.paracompactSpace
  have hcov_pt : ∀ x : C, ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧ IsUltranormal (closure U) :=
    fun x ↦ hCO x.val x.property
  choose U hUo hxU hUu using hcov_pt
  obtain ⟨ι, W, hWo, hWcov, hWf, hWU⟩ := ParacompactSpace.locallyFinite_refinement C
    (fun x : C ↦ Subtype.val ⁻¹' U x) (fun x ↦ (hUo x).preimage continuous_subtype_val)
    (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  intro A B hA hB hAB
  refine exists_isClopen_separator_of_locallyFinite_closed_cover
    (fun i ↦ closure (W i)) (fun _ ↦ isClosed_closure) hWf.closure
    (eq_univ_of_subset (iUnion_mono fun i ↦ subset_closure) hWcov) ?_ hA hB hAB
  intro i A' B'
  obtain ⟨x, hWx⟩ := hWU i
  have hsub : Subtype.val '' closure (W i) ⊆ closure (U x) := by
    refine (image_closure_subset_closure_image continuous_subtype_val).trans (closure_mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hWx hy
  let e : closure (W i) → closure (U x) := fun y ↦ ⟨y.val.val, hsub ⟨y.val, y.property, rfl⟩⟩
  have he_inj : Function.Injective e := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : closure (U x) ↦ z.val) hab))
  have hcomp : IsInducing ((Subtype.val : C → X) ∘ (Subtype.val : closure (W i) → C)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  have he_ind : IsInducing e :=
    Topology.IsInducing.of_comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val hcomp
  have he_range : IsClosed (range e) := by
    have hclX : IsClosed (Subtype.val '' closure (W i) : Set X) :=
      hC.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
    have hreq : range e = (Subtype.val : closure (U x) → X) ⁻¹' (Subtype.val '' closure (W i)) := by
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨⟨y, hy⟩, hye⟩
        have hz' : y.val = z := Subtype.ext_iff.mp hye
        exact ⟨y, hy, hz'⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
    rw [hreq]
    exact hclX.preimage continuous_subtype_val
  exact isUltranormal_of_isClosedEmbedding ⟨⟨he_ind, he_inj⟩, he_range⟩ (hUu x)

/-- **Telgársky's theorem (clopen separation form).** In every paracompact Hausdorff scattered
space, any two disjoint closed sets are separated by a clopen set. -/
theorem exists_isClopen_separator_of_paracompactSpace_of_t2Space_of_scatteredSpace
    [ParacompactSpace X] [T2Space X] [ScatteredSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
  classical
  have : NormalSpace X := inferInstance
  have : RegularSpace X := inferInstance
  let O : Set X := {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsUltranormal (closure U)}
  let K : Set X := Oᶜ
  have hOo : IsOpen O := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U, hUo, hxU, hUu⟩
    exact ⟨U, fun y hyU ↦ ⟨U, hUo, hyU, hUu⟩, hUo, hxU⟩
  have hKempty : K = ∅ := by
    by_contra hKne
    obtain ⟨p, hpK, W, hWnhds, hWK⟩ :=
      scatteredSpace_iff_exists_isolated.mp ‹_› K (Set.nonempty_iff_ne_empty.mpr hKne)
    obtain ⟨t, ht, htc, htW⟩ := exists_mem_nhds_isClosed_subset hWnhds
    let G : Set X := interior t
    have hGo : IsOpen G := isOpen_interior
    have hpG : p ∈ G := mem_interior_iff_mem_nhds.mpr ht
    have hGW : closure G ⊆ W := (closure_minimal interior_subset htc).trans htW
    have hGu : IsUltranormal (closure G) := by
      have hsep_notMem : ∀ {A' B' : Set (closure G)}, IsClosed A' → IsClosed B' →
          Disjoint A' B' → p ∉ (Subtype.val '' A' : Set X) →
          ∃ U : Set (closure G), IsClopen U ∧ A' ⊆ U ∧ Disjoint U B' := by
        intro A' B' hA' hB' hA'B' hpA'
        let As : Set X := Subtype.val '' A'
        let Bs : Set X := Subtype.val '' B'
        have hAs_cl : IsClosed As := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ hA'
        have hBs_cl : IsClosed Bs := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ hB'
        have hAsBs : Disjoint As Bs := Set.disjoint_image_of_injective Subtype.val_injective hA'B'
        obtain ⟨s, hs, hsc, hsA⟩ :=
          exists_mem_nhds_isClosed_subset (hAs_cl.isOpen_compl.mem_nhds hpA')
        let H : Set X := interior s
        have hHo : IsOpen H := isOpen_interior
        have hpH : p ∈ H := mem_interior_iff_mem_nhds.mpr hs
        have hHA : closure H ⊆ Asᶜ := (closure_minimal interior_subset hsc).trans hsA
        have hHA_disj : Disjoint As (closure H) :=
          disjoint_left.mpr fun z hzA hzH ↦ hHA hzH hzA
        let C : Set X := closure G \ H
        have hCc : IsClosed C := isClosed_closure.sdiff hHo
        have hCO : ∀ z ∈ C, z ∈ O := by
          intro z ⟨hzG, hzH⟩
          by_contra hzK
          have hzp : z = p := mem_singleton_iff.mp (hWK ⟨hGW hzG, hzK⟩)
          exact hzH (hzp ▸ hpH)
        have hCu : IsUltranormal C := isUltranormal_closed_subset_loc hCc hCO
        let B2 : Set X := Bs ∪ (closure G ∩ closure H)
        have hB2_cl : IsClosed B2 := hBs_cl.union (isClosed_closure.inter isClosed_closure)
        have hAB2 : Disjoint As B2 := disjoint_union_right.mpr
          ⟨hAsBs, hHA_disj.mono_right inter_subset_right⟩
        obtain ⟨U₀, hU₀clop, hAU₀, hU₀B⟩ := hCu (hAs_cl.preimage continuous_subtype_val)
          (hB2_cl.preimage continuous_subtype_val) (hAB2.preimage Subtype.val)
        let U' : Set X := Subtype.val '' U₀
        have hU'_cl : IsClosed U' := hCc.isClosedEmbedding_subtypeVal.isClosedMap _ hU₀clop.isClosed
        have hcompl_eq : closure G \ U' = (Subtype.val '' U₀ᶜ) ∪ (closure G ∩ closure H) := by
          ext z
          constructor
          · rintro ⟨hzG, hzU'⟩
            by_cases hzH : z ∈ H
            · exact Or.inr ⟨hzG, subset_closure hzH⟩
            · refine Or.inl ⟨⟨z, hzG, hzH⟩, fun hzU₀ ↦ hzU' ⟨⟨z, hzG, hzH⟩, hzU₀, rfl⟩, rfl⟩
          · rintro (⟨y, hyU₀, rfl⟩ | ⟨hzG, hzH⟩)
            · refine ⟨y.property.1, ?_⟩
              rintro ⟨y', hy'U₀, hyy'⟩
              exact hyU₀ ((Subtype.ext hyy') ▸ hy'U₀)
            · refine ⟨hzG, ?_⟩
              rintro ⟨y, hyU₀, hyz⟩
              exact disjoint_left.mp hU₀B hyU₀ (Or.inr ⟨hyz.symm ▸ hzG, hyz.symm ▸ hzH⟩)
        have hcompl_cl : IsClosed (closure G \ U') := by
          rw [hcompl_eq]
          exact (hCc.isClosedEmbedding_subtypeVal.isClosedMap _ hU₀clop.isOpen.isClosed_compl).union
            (isClosed_closure.inter isClosed_closure)
        let U : Set (closure G) := Subtype.val ⁻¹' U'
        have hU_compl : Uᶜ = Subtype.val ⁻¹' (closure G \ U') := by
          ext ⟨z, hzG⟩
          simp [U]
        refine ⟨U, ⟨hU'_cl.preimage continuous_subtype_val, isClosed_compl_iff.mp ?_⟩, ?_, ?_⟩
        · rw [hU_compl]
          exact hcompl_cl.preimage continuous_subtype_val
        · intro a ha
          have haA : (a : X) ∈ As := ⟨a, ha, rfl⟩
          have haH : (a : X) ∉ H := fun h ↦ disjoint_left.mp hHA_disj haA (subset_closure h)
          exact ⟨⟨a.val, a.property, haH⟩, hAU₀ haA, rfl⟩
        · refine disjoint_left.mpr fun b hbU hbB ↦ ?_
          obtain ⟨y, hyU₀, hyb⟩ := hbU
          have hbB2 : (y : X) ∈ B2 := Or.inl (hyb.symm ▸ ⟨b, hbB, rfl⟩)
          exact disjoint_left.mp hU₀B hyU₀ hbB2
      intro A' B' hA' hB' hA'B'
      by_cases hpA' : p ∈ (Subtype.val '' A' : Set X)
      · have hpB' : p ∉ (Subtype.val '' B' : Set X) := fun hpB' ↦
          disjoint_left.mp (Set.disjoint_image_of_injective Subtype.val_injective hA'B') hpA' hpB'
        obtain ⟨V, hVclop, hBV, hVA⟩ := hsep_notMem hB' hA' hA'B'.symm hpB'
        exact ⟨Vᶜ, hVclop.compl, fun a ha haV ↦ disjoint_left.mp hVA haV ha,
          disjoint_left.mpr fun b hbVc hbB ↦ hbVc (hBV hbB)⟩
      · exact hsep_notMem hA' hB' hA'B' hpA'
    exact hpK ⟨G, hGo, hpG, hGu⟩
  have hOuniv : ∀ x ∈ (univ : Set X), x ∈ O := fun x _ ↦ by
    by_contra hxK
    exact (eq_empty_iff_forall_notMem.mp hKempty) x hxK
  have hXu : IsUltranormal (univ : Set X) := isUltranormal_closed_subset_loc isClosed_univ hOuniv
  have hXu' : IsUltranormal X :=
    isUltranormal_of_isClosedEmbedding (Homeomorph.Set.univ X).symm.isClosedEmbedding hXu
  exact hXu' hA hB hAB

/-- **Telgársky's theorem.** Every paracompact Hausdorff scattered space is zero-dimensional. -/
theorem zeroDimensionalSpace_of_paracompactSpace_of_t2Space_of_scatteredSpace
    [ParacompactSpace X] [T2Space X] [ScatteredSpace X] : ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.isOpen) fun x V hx hVo ↦ ?_
  obtain ⟨U, hUclop, hxU, hUV⟩ :=
    exists_isClopen_separator_of_paracompactSpace_of_t2Space_of_scatteredSpace
      isClosed_singleton hVo.isClosed_compl
      (disjoint_singleton_left.mpr (not_not.mpr hx))
  refine ⟨U, hUclop, hxU (mem_singleton x), fun y hy ↦ by_contra fun hyV ↦
    disjoint_left.mp hUV hy hyV⟩

end TopologyByExample
