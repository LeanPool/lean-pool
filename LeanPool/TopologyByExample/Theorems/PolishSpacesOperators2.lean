/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PolishSpacesOperators

/-!
# Additional operator transfer theorems for the Polish spaces study

This file extends `TopologyByExample.Theorems.PolishSpacesOperators` with:

* Symmetric (swapped-summand) variants of the invariant-summand `sum` theorems.
* Local-compactness and total-disconnectedness mismatch non-homogeneity for `X ⊕ Y`.
* Product theorems for `¬HasCountableDispersionSet`, `HasCountableDispersionSet`,
  `¬HomogeneousSpace`, `¬CountableDenseHomogeneousSpace`, and `CountableDenseHomogeneousSpace`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.PolishSpaces

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Symmetric `sum` transfer theorems -/

/-- Swapped-summand CDH transfer for a crowded space and a discrete space. -/
theorem sum_cdh_iff_of_noIsolatedPoint_discrete [SeparableSpace X] [SeparableSpace Y]
    (hX : ¬HasIsolatedPoint X) [DiscreteTopology Y] :
    CountableDenseHomogeneousSpace (X ⊕ Y) ↔
      CountableDenseHomogeneousSpace X ∧ CountableDenseHomogeneousSpace Y := by
  rw [Homeomorph.countableDenseHomogeneousSpace_iff (Homeomorph.sumComm X Y),
    sum_cdh_iff_of_discrete_noIsolatedPoint hX, and_comm]

/-- Swapped-summand rigidity transfer for a crowded space and a discrete space. -/
theorem sum_rigid_iff_of_noIsolatedPoint_discrete (hX : ¬HasIsolatedPoint X) [DiscreteTopology Y] :
    RigidSpace (X ⊕ Y) ↔ RigidSpace X ∧ RigidSpace Y := by
  rw [Homeomorph.rigidSpace_iff (Homeomorph.sumComm X Y),
    sum_rigid_iff_of_discrete_noIsolatedPoint hX, and_comm]

/-- Swapped-summand CDH transfer for a nowhere locally compact and a locally compact space. -/
theorem sum_cdh_iff_of_nowhereLocallyCompact_locallyCompact [SeparableSpace X] [SeparableSpace Y]
    [NowhereLocallyCompactSpace X] [LocallyCompactSpace Y] :
    CountableDenseHomogeneousSpace (X ⊕ Y) ↔
      CountableDenseHomogeneousSpace X ∧ CountableDenseHomogeneousSpace Y := by
  rw [Homeomorph.countableDenseHomogeneousSpace_iff (Homeomorph.sumComm X Y),
    sum_cdh_iff_of_locallyCompact_nowhereLocallyCompact, and_comm]

/-- Swapped-summand rigidity transfer for a nowhere locally compact and a locally compact space. -/
theorem sum_rigid_iff_of_nowhereLocallyCompact_locallyCompact
    [NowhereLocallyCompactSpace X] [LocallyCompactSpace Y] :
    RigidSpace (X ⊕ Y) ↔ RigidSpace X ∧ RigidSpace Y := by
  rw [Homeomorph.rigidSpace_iff (Homeomorph.sumComm X Y),
    sum_rigid_iff_of_locallyCompact_nowhereLocallyCompact, and_comm]

/-- Disjoint sum of nonempty nowhere locally compact and locally compact spaces is not
homogeneous. -/
theorem sum_not_homogeneous_of_nowhereLocallyCompact_locallyCompact [Nonempty X] [Nonempty Y]
    [NowhereLocallyCompactSpace X] [LocallyCompactSpace Y] : ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  have _ : HomogeneousSpace (Y ⊕ X) :=
    (Homeomorph.homogeneousSpace_iff (Homeomorph.sumComm X Y)).1 inferInstance
  exact sum_not_homogeneous_of_locallyCompact_nowhereLocallyCompact (X := Y) (Y := X) inferInstance

/-- Swapped-summand CDH transfer for a totally disconnected and a nontrivial connected space. -/
theorem sum_cdh_iff_of_totallyDisconnected_connected_nontrivial [SeparableSpace X]
    [SeparableSpace Y] [TotallyDisconnectedSpace X] [PreconnectedSpace Y] [Nontrivial Y] :
    CountableDenseHomogeneousSpace (X ⊕ Y) ↔
      CountableDenseHomogeneousSpace X ∧ CountableDenseHomogeneousSpace Y := by
  rw [Homeomorph.countableDenseHomogeneousSpace_iff (Homeomorph.sumComm X Y),
    sum_cdh_iff_of_connected_nontrivial_totallyDisconnected, and_comm]

/-- Swapped-summand rigidity transfer for a totally disconnected and a nontrivial connected
space. -/
theorem sum_rigid_iff_of_totallyDisconnected_connected_nontrivial
    [TotallyDisconnectedSpace X] [PreconnectedSpace Y] [Nontrivial Y] :
    RigidSpace (X ⊕ Y) ↔ RigidSpace X ∧ RigidSpace Y := by
  rw [Homeomorph.rigidSpace_iff (Homeomorph.sumComm X Y),
    sum_rigid_iff_of_connected_nontrivial_totallyDisconnected, and_comm]

/-- Disjoint sum of a nonempty totally disconnected and a nontrivial connected space is not
homogeneous. -/
theorem sum_not_homogeneous_of_totallyDisconnected_connected_nontrivial
    [Nonempty X] [TotallyDisconnectedSpace X] [PreconnectedSpace Y] [Nontrivial Y] :
    ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  have _ : HomogeneousSpace (Y ⊕ X) :=
    (Homeomorph.homogeneousSpace_iff (Homeomorph.sumComm X Y)).1 inferInstance
  exact sum_not_homogeneous_of_connected_nontrivial_totallyDisconnected
    (X := Y) (Y := X) inferInstance

/-- If `X` is nonempty and locally compact while `Y` is not locally compact, then `X ⊕ Y` is not
homogeneous. -/
theorem sum_not_homogeneous_of_locallyCompact_not_locallyCompact [Nonempty X]
    [LocallyCompactSpace X] (hY : ¬LocallyCompactSpace Y) : ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  apply hY
  refine ⟨fun y s hs ↦ ?_⟩
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (Sum.inl (Classical.arbitrary X) : X ⊕ Y) (Sum.inr y)
  have hpre : Sum.inl ⁻¹' (h ⁻¹' (Sum.inr '' s)) ∈ 𝓝 (Classical.arbitrary X) := by
    have hs' : Sum.inr '' s ∈ 𝓝 (Sum.inr y : X ⊕ Y) :=
      IsOpenEmbedding.inr.isOpenMap.image_mem_nhds hs
    exact continuous_inl.continuousAt.preimage_mem_nhds
      (h.continuous.continuousAt.preimage_mem_nhds (by simpa [hh] using hs'))
  obtain ⟨K, hKn, hKsub, hKc⟩ := LocallyCompactSpace.local_compact_nhds _ _ hpre
  refine ⟨Sum.inr ⁻¹' (h '' (Sum.inl '' K)), ?_, ?_, ?_⟩
  · have hmem : h '' (Sum.inl '' K) ∈ 𝓝 (Sum.inr y : X ⊕ Y) := by
      rw [← hh]
      exact h.isOpenMap.image_mem_nhds (IsOpenEmbedding.inl.isOpenMap.image_mem_nhds hKn)
    exact continuous_inr.continuousAt.preimage_mem_nhds hmem
  · rintro z ⟨_, ⟨x, hx, rfl⟩, hEq⟩
    have hx' : h (Sum.inl x) ∈ Sum.inr '' s := hKsub hx
    rw [hEq] at hx'
    obtain ⟨w, hw, hzw⟩ := hx'
    exact Sum.inr_injective hzw ▸ hw
  · have hsub : h '' (Sum.inl '' K) ⊆ range (Sum.inr : Y → X ⊕ Y) := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨w, _, hw⟩ := hKsub hx
      exact ⟨w, hw⟩
    have himg : Sum.inr '' (Sum.inr ⁻¹' (h '' (Sum.inl '' K))) = h '' (Sum.inl '' K) :=
      image_preimage_eq_iff.2 hsub
    exact (IsEmbedding.inr.isInducing.isCompact_iff).2
      (himg ▸ (hKc.image continuous_inl).image h.continuous)

/-- Swapped-summand local-compactness mismatch non-homogeneity for `X ⊕ Y`. -/
theorem sum_not_homogeneous_of_not_locallyCompact_locallyCompact (hX : ¬LocallyCompactSpace X)
    [Nonempty Y] [LocallyCompactSpace Y] : ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  have _ : HomogeneousSpace (Y ⊕ X) :=
    (Homeomorph.homogeneousSpace_iff (Homeomorph.sumComm X Y)).1 inferInstance
  exact sum_not_homogeneous_of_locallyCompact_not_locallyCompact (X := Y) (Y := X) hX inferInstance

/-- If `X` is nonempty and totally disconnected while `Y` is not totally disconnected, then
`X ⊕ Y` is not homogeneous. -/
theorem sum_not_homogeneous_of_totallyDisconnected_not_totallyDisconnected [Nonempty X]
    [TotallyDisconnectedSpace X] (hY : ¬TotallyDisconnectedSpace Y) :
    ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  have hex : ∃ s : Set Y, IsPreconnected s ∧ ¬s.Subsingleton := by
    by_contra hall
    push Not at hall
    exact hY ⟨fun s _ hs ↦ hall s hs⟩
  obtain ⟨s, hsc, hsnot⟩ := hex
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := not_subsingleton_iff.1 hsnot
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (Sum.inr y₁ : X ⊕ Y) (Sum.inl (Classical.arbitrary X))
  have himg : IsPreconnected (h '' (Sum.inr '' s)) :=
    (hsc.image Sum.inr continuous_inr.continuousOn).image h h.continuous.continuousOn
  have hsub : h '' (Sum.inr '' s) ⊆ range Sum.inl := by
    have hcl : IsClopen (range (Sum.inl : X → X ⊕ Y)) := ⟨isClosed_range_inl, isOpen_range_inl⟩
    have hmem : Sum.inl (Classical.arbitrary X) ∈ h '' (Sum.inr '' s) :=
      ⟨Sum.inr y₁, ⟨y₁, hy₁, rfl⟩, hh⟩
    exact (himg.subset_connectedComponent hmem).trans
      (hcl.connectedComponent_subset ⟨Classical.arbitrary X, rfl⟩)
  have hpre : IsPreconnected (Sum.inl ⁻¹' (h '' (Sum.inr '' s))) := by
    have heq : Sum.inl '' (Sum.inl ⁻¹' (h '' (Sum.inr '' s))) = h '' (Sum.inr '' s) :=
      image_preimage_eq_iff.2 hsub
    exact (IsEmbedding.inl.isInducing.isPreconnected_image).1 (heq ▸ himg)
  have hss := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hpre
  obtain ⟨x₁, hx₁⟩ := hsub ⟨Sum.inr y₁, ⟨y₁, hy₁, rfl⟩, rfl⟩
  obtain ⟨x₂, hx₂⟩ := hsub ⟨Sum.inr y₂, ⟨y₂, hy₂, rfl⟩, rfl⟩
  have hx12 : x₁ = x₂ :=
    hss (by
          change Sum.inl x₁ ∈ h '' (Sum.inr '' s)
          rw [hx₁]
          exact ⟨Sum.inr y₁, ⟨y₁, hy₁, rfl⟩, rfl⟩)
      (by
        change Sum.inl x₂ ∈ h '' (Sum.inr '' s)
        rw [hx₂]
        exact ⟨Sum.inr y₂, ⟨y₂, hy₂, rfl⟩, rfl⟩)
  have hEq : h (Sum.inr y₁) = h (Sum.inr y₂) := by rw [← hx₁, ← hx₂, hx12]
  exact hne (Sum.inr_injective (h.injective hEq))

/-- Swapped-summand total-disconnectedness mismatch non-homogeneity for `X ⊕ Y`. -/
theorem sum_not_homogeneous_of_not_totallyDisconnected_totallyDisconnected
    (hX : ¬TotallyDisconnectedSpace X) [Nonempty Y] [TotallyDisconnectedSpace Y] :
    ¬HomogeneousSpace (X ⊕ Y) := by
  intro _
  have _ : HomogeneousSpace (Y ⊕ X) :=
    (Homeomorph.homogeneousSpace_iff (Homeomorph.sumComm X Y)).1 inferInstance
  exact sum_not_homogeneous_of_totallyDisconnected_not_totallyDisconnected
    (X := Y) (Y := X) hX inferInstance

/-! ### Additional `product` transfer theorems -/

private theorem uncountable_of_baire_t1_noIsolatedPoint
    [BaireSpace X] [T1Space X] [Nonempty X] (hnoiso : ¬HasIsolatedPoint X) : ¬Countable X := by
  intro hcnt
  have hdense : ∀ x : X, Dense (({x}ᶜ : Set X)) := by
    intro x
    rw [dense_iff_inter_open]
    intro U hUo hUne
    by_contra hempty
    have hsub : U ⊆ {x} := fun u hu ↦ by
      by_contra hux
      exact hempty ⟨u, hu, hux⟩
    obtain ⟨u, huU⟩ := hUne
    have hux : u = x := hsub huU
    subst hux
    have hEq : U = {u} := Subset.antisymm hsub (singleton_subset_iff.2 huU)
    exact hnoiso ⟨u, hEq ▸ hUo⟩
  have hI : Dense (⋂ x : X, ({x}ᶜ : Set X)) :=
    dense_iInter_of_isOpen (fun x ↦ isClosed_singleton.isOpen_compl) hdense
  have hne : (⋂ x : X, ({x}ᶜ : Set X)).Nonempty := hI.nonempty
  obtain ⟨y, hy⟩ := hne
  exact (mem_iInter.1 hy y) rfl

/-- Product of a crowded nonempty Baire `T₁` space and a non-totally-disconnected space has no
countable dispersion set. -/
theorem prod_not_hasCountableDispersionSet_of_baire_noIsolatedPoint_not_td
    [BaireSpace X] [T1Space X] [Nonempty X] (hnoiso : ¬HasIsolatedPoint X)
    (hY : ¬TotallyDisconnectedSpace Y) : ¬HasCountableDispersionSet (X × Y) := by
  intro hcds
  obtain ⟨D, hDc, hDtd⟩ := HasCountableDispersionSet.exists_set (X := X × Y)
  have hunc : ¬Countable X := uncountable_of_baire_t1_noIsolatedPoint hnoiso
  have hproj : (Prod.fst '' D).Countable := hDc.image Prod.fst
  obtain ⟨x, hx⟩ : ∃ x : X, x ∉ Prod.fst '' D := by
    by_contra hall
    push Not at hall
    have : (univ : Set X).Countable := hproj.mono fun z _ ↦ hall z
    exact hunc (countable_univ_iff.1 this)
  have hex : ∃ s : Set Y, IsPreconnected s ∧ ¬s.Subsingleton := by
    by_contra hall
    push Not at hall
    exact hY ⟨fun s _ hs ↦ hall s hs⟩
  obtain ⟨s, hsc, hsnot⟩ := hex
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := not_subsingleton_iff.1 hsnot
  have hpc : IsPreconnected ((fun y ↦ (x, y)) '' s) :=
    hsc.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hsub : (fun y ↦ (x, y)) '' s ⊆ Dᶜ := by
    rintro _ ⟨y, _, rfl⟩ hmem
    exact hx ⟨(x, y), hmem, rfl⟩
  have hss := hDtd _ hsub hpc
  have hEq := hss ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
  exact hne (congrArg Prod.snd hEq)

/-- Swapped-factor version of `prod_not_hasCountableDispersionSet_of_baire_noIsolatedPoint_not_td`.
-/
theorem prod_not_hasCountableDispersionSet_of_not_td_baire_noIsolatedPoint
    (hX : ¬TotallyDisconnectedSpace X) [BaireSpace Y] [T1Space Y] [Nonempty Y]
    (hnoiso : ¬HasIsolatedPoint Y) : ¬HasCountableDispersionSet (X × Y) := by
  intro _
  have _ : HasCountableDispersionSet (Y × X) :=
    (Homeomorph.hasCountableDispersionSet_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_hasCountableDispersionSet_of_baire_noIsolatedPoint_not_td
    (X := Y) (Y := X) hnoiso hX inferInstance

/-- Product of a countable totally disconnected space and a space with a countable dispersion set
has a countable dispersion set. -/
theorem prod_hasCountableDispersionSet_of_countable_td_cds [Countable X]
    [TotallyDisconnectedSpace X] [HasCountableDispersionSet Y] :
    HasCountableDispersionSet (X × Y) := by
  obtain ⟨D, hDc, hDtd⟩ := HasCountableDispersionSet.exists_set (X := Y)
  refine ⟨(univ : Set X) ×ˢ D, (to_countable _).prod hDc, ?_⟩
  intro s hs hsc p hp q hq
  have h1 : p.1 = q.1 :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
      (hsc.image Prod.fst continuous_fst.continuousOn) ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  have h2 : p.2 = q.2 := by
    have hsub : Prod.snd '' s ⊆ Dᶜ := by
      rintro _ ⟨r, hr, rfl⟩ hrD
      exact hs hr ⟨trivial, hrD⟩
    exact hDtd _ hsub (hsc.image Prod.snd continuous_snd.continuousOn) ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  exact Prod.ext h1 h2

/-- Swapped-factor version of `prod_hasCountableDispersionSet_of_countable_td_cds`. -/
theorem prod_hasCountableDispersionSet_of_cds_countable_td [HasCountableDispersionSet X]
    [Countable Y] [TotallyDisconnectedSpace Y] : HasCountableDispersionSet (X × Y) :=
  (Homeomorph.hasCountableDispersionSet_iff (Homeomorph.prodComm X Y)).2
    prod_hasCountableDispersionSet_of_countable_td_cds

private theorem connectedComponent_prod_of_td_connected
    [TotallyDisconnectedSpace X] [PreconnectedSpace Y] (x : X) (y : Y) :
    connectedComponent (x, y) = ({x} : Set X) ×ˢ (univ : Set Y) := by
  apply Subset.antisymm
  · intro p hp
    have hpc : IsPreconnected (Prod.fst '' connectedComponent (x, y)) :=
      isConnected_connectedComponent.isPreconnected.image Prod.fst continuous_fst.continuousOn
    have hss := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hpc
    have hEq : p.1 = x := hss ⟨p, hp, rfl⟩ ⟨(x, y), mem_connectedComponent, rfl⟩
    exact ⟨hEq, trivial⟩
  · have hpc : IsPreconnected (({x} : Set X) ×ˢ (univ : Set Y)) :=
      isPreconnected_singleton.prod isPreconnected_univ
    exact hpc.subset_connectedComponent ⟨rfl, trivial⟩

private theorem homeomorph_fibre_of_td_connected
    [TotallyDisconnectedSpace X] [PreconnectedSpace Y] (h : (X × Y) ≃ₜ (X × Y))
    (x₁ : X) (y₁ : Y) :
    ∃ g : Y ≃ₜ Y, g y₁ = (h (x₁, y₁)).2 := by
  let x₂ : X := (h (x₁, y₁)).1
  have hcomp : ∀ y : Y, (h (x₁, y)).1 = x₂ := by
    intro y
    have hmem : (x₁, y) ∈ connectedComponent (x₁, y₁) := by
      rw [connectedComponent_prod_of_td_connected]; exact ⟨rfl, trivial⟩
    have himg : h (x₁, y) ∈ connectedComponent (h (x₁, y₁)) :=
      (isConnected_connectedComponent.isPreconnected.image h
        h.continuous.continuousOn).subset_connectedComponent
        ⟨(x₁, y₁), mem_connectedComponent, rfl⟩ ⟨(x₁, y), hmem, rfl⟩
    rw [connectedComponent_prod_of_td_connected] at himg
    exact himg.1
  have hcomp_symm : ∀ y : Y, (h.symm (x₂, y)).1 = x₁ := by
    intro y
    have hmem : (x₂, y) ∈ connectedComponent (h (x₁, y₁)) := by
      rw [connectedComponent_prod_of_td_connected]; exact ⟨rfl, trivial⟩
    have himg : h.symm (x₂, y) ∈ connectedComponent (x₁, y₁) :=
      (isConnected_connectedComponent.isPreconnected.image h.symm
        h.symm.continuous.continuousOn).subset_connectedComponent
        ⟨h (x₁, y₁), mem_connectedComponent, h.symm_apply_apply _⟩ ⟨(x₂, y), hmem, rfl⟩
    rw [connectedComponent_prod_of_td_connected] at himg
    exact himg.1
  let g : Y ≃ₜ Y :=
    { toFun := fun y ↦ (h (x₁, y)).2
      invFun := fun y ↦ (h.symm (x₂, y)).2
      left_inv := fun y ↦ by
        dsimp
        have h1 : (x₂, (h (x₁, y)).2) = h (x₁, y) := Prod.ext (hcomp y).symm rfl
        rw [h1, h.symm_apply_apply]
      right_inv := fun y ↦ by
        dsimp
        have h1 : (x₁, (h.symm (x₂, y)).2) = h.symm (x₂, y) := Prod.ext (hcomp_symm y).symm rfl
        rw [h1, h.apply_symm_apply]
      continuous_toFun :=
        continuous_snd.comp (h.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_invFun := continuous_snd.comp
        (h.symm.continuous.comp (continuous_const.prodMk continuous_id)) }
  exact ⟨g, rfl⟩

/-- Product of a nonempty totally disconnected space and a connected non-homogeneous space is not
homogeneous. -/
theorem prod_not_homogeneous_of_td_connected_not_homogeneous
    [TotallyDisconnectedSpace X] [Nonempty X] [PreconnectedSpace Y]
    (hY : ¬HomogeneousSpace Y) : ¬HomogeneousSpace (X × Y) := by
  intro _
  apply hY
  refine ⟨fun y₁ y₂ ↦ ?_⟩
  let x₀ : X := Classical.arbitrary X
  obtain ⟨h, hh⟩ := HomogeneousSpace.out (x₀, y₁) (x₀, y₂)
  obtain ⟨g, hg⟩ := homeomorph_fibre_of_td_connected h x₀ y₁
  exact ⟨g, by rw [hg, hh]⟩

/-- Swapped-factor version of `prod_not_homogeneous_of_td_connected_not_homogeneous`. -/
theorem prod_not_homogeneous_of_connected_not_homogeneous_td
    [PreconnectedSpace X] (hX : ¬HomogeneousSpace X)
    [TotallyDisconnectedSpace Y] [Nonempty Y] : ¬HomogeneousSpace (X × Y) := by
  intro _
  have _ : HomogeneousSpace (Y × X) :=
    (Homeomorph.homogeneousSpace_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_homogeneous_of_td_connected_not_homogeneous (X := Y) (Y := X) hX inferInstance

/-- Product of a nonempty separable totally disconnected space and a second-countable
connected non-homogeneous space is not countable dense homogeneous. -/
theorem prod_not_cdh_of_td_connected_not_homogeneous
    [TotallyDisconnectedSpace X] [Nonempty X] [SeparableSpace X]
    [PreconnectedSpace Y] [SecondCountableTopology Y]
    (hY : ¬HomogeneousSpace Y) : ¬CountableDenseHomogeneousSpace (X × Y) := by
  intro _
  apply hY
  let orbit : Y → Set Y := fun y ↦ {z : Y | ∃ g : Y ≃ₜ Y, g y = z}
  have horb_open : ∀ y₀ : Y, IsOpen (orbit y₀) := by
    intro y₀
    have hint : (interior (orbit y₀)).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      obtain ⟨D_X, hDXc, hDXd⟩ := exists_countable_dense X
      obtain ⟨B, hBc, _, hBbas⟩ := TopologicalSpace.exists_countable_basis Y
      have hmiss : ∀ U ∈ B, U.Nonempty → ∃ y ∈ U, y ∉ orbit y₀ := by
        intro U hUB hUne
        by_contra hall
        push Not at hall
        have hsub : U ⊆ interior (orbit y₀) :=
          interior_maximal hall (hBbas.isOpen hUB)
        obtain ⟨u, hu⟩ := hUne
        have : u ∈ interior (orbit y₀) := hsub hu
        rw [hempty] at this
        exact this
      classical
      let Bne : Set (Set Y) := {U ∈ B | U.Nonempty}
      let pick : Bne → Y := fun U ↦ (hmiss U.val U.property.1 U.property.2).choose
      let D_Y : Set Y := range pick
      have hDYc : D_Y.Countable := by
        have hBne_sub : Bne ⊆ B := fun _ h ↦ h.1
        have _ : Countable Bne := (hBc.mono hBne_sub).to_subtype
        exact countable_range pick
      have hDYdisj : ∀ y ∈ D_Y, y ∉ orbit y₀ := by
        rintro _ ⟨U, rfl⟩
        exact (hmiss U.val U.property.1 U.property.2).choose_spec.2
      have hDYd : Dense D_Y := by
        rw [dense_iff_inter_open]
        intro W hWo hWne
        obtain ⟨w, hwW⟩ := hWne
        obtain ⟨U, hUB, hwU, hUW⟩ := hBbas.mem_nhds_iff.1 (hWo.mem_nhds hwW)
        let U' : Bne := ⟨U, hUB, ⟨w, hwU⟩⟩
        exact ⟨pick U', hUW (hmiss U hUB ⟨w, hwU⟩).choose_spec.1, ⟨U', rfl⟩⟩
      let x₀ : X := Classical.arbitrary X
      let D₂ : Set (X × Y) := D_X ×ˢ D_Y
      let D₁ : Set (X × Y) := insert (x₀, y₀) D₂
      have hD₂c : D₂.Countable := hDXc.prod hDYc
      have hD₂d : Dense D₂ := hDXd.prod hDYd
      obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂
        (hD₂c.insert _) (hD₂d.mono (subset_insert _ _)) hD₂c hD₂d
      have hmem : h (x₀, y₀) ∈ D₂ := by rw [← hh]; exact ⟨(x₀, y₀), mem_insert _ _, rfl⟩
      obtain ⟨g, hg⟩ := homeomorph_fibre_of_td_connected h x₀ y₀
      exact hDYdisj (h (x₀, y₀)).2 hmem.2 ⟨g, hg⟩
    obtain ⟨z₀, hz₀⟩ := hint
    obtain ⟨U, hUsub, hUo, hz₀U⟩ := mem_interior.1 hz₀
    obtain ⟨g₀, hg₀⟩ := interior_subset hz₀
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨gz, hgz⟩ := hz
    let φ : Y ≃ₜ Y := g₀.symm.trans gz
    refine mem_nhds_iff.2 ⟨φ '' U, ?_, φ.isOpenMap U hUo, ⟨z₀, hz₀U, ?_⟩⟩
    · rintro _ ⟨u, huU, rfl⟩
      obtain ⟨gu, hgu⟩ := hUsub huU
      exact ⟨gu.trans φ, by simp [hgu]⟩
    · change gz (g₀.symm z₀) = z
      rw [← hg₀, g₀.symm_apply_apply, hgz]
  have hall : ∀ y₁ y₂ : Y, y₂ ∈ orbit y₁ := by
    intro y₁ y₂
    have hclopen : IsClopen (orbit y₁) := by
      refine ⟨?_, horb_open y₁⟩
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      refine Filter.mem_of_superset ((horb_open z).mem_nhds ⟨Homeomorph.refl Y, rfl⟩) ?_
      intro w hw hwy₁
      obtain ⟨gw, hgw⟩ := hw
      obtain ⟨g1, hg1⟩ := hwy₁
      refine hz ⟨g1.trans gw.symm, ?_⟩
      change gw.symm (g1 y₁) = z
      rw [hg1, ← hgw, gw.symm_apply_apply]
    have hne : (orbit y₁).Nonempty := ⟨y₁, Homeomorph.refl Y, rfl⟩
    have heq := hclopen.eq_univ hne
    rw [heq]
    trivial
  exact ⟨fun y₁ y₂ ↦ hall y₁ y₂⟩

/-- Swapped-factor version of `prod_not_cdh_of_td_connected_not_homogeneous`. -/
theorem prod_not_cdh_of_connected_not_homogeneous_td
    [PreconnectedSpace X] [SecondCountableTopology X] (hX : ¬HomogeneousSpace X)
    [TotallyDisconnectedSpace Y] [Nonempty Y] [SeparableSpace Y] :
    ¬CountableDenseHomogeneousSpace (X × Y) := by
  intro _
  have _ : CountableDenseHomogeneousSpace (Y × X) :=
    (Homeomorph.countableDenseHomogeneousSpace_iff (Homeomorph.prodComm X Y)).1 inferInstance
  exact prod_not_cdh_of_td_connected_not_homogeneous (X := Y) (Y := X) hX inferInstance

/-- Product of a discrete space and a countable dense homogeneous space is countable
dense homogeneous. -/
theorem prod_cdh_of_discrete_cdh [DiscreteTopology X] [CountableDenseHomogeneousSpace Y] :
    CountableDenseHomogeneousSpace (X × Y) := by
  refine ⟨fun D₁ D₂ hD₁c hD₁d hD₂c hD₂d ↦ ?_⟩
  have hslice_dense : ∀ (D : Set (X × Y)), Dense D → ∀ x : X,
      Dense {y : Y | (x, y) ∈ D} := by
    intro D hD x
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨u, hu⟩ := hUne
    have hopen : IsOpen (({x} : Set X) ×ˢ U) := (isOpen_discrete _).prod hUo
    obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hmem⟩ := (dense_iff_inter_open.1 hD) _ hopen ⟨(x, u), rfl, hu⟩
    rw [mem_singleton_iff] at hx'
    subst hx'
    exact ⟨y', hy', hmem⟩
  have hslice_cnt : ∀ (D : Set (X × Y)), D.Countable → ∀ x : X,
      ({y : Y | (x, y) ∈ D}).Countable := by
    intro D hD x
    have hsub : {y : Y | (x, y) ∈ D} ⊆ Prod.snd '' D := fun y hy ↦ ⟨(x, y), hy, rfl⟩
    exact (hD.image Prod.snd).mono hsub
  choose h hh using fun x : X ↦
    CountableDenseHomogeneousSpace.out _ _ (hslice_cnt D₁ hD₁c x) (hslice_dense D₁ hD₁d x)
      (hslice_cnt D₂ hD₂c x) (hslice_dense D₂ hD₂d x)
  have hcont_fn : ∀ (f : X → Y → Y), (∀ x, Continuous (f x)) →
      Continuous (fun p : X × Y ↦ (p.1, f p.1 p.2)) := by
    intro f hf
    rw [continuous_def]
    intro U hUo
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, y⟩ hxy
    have hpre : IsOpen ((fun y' : Y ↦ (x, f x y')) ⁻¹' U) :=
      hUo.preimage (continuous_const.prodMk (hf x))
    have hbox : IsOpen (({x} : Set X) ×ˢ ((fun y' : Y ↦ (x, f x y')) ⁻¹' U)) :=
      (isOpen_discrete _).prod hpre
    refine Filter.mem_of_superset (hbox.mem_nhds ⟨rfl, hxy⟩) ?_
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    rw [mem_singleton_iff] at hx'
    subst hx'
    exact hy'
  let H : (X × Y) ≃ₜ (X × Y) :=
    { toFun := fun p ↦ (p.1, h p.1 p.2)
      invFun := fun p ↦ (p.1, (h p.1).symm p.2)
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp
      continuous_toFun := hcont_fn (fun x ↦ h x) (fun x ↦ (h x).continuous)
      continuous_invFun := hcont_fn (fun x ↦ (h x).symm) (fun x ↦ (h x).symm.continuous) }
  refine ⟨H, ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨x', y'⟩, hmem, hEq⟩
    have hx : x' = x := congrArg Prod.fst hEq
    have hy : h x' y' = y := congrArg Prod.snd hEq
    subst hx
    have : y ∈ h x' '' {z : Y | (x', z) ∈ D₁} := ⟨y', hmem, hy⟩
    rw [hh x'] at this
    exact this
  · intro hmem
    have : y ∈ h x '' {z : Y | (x, z) ∈ D₁} := by rw [hh x]; exact hmem
    obtain ⟨y', hy', hEq⟩ := this
    exact ⟨(x, y'), hy', Prod.ext rfl hEq⟩

/-- Swapped-factor version of `prod_cdh_of_discrete_cdh`. -/
theorem prod_cdh_of_cdh_discrete [CountableDenseHomogeneousSpace X] [DiscreteTopology Y] :
    CountableDenseHomogeneousSpace (X × Y) :=
  (Homeomorph.countableDenseHomogeneousSpace_iff (Homeomorph.prodComm X Y)).2
    prod_cdh_of_discrete_cdh

end TopologyByExample.PolishSpaces
