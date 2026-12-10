/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTreeBasic
public import LeanPool.TopologyByExample.Spaces.HewittBands
public import LeanPool.TopologyByExample.Theorems.PerfectMetacompact

/-!
# Closed covers of the bridge tree

A closed part of the ordinary points of the bridge gives a closed disjoint sum of
copies in the tree, one for each parent. Countably many such sums cover the children.
The same argument applied inside an open set expresses it as a countable union of
closed sets when the seed is perfectly normal.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open TopologyByExample.BiconnectedBridge

namespace TopologyByExample.BiconnectedBridgeTree

variable {B : Type} [TopologicalSpace B]

private def ordinary : Set Space := ({neg} ∪ range topPt)ᶜ

private theorem ordinary_open : IsOpen ordinary := by
  have h : IsClosed (range topPt) := by simpa using isClosed_topPts univ
  exact (isClosed_singleton.union h).isOpen_compl

private theorem ordinary_iff {x : Space} : x ∈ ordinary ↔ x ≠ neg ∧ ∀ n, x ≠ topPt n := by
  simp [ordinary, ne_comm]

private def band (K : BiconnectedBridgeTree B → Set Space) : Set (BiconnectedBridgeTree B) :=
  {x | match x with
    | .child w p => p.val ∈ K w
    | _ => False}

private theorem closed_band {K : BiconnectedBridgeTree B → Set Space}
    (hc : ∀ w, IsClosed (K w)) (ho : ∀ w, K w ⊆ ordinary) : IsClosed (band K) := by
  classical
  apply isClosed_iff.mpr
  refine ⟨isClosed_empty, fun w ↦ ?_⟩
  have he : copy w ⁻¹' band K = K w ∪ (if w ∈ band K then {neg} else ∅) := by
    ext x
    rcases bridge_cases x with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩
    · have hn : neg ∉ K w := fun hk ↦ (ordinary_iff.mp (ho w hk)).1 rfl
      by_cases h : w ∈ band K <;> simp [h, hn]
    · have hn : topPt n ∉ K w := fun hk ↦ (ordinary_iff.mp (ho w hk)).2 n rfl
      have ha : apex n ∉ band K := id
      by_cases h : w ∈ band K <;> simp [h, hn, ha, topPt_ne_neg]
    · rw [mem_preimage, copy_ord]
      change p.val ∈ K w ↔ _
      by_cases h : w ∈ band K <;> simp [h, p.property.1]
  rw [he]
  split <;> first | exact (hc w).union isClosed_singleton | simpa using hc w

private theorem exists_closed_in_open {Y : Type*} [TopologicalSpace Y] [PerfectlyNormalSpace Y]
    {s : Set Y} (h : IsOpen s) : ∃ K : ℕ → Set Y, (∀ n, IsClosed (K n)) ∧ s = ⋃ n, K n := by
  obtain ⟨G, hG, he⟩ := isGδ_iff_eq_iInter_nat.mp h.isClosed_compl.isGδ
  exact ⟨fun n ↦ (G n)ᶜ, fun n ↦ (hG n).isClosed_compl, by rw [← compl_iInter, ← he, compl_compl]⟩

private def bandMap (K : Set Space) (ho : K ⊆ ordinary)
    (v : Σ _ : BiconnectedBridgeTree B, K) : BiconnectedBridgeTree B :=
  child v.1 ⟨v.2.val, ordinary_iff.mp (ho v.2.property)⟩

private theorem closedEmbedding_bandMap {K : Set Space} (hc : IsClosed K) (ho : K ⊆ ordinary) :
    IsClosedEmbedding (bandMap (B := B) K ho) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · apply continuous_sigma
    intro w
    convert (continuous_copy w).comp (continuous_subtype_val (p := (· ∈ K))) using 1
    funext x
    exact (copy_ord w ⟨x.val, ordinary_iff.mp (ho x.property)⟩).symm
  · rintro ⟨w, x⟩ ⟨v, y⟩ h
    obtain ⟨rfl, he⟩ := BiconnectedBridgeTree.child.inj h
    have hxy : x = y := Subtype.ext (congrArg (fun z : Ord ↦ z.val) he)
    cases hxy
    rfl
  · intro s hs
    let F (w : BiconnectedBridgeTree B) : Set Space :=
      ((↑) : K → Space) '' ((fun x : K ↦ (⟨w, x⟩ : Σ _ : BiconnectedBridgeTree B, K)) ⁻¹' s)
    have hF (w) : IsClosed (F w) := hc.isClosedEmbedding_subtypeVal.isClosedMap _
      (hs.preimage continuous_sigmaMk)
    have hFK (w) : F w ⊆ K := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    have he : bandMap K ho '' s = band F := by
      ext x
      constructor
      · rintro ⟨⟨w, y⟩, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      · cases x with
        | base => intro h; exact False.elim h
        | apex => intro h; exact False.elim h
        | child w p =>
          rintro ⟨y, hy, he⟩
          exact ⟨⟨w,y⟩, hy, congrArg (child w) (Subtype.ext he)⟩
    rw [he]
    exact closed_band hF fun w ↦ (hFK w).trans ho

/-- Countable metacompactness passes from the seed to the whole bridge tree. -/
theorem countablyMetacompactSpace [CountablyMetacompactSpace B] :
    CountablyMetacompactSpace (BiconnectedBridgeTree B) := by
  classical
  obtain ⟨K, hc, hk⟩ := exists_closed_in_open ordinary_open
  have ho n : K n ⊆ ordinary := hk ▸ subset_iUnion K n
  let Kmap (n : ℕ) := bandMap (B := B) (K n) (ho n)
  let C : ℕ → Set (BiconnectedBridgeTree B)
    | 0 => range base
    | 1 => range apex
    | n + 2 => range (Kmap n)
  refine countablyMetacompactSpace_of_countable_closed_cover C ?_ ?_ ?_
  · intro n
    match n with
    | 0 => exact isClosedEmbedding_base.isClosed_range
    | 1 => simpa using isClosed_apex_image (B := B) univ
    | n + 2 => exact (closedEmbedding_bandMap (B := B) (hc n) (ho n)).isClosed_range
  · apply eq_univ_of_forall
    intro x
    apply mem_iUnion.mpr
    cases x with
    | apex n => exact ⟨1,n,rfl⟩
    | base b => exact ⟨0,b,rfl⟩
    | child w p =>
      have hp : p.val ∈ ordinary := ordinary_iff.mpr p.property
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hk ▸ hp)
      exact ⟨n+2, ⟨w, ⟨p.val,hn⟩⟩, rfl⟩
  · intro n
    match n with
    | 0 => exact (Homeomorph.countablyMetacompactSpace_iff
        isClosedEmbedding_base.isEmbedding.toHomeomorph).mp inferInstance
    | 1 =>
      change CountablyMetacompactSpace (range (apex (B := B)))
      have : T1Space (range (apex (B := B))) := by
        constructor
        rintro ⟨x,n,rfl⟩
        have hs : IsClosed ({apex n} : Set (BiconnectedBridgeTree B)) := by
          simpa using isClosed_apex_image (B := B) {n}
        convert hs.preimage (continuous_subtype_val (p := (· ∈ range (apex (B := B))))) using 1
        ext y
        exact Subtype.ext_iff
      have : Countable (range (apex (B := B))) := (countable_range _).to_subtype
      apply countablyMetacompactSpace_of_closed_gdelta
      intro F _
      simpa using (Set.to_countable Fᶜ).isGδ_compl
    | n + 2 =>
      apply (Homeomorph.countablyMetacompactSpace_iff
        (closedEmbedding_bandMap (B := B) (hc n) (ho n)).isEmbedding.toHomeomorph).mp
      have : CountablyMetacompactSpace Space :=
        countablyMetacompactSpace_of_closed_gdelta fun _ h ↦ h.isGδ
      exact countablyMetacompactSpace_sigma fun _ ↦
        (hc n).isClosedEmbedding_subtypeVal.countablyMetacompactSpace

/-- Every closed subset of the bridge tree is a Gδ when the seed is perfectly normal. -/
theorem closed_gdelta [PerfectlyNormalSpace B] {s : Set (BiconnectedBridgeTree B)}
    (hs : IsClosed s) : IsGδ s := by
  classical
  let O := sᶜ
  have hO : IsOpen O := hs.isOpen_compl
  obtain ⟨D, hD, hd⟩ := exists_closed_in_open (hO.preimage continuous_base)
  choose K hK hk using fun w : BiconnectedBridgeTree B ↦
    exists_closed_in_open ((hO.preimage (continuous_copy w)).inter ordinary_open)
  let A : Set (BiconnectedBridgeTree B) := apex '' (apex ⁻¹' O)
  have hA : IsClosed A := isClosed_apex_image _
  let F (n : ℕ) : Set (BiconnectedBridgeTree B) := (base '' D n) ∪ A ∪ band (fun w ↦ K w n)
  have hF n : IsClosed (F n) :=
    ((isClosedEmbedding_base.isClosedMap _ (hD n)).union hA).union
      (closed_band (fun w ↦ hK w n) fun w ↦ (subset_iUnion (K w) n).trans
        ((hk w) ▸ inter_subset_right))
  have he : O = ⋃ n, F n := by
    ext x
    constructor
    · intro hx
      apply mem_iUnion.mpr
      cases x with
      | apex n => exact ⟨0, Or.inl (Or.inr ⟨n,hx,rfl⟩)⟩
      | base b =>
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hd ▸ (show b ∈ base ⁻¹' O from hx))
        exact ⟨n, Or.inl (Or.inl ⟨b,hn,rfl⟩)⟩
      | child w p =>
        have hp : p.val ∈ copy w ⁻¹' O ∩ ordinary := ⟨by simpa using hx,
          ordinary_iff.mpr p.property⟩
        obtain ⟨n,hn⟩ := mem_iUnion.mp (hk w ▸ hp)
        exact ⟨n, Or.inr hn⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      rcases hn with ((⟨b,hb,rfl⟩ | ⟨i,hi,rfl⟩) | h)
      · change b ∈ base ⁻¹' O
        rw [hd]
        exact mem_iUnion.mpr ⟨n,hb⟩
      · exact hi
      · cases x with
        | apex => exact False.elim h
        | base => exact False.elim h
        | child w p =>
          have hp : p.val ∈ copy w ⁻¹' O ∩ ordinary := (hk w).symm ▸ mem_iUnion.mpr ⟨n,h⟩
          simpa using hp.1
  have h := IsGδ.iInter_of_isOpen fun n ↦ (hF n).isOpen_compl
  rwa [← compl_iUnion, ← he, compl_compl] at h

end TopologyByExample.BiconnectedBridgeTree
