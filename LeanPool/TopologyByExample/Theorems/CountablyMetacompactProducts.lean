/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Compact factors and countable metacompactness

The decreasing-closed-set criterion has a converse obtained by finite
intersections of open envelopes. Projection over a compact factor preserves
closedness and decreasing null intersections, so countable metacompactness
passes to products with compact spaces. No separation axiom is needed.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

/-- Open envelopes of decreasing closed null sequences imply countable metacompactness. -/
theorem countablyMetacompactSpace_of_open_envelopes
    {X : Type*} [TopologicalSpace X]
    (henv : ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → Antitone F → (⋂ n, F n) = ∅ →
      ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n) ∧ (⋂ n, G n) = ∅) :
    CountablyMetacompactSpace X := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, by simp, hU, fun _ ↦ Set.toFinite _, by simp⟩
  obtain ⟨u, rfl⟩ := hUc.exists_eq_range hn
  have hu i := hUo (u i) (mem_range_self i)
  have hex (x : X) : ∃ i, x ∈ u i := by
    simpa only [sUnion_range, mem_iUnion] using (hU ▸ mem_univ x : x ∈ ⋃₀ range u)
  let F (n : ℕ) := (⋃ i ≤ n, u i)ᶜ
  have hFc n : IsClosed (F n) :=
    (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hu i).isClosed_compl
  have hFm : Antitone F := by
    intro n m hnm
    apply compl_subset_compl.mpr
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hi.trans hnm, hxi⟩
  have hF : (⋂ n, F n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i, hi⟩ := hex x
    exact (mem_iInter.mp hx i) (mem_iUnion₂.mpr ⟨i, le_rfl, hi⟩)
  obtain ⟨G, hGo, hFG, hG⟩ := henv F hFc hFm hF
  let W (n : ℕ) := u n ∩ ⋂ i ∈ Finset.range n, G i
  refine ⟨range W, forall_mem_range.mpr (fun n ↦
    (hu n).inter (isOpen_biInter_finset fun i _ ↦ hGo i)), ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro x
    let n := Nat.find (hex x)
    apply mem_sUnion_of_mem (t := W n) ?_ (mem_range_self n)
    refine ⟨Nat.find_spec (hex x), mem_iInter₂.mpr fun i hi ↦ hFG i ?_⟩
    intro hxi
    obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hxi
    exact (Nat.find_min' (hex x) hxj).not_gt (hji.trans_lt (Finset.mem_range.mp hi))
  · intro x
    have hnot : ¬∀ i, x ∈ G i := fun h ↦ by
      have hx : x ∈ ⋂ i, G i := mem_iInter.mpr h
      simp only [hG, notMem_empty] at hx
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply ((finite_Iic i).image W).subset
    rintro _ ⟨⟨_, n, rfl⟩, hxn, rfl⟩
    refine ⟨n, mem_Iic.mpr (le_of_not_gt fun hin ↦ ?_), rfl⟩
    exact hi (mem_iInter₂.mp hxn.2 i (Finset.mem_range.mpr hin))
  · rintro _ ⟨n, rfl⟩
    exact ⟨u n, mem_range_self _, inter_subset_left⟩

/-- Products with compact spaces preserve countable metacompactness. -/
theorem countablyMetacompactSpace_prod_compact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CountablyMetacompactSpace X] [CompactSpace Y] : CountablyMetacompactSpace (X × Y) := by
  apply countablyMetacompactSpace_of_open_envelopes
  intro F hFc hFm hF
  let P (n : ℕ) : Set X := Prod.fst '' F n
  have hPc n : IsClosed (P n) := isClosedMap_fst_of_compactSpace _ (hFc n)
  have hPm : Antitone P := fun _ _ h ↦ image_mono (hFm h)
  have hP : (⋂ n, P n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    let K (n : ℕ) : Set Y := (fun y ↦ (x, y)) ⁻¹' F n
    have hKc n : IsClosed (K n) := (hFc n).preimage (continuous_const.prodMk continuous_id)
    have hKn n : (K n).Nonempty := by
      obtain ⟨p, hp, hpx⟩ := mem_iInter.mp hx n
      refine ⟨p.2, ?_⟩
      change (x, p.2) ∈ F n
      simpa only [← hpx, Prod.eta] using hp
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n ↦ preimage_mono (hFm (Nat.le_succ n))) hKn (hKc 0).isCompact hKc
    have hxy : (x,y) ∈ ⋂ n, F n := mem_iInter.mpr fun n ↦ mem_iInter.mp hy n
    simp only [hF, notMem_empty] at hxy
  obtain ⟨G, hGo, hPG, hG⟩ := exists_open_supersets_of_countablyMetacompactSpace P hPc hPm hP
  refine ⟨fun n ↦ Prod.fst ⁻¹' G n, fun n ↦ (hGo n).preimage continuous_fst,
    fun n p hp ↦ hPG n (mem_image_of_mem Prod.fst hp), ?_⟩
  rw [← preimage_iInter, hG, preimage_empty]

/-- A compact first factor also preserves countable metacompactness. -/
theorem countablyMetacompactSpace_compact_prod
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CountablyMetacompactSpace Y] : CountablyMetacompactSpace (X × Y) :=
  (TopologyByExample.Homeomorph.countablyMetacompactSpace_iff
    (Homeomorph.prodComm Y X)).mp countablyMetacompactSpace_prod_compact

end TopologyByExample
