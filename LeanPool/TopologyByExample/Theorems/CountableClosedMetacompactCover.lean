/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactDecreasing

/-!
# Countable closed covers by countably metacompact subspaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology TopologicalSpace
namespace TopologyByExample
variable {X : Type*} [TopologicalSpace X]

/-- Countable metacompactness is preserved under countable closed covers. -/
theorem countablyMetacompactSpace_of_countable_closed_cover (C : ℕ → Set X)
    (hc : ∀ k, IsClosed (C k)) (hcover : ⋃ k, C k = univ)
    (hmeta : ∀ k, CountablyMetacompactSpace (C k)) : CountablyMetacompactSpace X := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, by simp, hU, fun _ ↦ Set.toFinite _, by simp⟩
  obtain ⟨u, rfl⟩ := hUc.exists_eq_range hn
  have hu i := hUo (u i) (mem_range_self i)
  have hex (x : X) : ∃ i, x ∈ u i := by
    simpa only [sUnion_range, mem_iUnion] using (hU ▸ mem_univ x : x ∈ ⋃₀ range u)
  let v (n : ℕ) := ⋃ i ≤ n, u i
  have hv n : IsOpen (v n) := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hu i
  have hm : Monotone v := fun _ _ h _ hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hi.trans h, hxi⟩
  have hpieces (k : ℕ) : ∃ K : ℕ → Set X, (∀ n, IsClosed (K n)) ∧
      (∀ n, K n ⊆ v n) ∧ C k ⊆ ⋃ n, K n := by
    let F (n : ℕ) := ((↑) : C k → X) ⁻¹' (v n)ᶜ
    have hempty : ⋂ n, F n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i, hi⟩ := hex x
      exact (mem_iInter.mp hx i) (mem_iUnion₂.mpr ⟨i, le_rfl, hi⟩)
    let _ := hmeta k
    obtain ⟨G, ho, hFG, hG⟩ := exists_open_supersets_of_countablyMetacompactSpace F
      (fun n ↦ (hv n).isClosed_compl.preimage continuous_subtype_val)
      (fun _ _ h ↦ preimage_mono (compl_subset_compl.mpr (hm h))) hempty
    refine ⟨fun n ↦ (↑) '' (G n)ᶜ, fun n ↦ (hc k).isClosedEmbedding_subtypeVal.isClosedMap
      _ (ho n).isClosed_compl, ?_, ?_⟩
    · rintro n _ ⟨y, hy, rfl⟩
      exact by_contra fun hh ↦ hy (hFG n hh)
    · intro x hx
      have h : ¬ ∀ n, (⟨x, hx⟩ : C k) ∈ G n := fun hh ↦
        (eq_empty_iff_forall_notMem.mp hG _) (mem_iInter.mpr hh)
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact mem_iUnion.mpr ⟨i, ⟨⟨x,hx⟩, hi, rfl⟩⟩
  choose K hKc hKv hKC using hpieces
  let L (n : ℕ) := ⋃ k ∈ Finset.Iic n, ⋃ j ∈ Finset.Iic n, K k j
  have hLc n : IsClosed (L n) := isClosed_biUnion_finset fun k _ ↦
    isClosed_biUnion_finset fun j _ ↦ hKc k j
  have hLv n : L n ⊆ v n := by
    intro x hx
    obtain ⟨k, _, j, hj, hxj⟩ := by simpa [L] using hx
    exact hm hj (hKv k j hxj)
  have hL (x : X) : ∃ n, x ∈ L n := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover ▸ mem_univ x : x ∈ ⋃ k, C k)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hKC k hk)
    exact ⟨max k j, by simpa [L] using
      (show ∃ a ≤ max k j, ∃ b ≤ max k j, x ∈ K a b from
        ⟨k, le_max_left .., j, le_max_right .., hj⟩)⟩
  let W (i : ℕ) := u i \ ⋃ j ∈ Finset.range i, L j
  refine ⟨range W, forall_mem_range.mpr (fun i ↦ (hu i).sdiff
    (isClosed_biUnion_finset fun j _ ↦ hLc j)), ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro x
    let i := Nat.find (hex x)
    refine mem_sUnion_of_mem (show x ∈ W i from ⟨Nat.find_spec (hex x), ?_⟩) (mem_range_self i)
    intro hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    obtain ⟨k, hkj, hxk⟩ := mem_iUnion₂.mp (hLv _ hxj)
    exact (Nat.find_min' (hex x) hxk).not_gt (hkj.trans_lt (Finset.mem_range.mp hj))
  · intro x
    obtain ⟨n, hn⟩ := hL x
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply ((finite_Iic n).image W).subset
    rintro _ ⟨⟨_, i, rfl⟩, hxi, rfl⟩
    refine ⟨i, mem_Iic.mpr (le_of_not_gt (fun hi ↦ ?_)), rfl⟩
    exact hxi.2 (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hi, hn⟩)
  · rintro _ ⟨i, rfl⟩
    exact ⟨u i, mem_range_self _, sdiff_subset⟩

end TopologyByExample
