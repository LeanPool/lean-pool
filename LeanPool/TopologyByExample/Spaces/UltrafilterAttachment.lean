/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Irreducible
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Attaching a free ultrafilter to a distinguished subset

The natural numbers carry a free ultrafilter. Each open set meeting the natural
numbers or the distinguished subset of the base has large trace on the natural numbers.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology

namespace TopologyByExample

/-- Adjoin a copy of the naturals to a space, attaching it along a distinguished subset. -/
def UltrafilterCap {D : Type*} (_K : Set D) := ℕ ⊕ D

namespace UltrafilterCap

variable {D : Type*} {K : Set D}

/-- The points carrying the free ultrafilter topology. -/
def natPt (n : ℕ) : UltrafilterCap K := Sum.inl n

/-- The closed copy of the base. -/
def basePt (d : D) : UltrafilterCap K := Sum.inr d

/-- The points at which open neighbourhoods must have large natural-number trace. -/
def attached : UltrafilterCap K → Prop := Sum.elim (fun _ ↦ True) (· ∈ K)

/-- The cap topology. -/
instance [TopologicalSpace D] : TopologicalSpace (UltrafilterCap K) where
  IsOpen U := IsOpen (basePt ⁻¹' U) ∧
    ∀ x ∈ U, attached x → natPt ⁻¹' U ∈ hyperfilter ℕ
  isOpen_univ := ⟨isOpen_univ, fun _ _ _ ↦ univ_mem⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1,
    fun x hx ha ↦ inter_mem (hU.2 x hx.1 ha) (hV.2 x hx.2 ha)⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion (fun U hU ↦ (hS U hU).1)
    · rintro x ⟨U, hU, hx⟩ ha
      exact mem_of_superset ((hS U hU).2 x hx ha) (preimage_mono (subset_sUnion_of_mem hU))

private theorem base_inj : Function.Injective (basePt (K := K)) := Sum.inr_injective

private theorem nat_inj : Function.Injective (natPt (K := K)) := Sum.inl_injective

@[simp] private theorem nat_pre_base_image (s : Set D) :
    natPt ⁻¹' (basePt (K := K) '' s) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro n ⟨d, _, he⟩
  exact Sum.inr_ne_inl he

@[simp] private theorem base_pre_nat_image (s : Set ℕ) :
    basePt ⁻¹' (natPt (K := K) '' s) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro d ⟨n, _, he⟩
  exact Sum.inl_ne_inr he

variable [TopologicalSpace D]

/-- The two tests for openness in the cap topology. -/
theorem isOpen_iff {U : Set (UltrafilterCap K)} : IsOpen U ↔
    IsOpen (basePt ⁻¹' U) ∧ ∀ x ∈ U, attached x → natPt ⁻¹' U ∈ hyperfilter ℕ := Iff.rfl

/-- A large natural-number trace and an open base trace suffice for openness. -/
theorem isOpen_of_large {U : Set (UltrafilterCap K)} (hb : IsOpen (basePt ⁻¹' U))
    (hn : natPt ⁻¹' U ∈ hyperfilter ℕ) : IsOpen U :=
  ⟨hb, fun _ _ _ ↦ hn⟩

instance : Nonempty (UltrafilterCap K) := ⟨natPt 0⟩

instance : Nontrivial (UltrafilterCap K) :=
  ⟨natPt 0, natPt 1, fun e ↦ Nat.zero_ne_one (nat_inj e)⟩

/-- The cap is T₁ when its base is. -/
instance [T1Space D] : T1Space (UltrafilterCap K) where
  t1 x := by
    apply isOpen_compl_iff.mp
    apply isOpen_of_large
    · exact ((finite_singleton x).preimage base_inj.injOn).isClosed.isOpen_compl
    · exact hyperfilter_le_cofinite ((finite_singleton x).preimage nat_inj.injOn).compl_mem_cofinite

/-- The base embeds as a closed subspace. -/
theorem isClosedEmbedding_basePt : IsClosedEmbedding (basePt (K := K)) := by
  apply IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  refine ⟨continuous_def.mpr (fun U hU ↦ (isOpen_iff.mp hU).1), Sum.inr_injective, ?_⟩
  intro C hC
  apply isOpen_compl_iff.mp
  apply isOpen_of_large
  · rw [preimage_compl, preimage_image_eq _ base_inj]
    exact hC.isOpen_compl
  · rw [preimage_compl, nat_pre_base_image, compl_empty]
    exact univ_mem

/-- A large subset of the natural-number part is hyperconnected. -/
theorem isPreirreducible_nat_image {a : Set ℕ} (ha : a ∈ hyperfilter ℕ) :
    IsPreirreducible (natPt (K := K) '' a) := by
  rintro U V hU hV ⟨_, ⟨i, _, rfl⟩, hi⟩ ⟨_, ⟨j, _, rfl⟩, hj⟩
  obtain ⟨n, hn, hnU, hnV⟩ := Ultrafilter.nonempty_of_mem
    (inter_mem ha (inter_mem ((isOpen_iff.mp hU).2 _ hi trivial)
      ((isOpen_iff.mp hV).2 _ hj trivial)))
  exact ⟨_, mem_image_of_mem _ hn, hnU, hnV⟩

/-- Every puncture contains a nondegenerate preconnected subset of the natural-number part. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint (UltrafilterCap K) := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_point
  let s : Set ℕ := natPt ⁻¹' ({p}ᶜ : Set (UltrafilterCap K))
  have hfin : (natPt ⁻¹' ({p} : Set (UltrafilterCap K))).Finite :=
    (finite_singleton p).preimage Sum.inl_injective.injOn
  have hs : s ∈ hyperfilter ℕ := hyperfilter_le_cofinite hfin.compl_mem_cofinite
  have hsub := hp (natPt '' s) (image_preimage_subset _ _)
    (isPreirreducible_nat_image hs).isPreconnected
  have hi : s.Infinite := hfin.infinite_compl
  obtain ⟨i, hi, j, hj, hne⟩ := hi.nontrivial
  exact hne (Sum.inl.inj (hsub (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)))

/-- A connected set with small natural-number trace has at most one point. -/
theorem subsingleton_of_small [T1Space D] [TotallyDisconnectedSpace D]
    {s : Set (UltrafilterCap K)} (hs : IsPreconnected s) (hsmall : natPt ⁻¹' s ∉ hyperfilter ℕ) :
    s.Subsingleton := by
  classical
  by_cases h : ∃ n, natPt n ∈ s
  · obtain ⟨n, hn⟩ := h
    let a := insert n (natPt ⁻¹' s)ᶜ
    let u : Set (UltrafilterCap K) := natPt '' a
    have hu : IsOpen u := by
      apply isOpen_of_large
      · simp [u]
      · change natPt ⁻¹' (natPt '' a) ∈ _
        rw [preimage_image_eq _ nat_inj]
        exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hsmall) (subset_insert _ _)
    apply (subsingleton_singleton (a := natPt n)).anti
    intro x hx
    by_contra hxn
    have hcov : s ⊆ u ∪ ({natPt n}ᶜ : Set (UltrafilterCap K)) := by
      intro y _
      by_cases he : y = natPt n
      · exact Or.inl (he ▸ mem_image_of_mem _ (mem_insert n _))
      · exact Or.inr he
    obtain ⟨_, hz, ⟨m, hm, rfl⟩, hmn⟩ :=
      hs _ _ hu isOpen_compl_singleton hcov ⟨_, hn, mem_image_of_mem _ (mem_insert n _)⟩
        ⟨x, hx, hxn⟩
    exact hm.elim (fun e ↦ hmn (congrArg natPt e)) (fun e ↦ e hz)
  · have hsub : s ⊆ range basePt := by
      rintro (n | d) hx
      · exact (h ⟨n, hx⟩).elim
      · exact mem_range_self d
    have he := image_preimage_eq_of_subset hsub
    rw [← he] at hs ⊢
    exact ((isClosedEmbedding_basePt.isInducing.isPreconnected_image.mp hs).subsingleton).image _

/-- Preconnected caps over totally disconnected T₁ bases are biconnected. -/
theorem biconnectedSpace [T1Space D] [TotallyDisconnectedSpace D]
    (hc : PreconnectedSpace (UltrafilterCap K)) : BiconnectedSpace (UltrafilterCap K) where
  toPreconnectedSpace := hc
  partition_subsingleton s t hs ht hd _ := by
    by_cases h : natPt ⁻¹' s ∈ hyperfilter ℕ
    · right
      apply subsingleton_of_small ht
      intro ht'
      obtain ⟨n, hn, hn'⟩ := Ultrafilter.nonempty_of_mem (inter_mem h ht')
      exact disjoint_left.mp hd hn hn'
    · exact Or.inl (subsingleton_of_small hs h)

end UltrafilterCap

end TopologyByExample
