/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Turns.FiniteWordChanges

/-! # Comparing two finite-family corners without charging a label twice -/

@[expose] public section

namespace ART

/-- Two configurations with at most two relevant labels differ by fewer
than 62 periods, unless their literal words coincide. The path goes through
their intersection, so a label common to both configurations is never charged. -/
theorem finite_corner_word_change_bound {ι α : Type*} [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] (S : Finset ι) (word : Finset ι → List α) (d : ℕ)
    (hface : ∀ T ⊆ S, ∀ i ∈ S \ T,
      (¬p i → word (insert i T) = word T) ∧
      (word T).length < (word (insert i T)).length + 31 * d ∧
      (word (insert i T)).length < (word T).length + 31 * d)
    (hdegree : (S.filter p).card ≤ 2)
    (T U : Finset ι) (hT : T ⊆ S) (hU : U ⊆ S) :
    word T = word U ∨
      ((word T).length < (word U).length + 62 * d ∧
        (word U).length < (word T).length + 62 * d) := by
  let B := T ∩ U
  have hB : B ⊆ S := Finset.inter_subset_left.trans hT
  have hlocal : ∀ V ⊆ S \ B, ∀ i ∈ (S \ B) \ V,
      (¬p i → word (B ∪ insert i V) = word (B ∪ V)) ∧
      (word (B ∪ V)).length < (word (B ∪ insert i V)).length + 31 * d ∧
      (word (B ∪ insert i V)).length < (word (B ∪ V)).length + 31 * d := by
    intro V hV i hi
    obtain ⟨hiS, hiNotB⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1
    have hiNotV := (Finset.mem_sdiff.mp hi).2
    have hBV : B ∪ V ⊆ S := Finset.union_subset hB
      (hV.trans (Finset.sdiff_subset : S \ B ⊆ S))
    have hiActive : i ∈ S \ (B ∪ V) := Finset.mem_sdiff.mpr
      ⟨hiS, fun h => (Finset.mem_union.mp h).elim hiNotB hiNotV⟩
    simpa only [Finset.union_insert] using hface (B ∪ V) hBV i hiActive
  have hTdiff : T \ U ⊆ S \ B := by
    intro i hi
    obtain ⟨hiT, hiNotU⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hT hiT, fun hiB => hiNotU (Finset.mem_inter.mp hiB).2⟩
  have hUdiff : U \ T ⊆ S \ B := by
    intro i hi
    obtain ⟨hiU, hiNotT⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hU hiU, fun hiB => hiNotT (Finset.mem_inter.mp hiB).1⟩
  have hBT : B ∪ (T \ U) = T := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_inter T U
  have hBU : B ∪ (U \ T) = U := by
    rw [show B = U ∩ T from Finset.inter_comm T U, Finset.union_comm]
    exact Finset.sdiff_union_inter U T
  have hTb := finite_subset_word_change_bound p (S \ B) (fun V => word (B ∪ V)) d
    hlocal (T \ U) hTdiff
  have hUb := finite_subset_word_change_bound p (S \ B) (fun V => word (B ∪ V)) d
    hlocal (U \ T) hUdiff
  simp only [hBT, hBU, Finset.union_empty] at hTb hUb
  have hdisjoint : Disjoint ((T \ U).filter p) ((U \ T).filter p) := by
    apply Finset.disjoint_left.mpr
    intro i hiT hiU
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiT).1).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hiU).1).1
  have hsub : (T \ U).filter p ∪ (U \ T).filter p ⊆ S.filter p := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨hiTU, hpi⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hT (Finset.mem_sdiff.mp hiTU).1, hpi⟩
    · obtain ⟨hiUT, hpi⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hU (Finset.mem_sdiff.mp hiUT).1, hpi⟩
  have hcount : ((T \ U).filter p).card + ((U \ T).filter p).card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hdisjoint]
    exact (Finset.card_le_card hsub).trans hdegree
  have hcharge : 31 * ((T \ U).filter p).card * d +
      31 * ((U \ T).filter p).card * d ≤ 62 * d := by
    calc
      _ = 31 * (((T \ U).filter p).card + ((U \ T).filter p).card) * d := by ring
      _ ≤ 31 * 2 * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 31 hcount)
      _ = _ := rfl
  rcases hTb with ⟨hzeroT, hwordT⟩ | ⟨_, hTlo, hThi⟩
  · rcases hUb with ⟨_, hwordU⟩ | ⟨_, hUlo, hUhi⟩
    · exact Or.inl (hwordT.trans hwordU.symm)
    · rw [hzeroT] at hcharge
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at hcharge
      exact Or.inr ⟨by rw [hwordT]; omega, by rw [hwordT]; omega⟩
  · rcases hUb with ⟨hzeroU, hwordU⟩ | ⟨_, hUlo, hUhi⟩
    · rw [hzeroU] at hcharge
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hcharge
      exact Or.inr ⟨by rw [hwordU]; omega, by rw [hwordU]; omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

end ART
