/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.OhbaNRW.NearAcceptable

/-!
# Adding colours to the lists (Noel–Reed–Wu, §4)

* `IsMaximalBad`: adding any colour of `C` to any list makes the instance colourable.
* `MinCex.exists_maximal`: a minimal counterexample can be taken with maximal lists (same set
  of colours).
* `MinCex.frequent_mem_singleton` (**Lemma 4.1**): with maximal lists, every frequent colour is
  in the list of every singleton.
-/

@[expose] public section

open Finset

namespace OhbaNRW

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- The lists are maximal: adding any colour of `C` to any list makes the graph colourable. -/
def IsMaximalBad (p : V → ℕ) (S : Finset V) (L : V → Finset C) : Prop :=
  ∀ v ∈ S, ∀ c ∈ cols S L, c ∉ L v → Colourable p S (Function.update L v (insert c (L v)))

namespace MinCex

variable {p : V → ℕ} {S : Finset V} {L : V → Finset C} {k : ℕ}

/-- A minimal counterexample with maximal lists exists. -/
theorem exists_maximal (h : MinCex p S L k) :
    ∃ L' : V → Finset C, MinCex p S L' k ∧ cols S L' = cols S L ∧ IsMaximalBad p S L' := by
  suffices key : ∀ d, ∀ L' : V → Finset C, MinCex p S L' k → cols S L' = cols S L →
      #S * #(cols S L) - ∑ v ∈ S, #(L' v) = d →
      ∃ L'' : V → Finset C, MinCex p S L'' k ∧ cols S L'' = cols S L ∧ IsMaximalBad p S L'' from
    key _ L h rfl rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro L' hL' hc hd
    by_cases hmax : IsMaximalBad p S L'
    · exact ⟨L', hL', hc, hmax⟩
    simp only [IsMaximalBad, not_forall] at hmax
    obtain ⟨v, hv, c, hc', hcv, hncol⟩ := hmax
    set L'' := Function.update L' v (insert c (L' v)) with hL''def
    have hL''v : ∀ u, u ≠ v → L'' u = L' u := fun u hu => Function.update_of_ne hu _ _
    have hL''self : L'' v = insert c (L' v) := Function.update_self _ _ _
    have hcols : cols S L'' = cols S L' := by
      ext e
      simp only [cols, mem_biUnion]
      constructor
      · rintro ⟨u, hu, he⟩
        by_cases huv : u = v
        · rw [huv, hL''self, mem_insert] at he
          rcases he with rfl | he
          · exact mem_biUnion.1 hc'
          · exact ⟨v, hv, he⟩
        · rw [hL''v u huv] at he
          exact ⟨u, hu, he⟩
      · rintro ⟨u, hu, he⟩
        refine ⟨u, hu, ?_⟩
        by_cases huv : u = v
        · rw [huv, hL''self]
          rw [huv] at he
          exact mem_insert_of_mem he
        · rw [hL''v u huv]
          exact he
    have hle : ∀ u ∈ S, #(L' u) ≤ #(L'' u) := by
      intro u _
      by_cases huv : u = v
      · rw [huv, hL''self]
        exact card_le_card (subset_insert _ _)
      · rw [hL''v u huv]
    have hmc : MinCex p S L'' k :=
      ⟨hL'.ih, hL'.parts, hL'.card_le, fun u hu => (hL'.list_card u hu).trans (hle u hu), hncol⟩
    have hsum : ∑ u ∈ S, #(L' u) < ∑ u ∈ S, #(L'' u) := by
      apply sum_lt_sum hle
      exact ⟨v, hv, by rw [hL''self, card_insert_of_notMem hcv]; omega⟩
    have hbound : ∑ u ∈ S, #(L'' u) ≤ #S * #(cols S L) := by
      calc ∑ u ∈ S, #(L'' u) ≤ ∑ _u ∈ S, #(cols S L) := by
            apply sum_le_sum
            intro u hu
            apply card_le_card
            rw [← hc, ← hcols]
            exact subset_biUnion_of_mem L'' hu
        _ = #S * #(cols S L) := by rw [sum_const, smul_eq_mul]
    exact ih _ (by omega) L'' hmc (hcols.trans hc) rfl

/-- **Lemma 4.1.** With maximal lists, a frequent colour lies in every singleton's list. -/
theorem frequent_mem_singleton [Nonempty C] (h : MinCex p S L k) (hmax : IsMaximalBad p S L)
    {c : C} (hc : c ∈ cols S L) (hfreq : IsFrequent p S L k c) {v : V}
    (hv : IsSingleton p S v) : c ∈ L v := by
  by_contra hcv
  obtain ⟨f, hf1, hf2⟩ := hmax v hv.1 c hc hcv
  have hfv : f v = c := by
    by_contra hne
    apply h.not_col
    refine ⟨f, fun u hu => ?_, hf2⟩
    have := hf1 u hu
    by_cases huv : u = v
    · rw [huv, Function.update_self, mem_insert] at this
      rw [huv]
      exact this.resolve_left hne
    · rwa [Function.update_of_ne huv] at this
  have hcls : cls S f (f v) = {v} := cls_eq_of_isSingleton hv hf2
  apply h.false_of_nearAcc (f₀ := f)
  refine ⟨hf2, ?_, ?_⟩
  · intro u hu
    by_cases huv : u = v
    · rw [huv, hfv]
      exact hc
    · have := hf1 u hu
      rw [Function.update_of_ne huv] at this
      exact subset_biUnion_of_mem L hu this
  · intro u hu
    by_cases huv : u = v
    · right
      rw [huv]
      exact ⟨by rw [hfv]; exact hfreq, hcls⟩
    · left
      have := hf1 u hu
      rwa [Function.update_of_ne huv] at this

end MinCex

end OhbaNRW
