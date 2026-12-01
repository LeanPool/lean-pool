/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-! # Accumulation counts only the labels that can change the word -/

@[expose] public section

namespace ART

/-- If processing a non-interacting label leaves a word unchanged and each
interacting step changes length by fewer than 31 periods, the total change
is bounded by the number of interacting processed labels. With none, the
literal word is unchanged. -/
theorem finite_subset_word_change_bound {ι α : Type*} [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] (S : Finset ι) (word : Finset ι → List α) (d : ℕ)
    (hface : ∀ T ⊆ S, ∀ i ∈ S \ T,
      (¬p i → word (insert i T) = word T) ∧
      (word T).length < (word (insert i T)).length + 31 * d ∧
      (word (insert i T)).length < (word T).length + 31 * d) :
    ∀ T ⊆ S, ((T.filter p).card = 0 ∧ word T = word ∅) ∨
      (0 < (T.filter p).card ∧ (word ∅).length < (word T).length + 31 * (T.filter p).card * d ∧
        (word T).length < (word ∅).length + 31 * (T.filter p).card * d) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact Or.inl ⟨by simp only [Finset.filter_empty, Finset.card_empty], rfl⟩
  | @insert i T hinot ih =>
    intro hsub
    have hTsub : T ⊆ S := fun a ha => hsub (Finset.mem_insert.mpr (Or.inr ha))
    have hiS : i ∈ S := hsub (Finset.mem_insert.mpr (Or.inl rfl))
    have hiStep : i ∈ S \ T := Finset.mem_sdiff.mpr ⟨hiS, hinot⟩
    have hlocal := hface T hTsub i hiStep
    have hprevious := ih hTsub
    by_cases hpi : p i
    · have hnotFilter : i ∉ T.filter p := fun hmem => hinot (Finset.mem_filter.mp hmem).1
      have hcard : ((insert i T).filter p).card = (T.filter p).card + 1 := by
        rw [Finset.filter_insert, ite_eq_left hpi, Finset.card_insert_of_notMem hnotFilter]
      rcases hprevious with ⟨hzero, hword⟩ | ⟨hpos, hlower, hupper⟩
      · refine Or.inr ⟨by rw [hcard]; omega, ?_, ?_⟩
        · simpa only [hcard, hzero, Nat.zero_add, Nat.mul_one, hword] using hlocal.2.1
        · simpa only [hcard, hzero, Nat.zero_add, Nat.mul_one, hword] using hlocal.2.2
      · have hcharge : 31 * ((T.filter p).card + 1) * d = 31 * (T.filter p).card * d + 31 *
          d := by ring
        refine Or.inr ⟨by rw [hcard]; omega, ?_, ?_⟩
        · rw [hcard, hcharge]
          omega
        · rw [hcard, hcharge]
          omega
    · have hcard : ((insert i T).filter p).card = (T.filter p).card := by
        rw [Finset.filter_insert, ite_eq_right hpi]
      simpa only [hcard, hlocal.1 hpi] using hprevious

end ART
