/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# Finite cost accounting with disjoint old credits

Several old occurrences may credit one new occurrence. Disjointness prevents
an old occurrence from being used twice; the turned occurrence is not credited.
-/

@[expose] public section

namespace ART

/-- A disjoint family of credits spends at most the old cost after removing
the turned occurrence. Empty credits and many-to-one merging are allowed. -/
theorem sum_disjoint_credits_le_erase {α β : Type*} [DecidableEq α]
    (A : Finset α) (B : Finset β) (turned : α) (credits : β → Finset α)
    (weight : α → ℚ) (hnonneg : ∀ a ∈ A, 0 ≤ weight a)
    (hdisjoint : Set.PairwiseDisjoint (↑B) credits)
    (hinside : ∀ b ∈ B, credits b ⊆ A)
    (hnot : ∀ b ∈ B, turned ∉ credits b) :
    (∑ b ∈ B, ∑ a ∈ credits b, weight a) ≤ ∑ a ∈ A.erase turned, weight a := by
  rw [← Finset.sum_biUnion hdisjoint]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp ha
    refine Finset.mem_erase.mpr ⟨?_, hinside b hb ha⟩
    intro heq
    exact hnot b hb (by simpa only [heq] using ha)
  · intro a ha _
    exact hnonneg a (Finset.mem_of_mem_erase ha)

/-- The finite accounting inequality underlying greedy descent. Each new
occurrence is bounded by its old credits and a surcharge. The whole surviving
central occurrence may be charged as surcharge; crediting it is not required. -/
theorem cost_budget_of_disjoint_credits {α β : Type*}
    (A : Finset α) (B : Finset β) (turned : α) (hturned : turned ∈ A)
    (credits : β → Finset α) (old : α → ℚ) (new surcharge : β → ℚ)
    (hnonneg : ∀ a ∈ A, 0 ≤ old a)
    (hdisjoint : Set.PairwiseDisjoint (↑B) credits)
    (hinside : ∀ b ∈ B, credits b ⊆ A)
    (hnot : ∀ b ∈ B, turned ∉ credits b)
    (hbound : ∀ b ∈ B, new b ≤ (∑ a ∈ credits b, old a) + surcharge b) :
    (∑ b ∈ B, new b) + old turned ≤ (∑ a ∈ A, old a) + ∑ b ∈ B, surcharge b := by
  classical
  have hcredit : (∑ b ∈ B, ∑ a ∈ credits b, old a) ≤ ∑ a ∈ A.erase turned, old a :=
    sum_disjoint_credits_le_erase A B turned credits old hnonneg hdisjoint hinside hnot
  have hsum := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib] at hsum
  have htotal : (∑ b ∈ B, new b) ≤
      (∑ a ∈ A.erase turned, old a) + ∑ b ∈ B, surcharge b :=
    hsum.trans (add_le_add hcredit (le_refl (∑ b ∈ B, surcharge b)))
  calc
    _ ≤ ((∑ a ∈ A.erase turned, old a) + ∑ b ∈ B, surcharge b) + old turned :=
      add_le_add htotal (le_refl (old turned))
    _ = ((∑ a ∈ A.erase turned, old a) + old turned) + ∑ b ∈ B, surcharge b := by
      rw [add_assoc, add_comm (∑ b ∈ B, surcharge b), ← add_assoc]
    _ = _ := by rw [Finset.sum_erase_add A old hturned]

/-- Two partial credit maps suffice for left and right boundary traces.
Each map is injective where active, their active images are disjoint, and
neither spends the removed occurrence. This constructs the finite credits
required by the general budget theorem rather than assuming their existence. -/
theorem cost_budget_of_two_partial_credit_maps {α β : Type*}
    (A : Finset α) (B : Finset β) (turned : α) (hturned : turned ∈ A)
    (left right : β → α) (useLeft useRight : β → Prop)
    [DecidablePred useLeft] [DecidablePred useRight]
    (old : α → ℚ) (new surcharge : β → ℚ)
    (hnonneg : ∀ a ∈ A, 0 ≤ old a)
    (hleft : ∀ b ∈ B, useLeft b → left b ∈ A ∧ left b ≠ turned)
    (hright : ∀ b ∈ B, useRight b → right b ∈ A ∧ right b ≠ turned)
    (hleftInj : ∀ b ∈ B, ∀ c ∈ B, useLeft b → useLeft c → left b = left c → b = c)
    (hrightInj : ∀ b ∈ B, ∀ c ∈ B, useRight b → useRight c → right b = right c → b = c)
    (hcross : ∀ b ∈ B, ∀ c ∈ B, useLeft b → useRight c → left b ≠ right c)
    (hbound : ∀ b ∈ B, new b ≤
      (if useLeft b then old (left b) else 0) +
      (if useRight b then old (right b) else 0) + surcharge b) :
    (∑ b ∈ B, new b) + old turned ≤ (∑ a ∈ A, old a) + ∑ b ∈ B, surcharge b := by
  classical
  let credits (b : β) : Finset α :=
    (if useLeft b then {left b} else ∅) ∪ (if useRight b then {right b} else ∅)
  have hmem (b : β) (a : α) : a ∈ credits b ↔
      (useLeft b ∧ a = left b) ∨ (useRight b ∧ a = right b) := by
    by_cases hl : useLeft b <;> by_cases hr : useRight b <;> simp [credits, hl, hr]
  apply cost_budget_of_disjoint_credits A B turned hturned credits old new surcharge hnonneg
  · intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro a hab hac
    rcases (hmem b a).mp hab with ⟨hlb, hab⟩ | ⟨hrb, hab⟩
    · rcases (hmem c a).mp hac with ⟨hlc, hac⟩ | ⟨hrc, hac⟩
      · exact hbc (hleftInj b hb c hc hlb hlc (hab.symm.trans hac))
      · exact hcross b hb c hc hlb hrc (hab.symm.trans hac)
    · rcases (hmem c a).mp hac with ⟨hlc, hac⟩ | ⟨hrc, hac⟩
      · exact hcross c hc b hb hlc hrb (hac.symm.trans hab)
      · exact hbc (hrightInj b hb c hc hrb hrc (hab.symm.trans hac))
  · intro b hb a ha
    rcases (hmem b a).mp ha with ⟨hl, rfl⟩ | ⟨hr, rfl⟩
    · exact (hleft b hb hl).1
    · exact (hright b hb hr).1
  · intro b hb ht
    rcases (hmem b turned).mp ht with ⟨hl, heq⟩ | ⟨hr, heq⟩
    · exact (hleft b hb hl).2 heq.symm
    · exact (hright b hb hr).2 heq.symm
  · intro b hb
    have hsum : (∑ a ∈ credits b, old a) =
        (if useLeft b then old (left b) else 0) +
        (if useRight b then old (right b) else 0) := by
      by_cases hl : useLeft b
      · by_cases hr : useRight b
        · have hne := hcross b hb b hb hl hr
          simp [credits, hl, hr, hne]
        · simp [credits, hl, hr]
      · by_cases hr : useRight b <;> simp [credits, hl, hr]
    rw [hsum]
    exact hbound b hb

end ART
