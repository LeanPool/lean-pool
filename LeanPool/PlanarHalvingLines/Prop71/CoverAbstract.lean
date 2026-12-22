/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith

/-! # Greedy covering and its telescoping bound -/

@[expose] public section

namespace Halving

open Finset

theorem prop7_1_greedy (S : Finset ℕ) (B : ℕ) (hSB : ∀ s ∈ S, B ≤ s) (m : ℕ) :
    ∃ E : Finset ℕ, E ⊆ S ∧ (∀ a ∈ E, a < m) ∧
      (∀ a ∈ E, ∀ b ∈ E, a < b → a + B ≤ b) ∧
      (∀ s ∈ S, s < m → s ∈ E ∨ ∃ a ∈ E, a - B ≤ s ∧ s < a) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hne : (S.filter (· < m)).Nonempty
    · obtain ⟨i, hiS, himax⟩ : ∃ i, i ∈ S.filter (· < m) ∧ ∀ s ∈ S.filter (· < m), s ≤ i :=
        ⟨_, Finset.max'_mem _ hne, fun s hs => Finset.le_max' _ s hs⟩
      rw [Finset.mem_filter] at hiS
      have hBi : B ≤ i := hSB i hiS.1
      obtain ⟨E', hE'S, hE'lt, hE'sep, hE'cov⟩ := ih (i - B) (by omega)
      refine ⟨insert i E', Finset.insert_subset hiS.1 hE'S, ?_, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.1 ha with h | h
        · rw [h]; exact hiS.2
        · have := hE'lt a h; omega
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with h | h <;> rcases Finset.mem_insert.1 hb with h' | h'
        · omega
        · have := hE'lt b h'; omega
        · have := hE'lt a h; omega
        · exact hE'sep a h b h' hab
      · intro s hs hsm
        have hsi : s ≤ i := himax s (Finset.mem_filter.2 ⟨hs, hsm⟩)
        by_cases h1 : s = i
        · left; rw [h1]; exact Finset.mem_insert_self _ _
        by_cases h2 : i - B ≤ s
        · right; exact ⟨i, Finset.mem_insert_self _ _, h2, by omega⟩
        · rcases hE'cov s hs (by omega) with h | ⟨a, ha, h⟩
          · left; exact Finset.mem_insert_of_mem h
          · right; exact ⟨a, Finset.mem_insert_of_mem ha, h⟩
    · refine ⟨∅, Finset.empty_subset _, by simp, by simp, ?_⟩
      intro s hs hsm
      exact absurd ⟨s, Finset.mem_filter.2 ⟨hs, hsm⟩⟩ hne

theorem prop7_1_telescope (f : ℕ → ℝ) (n B : ℕ) (hf : ∀ i i', i ≤ i' → i' ≤ n → f i ≤ f i')
    (E : Finset ℕ) : ∀ m, m ≤ n → (∀ a ∈ E, B ≤ a ∧ a ≤ m) →
      (∀ a ∈ E, ∀ b ∈ E, a < b → a + B ≤ b) →
      ∑ a ∈ E, (f a - f (a - B)) ≤ f m - f 0 := by
  induction E using Finset.induction_on_max with
  | empty =>
    intro m hm _ _
    rw [Finset.sum_empty, sub_nonneg]
    exact hf 0 m (Nat.zero_le _) hm
  | insert a s ha ih =>
    intro m hm hE hsep
    rw [Finset.sum_insert (fun h => lt_irrefl a (ha a h))]
    have haE := hE a (Finset.mem_insert_self _ _)
    have h1 : ∑ x ∈ s, (f x - f (x - B)) ≤ f (a - B) - f 0 := by
      apply ih (a - B) (by omega)
      · intro x hx
        refine ⟨(hE x (Finset.mem_insert_of_mem hx)).1, ?_⟩
        have := hsep x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self _ _) (ha x hx)
        omega
      · intro x hx y hy h
        exact hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) h
    have h2 : f a ≤ f m := hf a m haE.2 hm
    linarith

/--
The filtered set `B ≤ i ∧ (B : ℝ) - C14 - 10 * Real.logb 2 B + cstar * ((Ico (i - B)
i).filter good).card ≤ f i - f (i - B)` used by `Halving`.
-/
def SatEq714 (f : ℕ → ℝ) (good : ℕ → Prop) [DecidablePred good] (B : ℕ) (C14 cstar : ℝ)
    (i : ℕ) : Prop :=
  B ≤ i ∧ (B : ℝ) - C14 - 10 * Real.logb 2 B + cstar * ((Ico (i - B) i).filter good).card ≤
    f i - f (i - B)

end Halving
