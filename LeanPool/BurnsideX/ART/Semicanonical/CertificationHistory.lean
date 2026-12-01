/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Basic

/-! # Recovering every chosen side from a finite certification scan -/

@[expose] public section

namespace ART

/-- A scan beginning at index one determines a complete chosen prefix,
including every preceding threshold comparison. The two initial bits and
the terminal pair are retained explicitly. Values beyond the scanned prefix
are set to false without imposing uniqueness on other history extensions. -/
theorem exists_threshold_scan_history {α : Type*} [Preorder α]
    (cost : ℕ → Bool → Bool → Bool → α) (threshold : ℕ → α)
    (step : (ℕ × Bool × Bool) → (ℕ × Bool × Bool) → Prop)
    (hstep : ∀ s t, step s t → t.1 = s.1 + 1 ∧ t.2.1 = s.2.2 ∧
      cost s.1 s.2.1 s.2.2 t.2.2 ≤ threshold s.1 ∧
      threshold s.1 < cost s.1 s.2.1 s.2.2 (!t.2.2))
    (b₀ b₁ : Bool) (finish : ℕ × Bool × Bool)
    (hchain : Relation.ReflTransGen step (1, b₀, b₁) finish) :
    ∃ choice : ℕ → Bool,
      choice 0 = b₀ ∧ choice 1 = b₁ ∧ 1 ≤ finish.1 ∧
      choice (finish.1 - 1) = finish.2.1 ∧ choice finish.1 = finish.2.2 ∧
      (∀ q, 1 ≤ q → q < finish.1 →
        cost q (choice (q - 1)) (choice q) (choice (q + 1)) ≤ threshold q ∧
        threshold q < cost q (choice (q - 1)) (choice q) (!(choice (q + 1)))) ∧
      ∀ q, finish.1 < q → choice q = false := by
  induction hchain with
  | refl =>
    let choice := Function.update (Function.update (fun _ : ℕ => false) 0 b₀) 1 b₁
    have hc₀ : choice 0 = b₀ := by
      dsimp only [choice]
      rw [Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_self]
    have hc₁ : choice 1 = b₁ := Function.update_self _ _ _
    refine ⟨choice, hc₀, hc₁, by omega, hc₀, hc₁, ?_, ?_⟩
    · intro q hq hlt
      omega
    · intro q hq
      dsimp only [choice]
      rw [Function.update_of_ne (by omega : q ≠ 1), Function.update_of_ne (by omega : q ≠ 0)]
  | @tail s t _ hst ih =>
    obtain ⟨choice, hc₀, hc₁, hs, hprev, hown, hrows, htail⟩ := ih
    obtain ⟨hidx, hleft, hlo, hhi⟩ := hstep s t hst
    let nextChoice := Function.update choice t.1 t.2.2
    have hkeep (q : ℕ) (hq : q ≤ s.1) : nextChoice q = choice q :=
      Function.update_of_ne (by omega : q ≠ t.1) _ _
    have hnext : nextChoice (s.1 + 1) = t.2.2 := by
      rw [← hidx]
      exact Function.update_self _ _ _
    refine ⟨nextChoice, (hkeep 0 (by omega)).trans hc₀, (hkeep 1 hs).trans hc₁,
      by omega, ?_, Function.update_self _ _ _, ?_, ?_⟩
    · rw [hidx, Nat.add_sub_cancel, hkeep s.1 (Nat.le_refl _), hown, hleft]
    · intro q hq hqt
      by_cases hqs : q < s.1
      · simpa only [hkeep (q - 1) (by omega), hkeep q (by omega), hkeep (q + 1) (by omega)]
          using hrows q hq hqs
      · have heq : q = s.1 := by omega
        subst q
        simpa only [hkeep (s.1 - 1) (by omega), hprev, hkeep s.1 (Nat.le_refl _), hown, hnext]
          using And.intro hlo hhi
    · intro q hq
      exact (Function.update_of_ne (by omega : q ≠ t.1) _ _).trans (htail q (by omega))

end ART
