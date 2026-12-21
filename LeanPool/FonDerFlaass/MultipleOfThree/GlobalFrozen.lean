/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.GlobalCount

/-! # Global Frozen -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf

open scoped Classical in
theorem globalBound_of_ineq {V : Type} (S : Finset V) (G : V → V → Prop) (n : ℤ)
    (ho : oriented G) (hn : (S.card : ℤ) = 3 * n)
    (hi : h3 G S n ≤ 3 * deficit G S n) :
    2 * ((globalFDF G S).card : ℤ) ≤ n ^ 2 * (5 * n - 3) := by
  have hc := globalSum3_eq S G ho
  rw [globalCount_eq] at hc
  have hd := globalDeficit_eq S G n
  rw [hn] at hd
  unfold h3 at hi
  nlinarith only [hc, hd, hi]

open scoped Classical in
theorem frozen_from_ineq
    (ineq : ∀ (V : Type) (S : Finset V) (G : V → V → Prop) (n : ℤ),
      oriented G → clean G → (S.card : ℤ) = 3 * n → h3 G S n ≤ 3 * deficit G S n) :
    ∀ (n : ℕ) (Γ : Fin (3 * n) → Fin (3 * n) → Prop),
      (∀ u, ¬ Γ u u) →
      (∀ u v, Γ u v → ¬ Γ v u) →
      (¬ ∃ a b c d : Fin (3 * n), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) →
      let FDF : Finset (Finset (Fin (3 * n))) :=
        ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
          (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
      2 * FDF.card ≤ n ^ 2 * (5 * n - 3) := by
  intro n Γ hl ha hc
  let S : Finset (Fin (3 * n)) := univ
  have hn : (S.card : ℤ) = 3 * (n : ℤ) := by simp [S]
  have hi := ineq (Fin (3 * n)) S Γ n ⟨hl, ha⟩ hc hn
  have hb := globalBound_of_ineq S Γ n ⟨hl, ha⟩ hn hi
  change 2 * (globalFDF Γ S).card ≤ _
  by_cases hz : n = 0
  · subst n
    norm_num at hb
    change 2 * (globalFDF Γ S).card ≤ 0
    exact_mod_cast hb
  · have hsub : 3 ≤ 5 * n := by omega
    have hx : ((2 * (globalFDF Γ S).card : ℕ) : ℤ) ≤
        ((n ^ 2 * (5 * n - 3) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hsub]
      exact hb
    exact_mod_cast hx

end Fdf
