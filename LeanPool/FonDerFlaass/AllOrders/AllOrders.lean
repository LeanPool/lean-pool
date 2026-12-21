/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree
public import LeanPool.FonDerFlaass.AllOrders.Cover
public import LeanPool.FonDerFlaass.AllOrders.ShiftedCore

/-!
# Passing from shifted estimates to the exact count at every order

The difference between two triple counts is integral, so a strict gap
smaller than six in the sixfold count suffices. The construction supplies
the evenness of the doubled target at every order.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

open scoped Classical in
theorem shifted_global_bound {V : Type} {G : V → V → Prop} (ho : oriented G)
    (S : Finset V) (t s : ℕ) (hN : S.card = 3 * t + 2 * s) (hs : s = 1 ∨ s = 2)
    (h : shiftedH3 G S t s + 3 * (s : ℤ) * (s - 1) < 3 * deficit G S ((t : ℤ) + s) + 6) :
    2 * (globalFDF G S).card ≤ fdfExactBound2 S.card := by
  have heq := shiftedH3_exact ho S t s hN hs
  have heven := two_mul_fdfExactBound S.card
  omega

open scoped Classical in
theorem fdf_exact_all_N_of_shifted
    (hshift : ∀ (V : Type) (G : V → V → Prop) (S : Finset V) (t s : ℤ),
      oriented G → clean G → 0 < t → (s = 1 ∨ s = 2) → (S.card : ℤ) = 3 * t + 2 * s →
      shiftedH3 G S t s + 3 * s * (s - 1) < 3 * deficit G S (t + s) + 6)
    (N : ℕ) (G : Fin N → Fin N → Prop) (ho : oriented G) (hclean : clean G) :
    2 * (FDF N G).card ≤ fdfExactBound2 N := by
  by_cases hsmall : N < 3
  · have h := fdf_add_complement_card N G
    rw [Nat.choose_eq_zero_of_lt hsmall] at h
    omega
  by_cases hfour : N = 4
  · subst N
    exact fdf_exact_four G ho hclean
  have apply_shift (t s : ℕ) (ht : 0 < t) (hs : s = 1 ∨ s = 2) (hn : N = 3 * t + 2 * s) :
      2 * (FDF N G).card ≤ fdfExactBound2 N := by
    have hc : (univ : Finset (Fin N)).card = N := by simp
    have h := hshift (Fin N) G univ t s ho hclean (by omega) (by omega) (by omega)
    have hcount := shifted_global_bound ho univ t s (hc.trans hn) hs h
    rw [hc] at hcount
    exact hcount
  obtain ⟨n, h | h | h⟩ : ∃ n : ℕ, N = 3 * n ∨ N = 3 * n + 1 ∨ N = 3 * n + 2 := ⟨N / 3, by omega⟩
  · subst N
    rw [fdfExactBound2_mul3]
    exact Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture n G ho.1 ho.2 hclean
  · exact apply_shift (n - 1) 2 (by omega) (Or.inr rfl) (by omega)
  · exact apply_shift n 1 (by omega) (Or.inl rfl) (by omega)

end FonDerFlaassV2
