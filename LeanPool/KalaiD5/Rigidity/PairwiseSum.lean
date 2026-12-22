/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

/-!
# Sums under pairwise bounds

* `two_mul_sum_le_of_pairwise_add_le`: for at least two integers `g_i` with `g_i + g_j ≤ a` for
  `i ≠ j`, `2 ∑ g_i ≤ k a` if `a` is even and `2 ∑ g_i ≤ k a - k + 2` if `a` is odd, where `k` is
  the number of terms. No sign condition on the `g_i` is needed.

Proof: if `2 g_i ≤ a` for every `i` (so `2 g_i ≤ a - 1` for odd `a`), sum. Otherwise some
`2 g_{i₀} > a`, every other `g_j ≤ a - g_{i₀}`, and
`2 ∑ g_i ≤ 2 (k - 1) a - (k - 2) 2 g_{i₀}` with `2 g_{i₀} ≥ a + 1` (`≥ a + 2` for even `a`).
This file is generic and contains no geometry.
-/

@[expose] public section

namespace KalaiD5

/-- Let `s` have at least two elements and `g_i + g_j ≤ a` for
distinct `i, j ∈ s`. Then `2 ∑_{i ∈ s} g_i ≤ |s| a` if `a` is even, and
`2 ∑_{i ∈ s} g_i ≤ |s| a - |s| + 2` if `a` is odd. -/
theorem two_mul_sum_le_of_pairwise_add_le {ι : Type*} (s : Finset ι) (g : ι → ℤ) (a : ℤ)
    (hs : 2 ≤ s.card) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → g i + g j ≤ a) :
    (Even a → 2 * ∑ i ∈ s, g i ≤ s.card * a) ∧
      (Odd a → 2 * ∑ i ∈ s, g i ≤ s.card * a - s.card + 2) := by
  classical
  have hk : (2 : ℤ) ≤ s.card := by exact_mod_cast hs
  by_cases hall : ∀ i ∈ s, 2 * g i ≤ a
  · -- every term is at most `a / 2`
    have hsum : ∀ b : ℤ, (∀ i ∈ s, 2 * g i ≤ b) → 2 * ∑ i ∈ s, g i ≤ s.card * b := by
      intro b hb
      rw [Finset.mul_sum]
      calc ∑ i ∈ s, 2 * g i ≤ ∑ _i ∈ s, b := Finset.sum_le_sum hb
        _ = s.card * b := by rw [Finset.sum_const, nsmul_eq_mul]
    refine ⟨fun _ ↦ hsum a hall, fun ha ↦ ?_⟩
    have hodd : ∀ i ∈ s, 2 * g i ≤ a - 1 := by
      intro i hi
      obtain ⟨m, rfl⟩ := ha
      have := hall i hi
      omega
    have := hsum (a - 1) hodd
    linarith
  · -- exactly one term may exceed `a / 2`; it bounds all the others
    push Not at hall
    obtain ⟨i₀, hi₀, hgi₀⟩ := hall
    have hrest : ∑ j ∈ s.erase i₀, g j ≤ ((s.card : ℤ) - 1) * (a - g i₀) := by
      calc ∑ j ∈ s.erase i₀, g j ≤ ∑ _j ∈ s.erase i₀, (a - g i₀) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have := h i₀ hi₀ j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
            linarith
        _ = ((s.card : ℤ) - 1) * (a - g i₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi₀,
              Nat.cast_sub (by omega), Nat.cast_one]
    have hsplit := Finset.add_sum_erase s g hi₀
    -- `2 ∑ g = 2 (k - 1) a - (k - 2) (2 g i₀)`, at most
    have key : ∀ b : ℤ, b ≤ 2 * g i₀ →
        2 * ∑ i ∈ s, g i ≤ 2 * ((s.card : ℤ) - 1) * a - ((s.card : ℤ) - 2) * b := by
      intro b hb
      have := mul_le_mul_of_nonneg_left hb (show (0 : ℤ) ≤ (s.card : ℤ) - 2 by linarith)
      linear_combination 2 * hrest + this - 2 * hsplit
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have hb : a + 2 ≤ 2 * g i₀ := by
        obtain ⟨m, rfl⟩ := ha
        omega
      have := key (a + 2) hb
      nlinarith
    · have hb : a + 1 ≤ 2 * g i₀ := by omega
      have := key (a + 1) hb
      nlinarith
end KalaiD5
