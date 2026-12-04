/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Tactic.TypeStar
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Re-indexing a triangular double sum.
-/

@[expose] public section

namespace ExpAlpha

theorem sum_antidiagonal_range {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (J : ℕ) :
    ∑ j ∈ Finset.range J, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, f p.1 p.2
      = ∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (J - k), f k i := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ha : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, f p.1 p.2
        = ∑ k ∈ Finset.range (J + 1), f k (J - k) := by
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ f J
    have hL : ∑ j ∈ Finset.range (J + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, f p.1 p.2
        = (∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (J - k), f k i)
          + ((∑ k ∈ Finset.range J, f k (J - k)) + f J 0) := by
      rw [Finset.sum_range_succ, ih, ha]
      congr 1
      have e : ∑ k ∈ Finset.range (J + 1), f k (J - k)
          = (∑ k ∈ Finset.range J, f k (J - k)) + f J (J - J) := Finset.sum_range_succ _ J
      rw [Nat.sub_self] at e
      exact e
    have hR : ∑ k ∈ Finset.range (J + 1), ∑ i ∈ Finset.range (J + 1 - k), f k i
        = (∑ k ∈ Finset.range J, ((∑ i ∈ Finset.range (J - k), f k i) + f k (J - k))) + f J 0 := by
      have e : ∑ k ∈ Finset.range (J + 1), ∑ i ∈ Finset.range (J + 1 - k), f k i
          = (∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (J + 1 - k), f k i)
            + ∑ i ∈ Finset.range (J + 1 - J), f J i := Finset.sum_range_succ _ J
      rw [e]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have e2 : J + 1 - k = (J - k) + 1 := by omega
        rw [e2, Finset.sum_range_succ]
      · have e3 : J + 1 - J = 1 := by omega
        rw [e3]
        simp
    rw [hL, hR, Finset.sum_add_distrib, add_assoc]

theorem range_sum_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M) (A B : ℕ)
    (hz : ∀ k, A ≤ k → g k = 0) (h : A ≤ B) :
    ∑ k ∈ Finset.range B, g k = ∑ k ∈ Finset.range A, g k := by
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro k _ hk
  apply hz
  have := Finset.mem_range.not.mp hk
  omega

end ExpAlpha
