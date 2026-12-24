/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Construction

/-!
# Optimality of balanced parts among cyclic blow-ups

Among all complete cyclic tripartite orientations with arbitrary part sizes
`a, b, c` summing to `N`, the balanced choice `⌊(N + 2) / 3⌋, ⌊(N + 1) / 3⌋, ⌊N / 3⌋`
maximizes the FDF triple count.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section

namespace FonDerFlaassV2

open scoped Classical in
private theorem cyclicCount2_rotate (a b c : ℕ) :
    cyclicCount2 a b c = cyclicCount2 b c a := by
  unfold cyclicCount2
  ring

open scoped Classical in
private theorem sorted_bound (a b c : ℕ) (hab : b ≤ a) (hbc : c ≤ b)
    (ih : ∀ i j k : ℕ, i ^ 2 + j ^ 2 + k ^ 2 < a ^ 2 + b ^ 2 + c ^ 2 →
      cyclicCount2 i j k ≤ (fdfExactBound2 (i + j + k) : ℤ)) :
    cyclicCount2 a b c ≤ (fdfExactBound2 (a + b + c) : ℤ) := by
  by_cases hgap : c + 2 ≤ a
  · have ha : 1 ≤ a := by omega
    have hs : (a - 1) ^ 2 + b ^ 2 + (c + 1) ^ 2 < a ^ 2 + b ^ 2 + c ^ 2 := by
      zify [ha]
      have hg : (c : ℤ) + 2 ≤ a := by omega
      ring_nf at hg ⊢
      linarith only [hg]
    have h := ih (a - 1) b (c + 1) hs
    rw [show a - 1 + b + (c + 1) = a + b + c by omega] at h
    refine le_trans ?_ h
    have h1 : 0 ≤ ((b : ℤ) - c) * ((b : ℤ) - c - 1) := by
      by_cases heq : c = b
      · simp [heq]
      · apply mul_nonneg <;> omega
    have h2 : 0 ≤ 2 * (c : ℤ) * ((a : ℤ) - c - 1) := by
      apply mul_nonneg <;> omega
    unfold cyclicCount2
    push_cast [Nat.cast_sub ha]
    ring_nf at h1 h2 ⊢
    linarith only [h1, h2]
  · rw [← cyclicCount2_balanced]
    rw [show (a + b + c + 2) / 3 = a by omega,
        show (a + b + c + 1) / 3 = b by omega,
        show (a + b + c) / 3 = c by omega]

open scoped Classical in
private theorem largest_bound (a b c : ℕ) (hab : b ≤ a) (hac : c ≤ a)
    (ih : ∀ i j k : ℕ, i ^ 2 + j ^ 2 + k ^ 2 < a ^ 2 + b ^ 2 + c ^ 2 →
      cyclicCount2 i j k ≤ (fdfExactBound2 (i + j + k) : ℤ)) :
    cyclicCount2 a b c ≤ (fdfExactBound2 (a + b + c) : ℤ) := by
  rcases le_total c b with hbc | hcb
  · exact sorted_bound a b c hab hbc ih
  have hm : 0 ≤ ((a : ℤ) - b) * ((a : ℤ) - c) * ((c : ℤ) - b) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have h : cyclicCount2 a b c ≤ cyclicCount2 a c b := by
    unfold cyclicCount2
    ring_nf at hm ⊢
    linarith only [hm]
  refine h.trans ?_
  rw [show a + b + c = a + c + b by omega]
  exact sorted_bound a c b hac hcb (fun i j k hlt => ih i j k (by omega))

open scoped Classical in
/-- Algebraic optimality of balanced part sizes among all triples `(a, b, c)`. -/
theorem cyclicCount2_le (a b c : ℕ) :
    cyclicCount2 a b c ≤ (fdfExactBound2 (a + b + c) : ℤ) := by
  suffices ∀ s i j k : ℕ, i ^ 2 + j ^ 2 + k ^ 2 = s →
      cyclicCount2 i j k ≤ (fdfExactBound2 (i + j + k) : ℤ) from this _ a b c rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro x y z hs
    have step (i j k : ℕ) (hij : j ≤ i) (hik : k ≤ i) (h : i ^ 2 + j ^ 2 + k ^ 2 = s) :
        cyclicCount2 i j k ≤ (fdfExactBound2 (i + j + k) : ℤ) :=
      largest_bound i j k hij hik (fun p q r hp => ih (p ^ 2 + q ^ 2 + r ^ 2) (by omega) p q r rfl)
    by_cases hx : y ≤ x ∧ z ≤ x
    · exact step x y z hx.1 hx.2 hs
    by_cases hy : z ≤ y
    · rw [cyclicCount2_rotate, show x + y + z = y + z + x by omega]
      exact step y z x hy (by omega) (by omega)
    · rw [cyclicCount2_rotate, cyclicCount2_rotate, show x + y + z = z + x + y by omega]
      exact step z x y (by omega) (by omega) (by omega)

open scoped Classical in
/-- Any complete cyclic tripartite blow-up satisfies the sharp bound directly. -/
theorem cyclic_upper_bound {N a b c : ℕ} (e : Fin N ≃ Fin a ⊕ (Fin b ⊕ Fin c)) :
    2 * (FDF N (cyclic e)).card ≤ fdfExactBound2 N := by
  have hN : a + b + c = N := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_sum] at hc
    omega
  have hu := cyclicCount2_le a b c
  rw [hN] at hu
  have hc := cyclic_card e
  change 2 * ((FDF N (cyclic e)).card : ℤ) = cyclicCount2 a b c at hc
  omega

end FonDerFlaassV2
