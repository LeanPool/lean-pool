/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.RareBinomial
import Mathlib.Tactic

/-! The bounded-variance part of the threshold convolution estimate. -/

public section
open Real
namespace IrregularRegular

private theorem binMass_ge_small {n k L : ℕ} {p η : ℝ} (hk : k ≤ n) (hn : n ≤ L)
    (hη : 0 < η) (hp : η ≤ p) (hq : η ≤ 1 - p) : η ^ L ≤ binMass n k p := by
  have hη1 : η ≤ 1 := by linarith
  have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hp0 := hη.le.trans hp
  have hq0 := hη.le.trans hq
  calc
    _ ≤ η ^ n := pow_le_pow_of_le_one hη.le hη1 hn
    _ = η ^ k * η ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    _ ≤ p ^ k * (1 - p) ^ (n - k) := mul_le_mul (pow_le_pow_left₀ hη.le hp _)
      (pow_le_pow_left₀ hη.le hq _) (by positivity) (by positivity)
    _ ≤ _ := by
      unfold binMass
      have hh := mul_le_mul_of_nonneg_right hC (show 0 ≤ p ^ k * (1 - p) ^ (n - k) by positivity)
      simpa only [one_mul, mul_assoc] using hh

/-- A finite-size lower bound for the convolution. -/
theorem convolutionMass_ge_small {n m k L : ℕ} {p q η : ℝ}
    (hk : k ≤ n + m) (hn : n + m ≤ L) (hη : 0 < η)
    (hp : η ≤ p) (hp' : η ≤ 1 - p) (hq : η ≤ q) (hq' : η ≤ 1 - q) :
    η ^ L * η ^ L ≤ convolutionMass n m k p q := by
  let i := min k m
  let j := k - i
  have hi : i ≤ m := min_le_right _ _
  have hij : j + i = k := Nat.sub_add_cancel (min_le_left _ _)
  have hj : j ≤ n := by dsimp [j, i]; omega
  have h₁ := binMass_ge_small hj (show n ≤ L by omega) hη hp hp'
  have h₂ := binMass_ge_small hi (show m ≤ L by omega) hη hq hq'
  exact (mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ η ^ L).trans h₁)).trans
    (convolutionMass_term hi hj hij (by linarith) (by linarith) (by linarith) (by linarith))

/-- In the bounded-mean regime a long component supplies all the requested
successes while the other component contributes zero. -/
theorem convolutionMass_ge_bounded_mean (δ M η K : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    : ∃ (L : ℕ) (c : ℝ), 0 < c ∧ ∀ n m k : ℕ, ∀ p q : ℝ,
      0 ≤ p → 0 ≤ q → η ≤ 1 - p → η ≤ 1 - q →
      (n : ℝ) * p ≤ M → (m : ℝ) * q ≤ M →
      (δ ≤ (n : ℝ) * p ∧ 2 * L ≤ n ∨ δ ≤ (m : ℝ) * q ∧ 2 * L ≤ m) →
      (k : ℝ) ≤ (n : ℝ) * p + (m : ℝ) * q + K → c ≤ convolutionMass n m k p q := by
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * M + K)
  obtain ⟨c, hc, hloc⟩ := binMass_ge_of_bounded_mean L δ M η hδ hη
  refine ⟨L, c * exp (-M / η), by positivity, ?_⟩
  intro n m k p q hp hq hp' hq' hnp hmq hlarge hk
  have hkL : k ≤ L := by
    have hh : (k : ℝ) ≤ L := by linarith only [hk, hnp, hmq, hL]
    exact_mod_cast hh
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  rcases hlarge with ⟨hpl, hn⟩ | ⟨hql, hm⟩
  · have hkn : 2 * k ≤ n := by omega
    have h₁ := hloc n k hkL hkn p hp hp' hpl hnp
    have h₂ := binMass_zero_ge m hq hη hq' hmq
    exact (mul_le_mul h₁ h₂ (exp_pos _).le (binMass_nonneg n k hp hp1)).trans
      (convolutionMass_term (Nat.zero_le m) (show k ≤ n by omega) (Nat.add_zero k) hp hp1 hq hq1)
  · rw [convolutionMass_comm]
    have hkm : 2 * k ≤ m := by omega
    have h₁ := hloc m k hkL hkm q hq hq' hql hmq
    have h₂ := binMass_zero_ge n hp hη hp' hnp
    exact (mul_le_mul h₁ h₂ (exp_pos _).le (binMass_nonneg m k hq hq1)).trans
      (convolutionMass_term (Nat.zero_le n) (show k ≤ m by omega) (Nat.add_zero k) hq hq1 hp hp1)

end IrregularRegular
