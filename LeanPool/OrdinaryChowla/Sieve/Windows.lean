/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Integer windows of arbitrary length

The prime scale P and the window length M may be different. Both
normalizations are retained separately for windows in the high rows. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

/-- Cost of changing from the two ambient field densities to a prime
mean and a window mean. -/
theorem normalize_window {p m q ℓ c A B K x y : ℝ}
    (hq : 0 < q) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcnt : p ≤ K * ℓ * c) (ha : q ≤ A * p) (hb : q ≤ B * m)
    (h : ℓ * (c / q) * ((m / q) * x) ^ 2 ≤ y) :
    x ^ 2 ≤ K * A * B ^ 2 * y := by
  apply (mul_le_mul_iff_right₀ (pow_pos hq 3)).mp
  calc
    _ = q * q ^ 2 * x ^ 2 := by ring
    _ ≤ A * p * (B * m) ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul ha (pow_le_pow_left₀ hq.le hb 2) (sq_nonneg _) (hq.le.trans ha))
      (sq_nonneg _)
    _ ≤ A * (K * ℓ * c) * (B * m) ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcnt hA)
        (sq_nonneg _)) (sq_nonneg _)
    _ = q ^ 3 * (K * A * B ^ 2 * (ℓ * (c / q) * ((m / q) * x) ^ 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

variable {N M P R s k : ℕ} [Fact N.Prime]

/-- The normalized window estimate pays linearly in N/P and
quadratically in N/M. -/
theorem integer_sample_window_bound (hks : k + 1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts M))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range M, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1)
    {A B K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcnt : (P : ℝ) ≤ K * Real.log P * S.card)
    (hNP : (N : ℝ) ≤ A * P) (hNM : (N : ℝ) ≤ B * M) :
    ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range M, f v * ∏ i, g i (v + p * h i))‖^2 ≤
      K * A * B ^ 2 * (loss s R * (finiteSupportGowersNorm s (starts M)
        (fun x => f x.toNat) + gowersNorm s (fluctuation s R P 0 N (N := N)))) :=
  normalize_window (Nat.cast_pos.mpr (Fact.out : N.Prime).pos) hA hK hcnt hNP hNM
    (integer_sample_window hks hR hP hT S hS a ha h hn hsup f g hf hg)

end Chowla.Sieve
