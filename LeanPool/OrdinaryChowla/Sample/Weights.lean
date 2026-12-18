/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.SeedScale
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Initial weights and the corresponding prior on divisors -/

@[expose] public section
open Finset Chowla.Divisors Chowla.Law
noncomputable section
namespace Chowla.Sample

/-- Divisor selection weight proportional to the reciprocal divisor. -/
def prior (A : Finset ℕ) (d : ℕ) : ℝ := (d : ℝ)⁻¹ / mass A

/-- Divisibility indicator multiplied by the divisor. -/
def K (d n : ℕ) : ℝ := if d ∣ n then d else 0

variable {A : Finset ℕ} {Q : ℕ} {U V ε : ℝ}

theorem prior_nonneg (A : Finset ℕ) (d : ℕ) : 0 ≤ prior A d :=
  div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (mass_nonneg _)

theorem prior_sum (hm : 0 < mass A) : ∑ d ∈ A, prior A d = 1 := by
  unfold prior
  rw [← sum_div]
  exact div_self hm.ne'

theorem prior_kernel (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q)
    (n : ℕ) : ∑ d ∈ A, prior A d * K d n = w A n / mass A := by
  rw [w_nat, sum_div]
  apply sum_congr rfl
  intro d hd
  have h : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ.trans_le (hA d hd).1).ne'
  unfold prior K
  split
  · rw [div_mul_eq_mul_div, inv_mul_cancel₀ h]
  · rw [mul_zero, zero_div]

/-- Numerical, periodic and prior properties of the weights for the
initial dictionary. The normalization is uniform over all ordinary cuts. -/
structure SeedWeights (A : Finset ℕ) (U V ε : ℝ) (Q : ℕ) : Prop where
  hQ : 0 < Q
  hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q
  hm : 0 < mass A
  hU : 0 < U
  hV : 0 < V
  capLo : 1 ≤ V / mass A
  capHi : V / mass A ≤ cap₀ Q
  nonneg : ∀ x : ℕ, 0 ≤ W A U V x
  bound : ∀ x : ℕ, W A U V x ≤ V / mass A
  average : ∀ u b, (1 - ε) * b ≤ I u b (fun _ n => W A U V n) ∧
    I u b (fun _ n => W A U V n) ≤ b
  window : ∀ z : ℤ, ∀ n : ℕ, (∑ i ∈ range n, W A U V (z + i)) ≤ n + 2 * (Q : ℝ)
  period : ∀ x y : ℕ, x ≡ y [MOD (2 * Q).factorial] → W A U V x = W A U V y
  invariant : ∀ d : ℕ, d.Coprime (2 * Q).factorial → ∀ x : ℕ,
    W A U V (d * x : ℕ) = W A U V x
  covered : ∀ n : ℕ, W A U V n ≤ ∑ d ∈ A, prior A d * K d n
  lost : ∀ u b, I u b (fun _ n =>
    (∑ d ∈ A, prior A d * K d n) - W A U V n) ≤ ε * b

theorem seedWeights_of_initial (hQ : 0 < Q)
    (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) (hm : 0 < mass A)
    (hU : 0 < U) (hV : 0 < V) (h0 : 1 ≤ V / mass A)
    (hc : V / mass A ≤ cap₀ Q)
    (he : ∀ u b, I u b (fun _ n => w A n / mass A - W A U V n) ≤ ε * b) :
    SeedWeights A U V ε Q := by
  refine ⟨hQ, hA, hm, hU, hV, h0, hc, fun x => W_nonneg .., fun x => W_le_cap _ _ hV.le x,
    fun u b => I_weight u b hQ hA hm (he u b), fun z n => sum_W_le _ _ _ z n hQ hA hm,
    fun _ _ h => W_modEq hQ hA U V h, fun _ h => W_coprime hQ hA U V h, ?_, ?_⟩
  · intro n
    rw [prior_kernel hQ hA]
    exact W_le ..
  · intro u b
    simp only [prior_kernel hQ hA]
    exact he u b

end Chowla.Sample
