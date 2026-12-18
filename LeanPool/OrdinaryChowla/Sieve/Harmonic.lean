/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Fejer
public import LeanPool.OrdinaryChowla.Sieve.Distribution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From near visits of the monomial to an integer Weyl sum -/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {j P U D A : ℕ} {W : ℕ → ℝ} {α η : ℝ}

theorem Accurate.harmonic (h : Accurate j P U W) (x : ℝ) :
    U * ‖harmonicSum W (2 * P) j x - harmonicSum (fun _ => 1) (2 * P) j x‖ ≤ (P : ℝ) := by
  have he := h.estimate 0 (2 * P) le_rfl (C x * X ^ j) (natDegree_C_mul_X_pow_le _ _)
  rw [Nat.Ico_zero_eq_range] at he
  refine le_of_eq_of_le ?_ he
  unfold harmonicSum
  rw [← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, Complex.ofReal_one]
  ring

/-- Extract the harmonic with a bias in reciprocal-integer form. -/
theorem Accurate.integer_harmonic (h : Accurate j P U W) (hp : 0 < P) (hd : 0 < D)
    (hU : 16 * D ≤ U) (S : Finset ℕ) (hs : S ⊆ primes P)
    (hm : (P : ℝ) ≤ D * ∑ n ∈ S, W n)
    (hnear : ∀ n ∈ S, Near η (α * (n : ℝ) ^ j)) (hη : 512 * D * η ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k < 32 * D ∧
      ((↑(2 * P : ℕ) : ℝ) / (↑(32 * D : ℕ) : ℝ)) ≤
        ‖harmonicSum (fun _ => 1) (2 * P) j (k * α)‖ := by
  have hs' : S ⊆ range (2 * P) := fun n hn => mem_range.mpr (mem_primes.mp (hs hn)).1.2
  obtain ⟨k, hk, hk', hh⟩ := harmonic_witness hp hd h.nonneg (h.prefix (by omega)) S hs'
    hm hnear hη
  refine ⟨k, hk, hk', ?_⟩
  have hu : 16 * (D : ℝ) ≤ U := by exact_mod_cast hU
  have he := (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (h.harmonic (k * α))
  have ht := norm_le_norm_sub_add (harmonicSum W (2 * P) j (k * α))
    (harmonicSum (fun _ => 1) (2 * P) j (k * α))
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (↑(32 * D : ℕ) : ℝ))]
  push_cast
  linarith only [hh, he, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) D)]

/-- A finite leading-coefficient bound in exactly the form needed from
Weyl's inequality. The input coefficient is arbitrary. -/
def MonomialBound (j P D A : ℕ) : Prop :=
  ∀ x : ℝ, ((↑(2 * P : ℕ) : ℝ) / (↑(32 * D : ℕ) : ℝ)) ≤
    ‖harmonicSum (fun _ => 1) (2 * P) j x‖ →
      ∃ q : ℕ, 0 < q ∧ q ≤ A ∧ ∃ a : ℤ,
        |q * x - a| * (P : ℝ) ^ j ≤ A

theorem Accurate.coarse (h : Accurate j P U W) (hp : 0 < P) (hd : 0 < D)
    (hU : 16 * D ≤ U) (S : Finset ℕ) (hs : S ⊆ primes P)
    (hm : (P : ℝ) ≤ D * ∑ n ∈ S, W n)
    (hnear : ∀ n ∈ S, Near η (α * (n : ℝ) ^ j)) (hη : 512 * D * η ≤ 1)
    (hw : MonomialBound j P D A) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 32 * D * A ∧ ∃ a : ℤ, |b * α - a| * (P : ℝ) ^ j ≤
      (↑(32 * D * A : ℕ) : ℝ) := by
  obtain ⟨k, hk, hk', hc⟩ := h.integer_harmonic hp hd hU S hs hm hnear hη
  obtain ⟨q, hq, hq', a, ha⟩ := hw (k * α) hc
  refine ⟨k * q, Nat.mul_pos hk hq, Nat.mul_le_mul hk'.le hq', a, ?_⟩
  rw [Nat.cast_mul, mul_comm (k : ℝ), mul_assoc]
  exact ha.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by positivity)))

end Chowla.Sieve
