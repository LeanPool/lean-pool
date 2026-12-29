/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.PowerRoots
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The root-count loss in the expansion bound

Every prime power contributes at most twice the fixed power to the
root count. Its totient is at least half the modulus. Only primes
below the fixed threshold `(4d)^2` need an extra constant.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

/-- Fixed loss for the small prime factors. -/
def rootLoss (d : ℕ) : ℝ := (4 * (d : ℝ)) ^ ((4 * d) ^ 2)

/-- Number of distinct prime factors of `b` below the degree-dependent cutoff. -/
def smallCount (d b : ℕ) : ℕ := (b.primeFactors.filter (fun p => p < (4 * d) ^ 2)).card

theorem smallCount_le (d b : ℕ) : smallCount d b ≤ (4 * d) ^ 2 := by
  have hsub : b.primeFactors.filter (fun p => p < (4 * d) ^ 2) ⊆ range ((4 * d) ^ 2) :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  simpa only [smallCount, card_range] using card_le_card hsub

theorem smallCount_mul (d : ℕ) {b n : ℕ} (h : Nat.Coprime b n) :
    smallCount d (b * n) = smallCount d b + smallCount d n := by
  unfold smallCount
  rw [h.primeFactors_mul, filter_union,
    card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      h.disjoint_primeFactors)]

theorem two_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    p ^ k ≤ 2 * (p ^ k).totient := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_left_comm]
  have hp₂ := hp.two_le
  exact Nat.mul_le_mul_left _ (by omega)

theorem rootCount_prime_pow_sqrt {p k d : ℕ} (hp : p.Prime) (hk : 0 < k) (hd : 0 < d) :
    (rootCount (p ^ k) d : ℝ) * Real.sqrt (p ^ k : ℕ) ≤
      (4 * (d : ℝ)) ^ smallCount d (p ^ k) * (p ^ k).totient := by
  have hK : (rootCount (p ^ k) d : ℝ) ≤ 2 * (d : ℝ) :=
    by exact_mod_cast rootCount_prime_pow hp k d hd
  have hφ : ((p ^ k : ℕ) : ℝ) ≤ 2 * ((p ^ k).totient : ℝ) :=
    by exact_mod_cast two_totient_prime_pow hp hk
  have h₁ : 1 ≤ ((p ^ k : ℕ) : ℝ) :=
    by exact_mod_cast (show 1 ≤ p ^ k from Nat.one_le_pow k p hp.pos)
  refine (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)).trans ?_
  rw [smallCount, Nat.primeFactors_prime_pow hk.ne' hp]
  by_cases h : p < (4 * d) ^ 2
  · simp only [filter_singleton, h, ite_true, card_singleton, pow_one]
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr h₁)
    nlinarith [mul_le_mul_of_nonneg_left (hs.trans hφ) (Nat.cast_nonneg (α := ℝ) d)]
  · simp only [filter_singleton, h, ite_false, card_empty, pow_zero, one_mul]
    have h₀ : (4 * d) ^ 2 ≤ p ^ k := (le_of_not_gt h).trans (Nat.le_self_pow hk.ne' p)
    have hs : 4 * (d : ℝ) ≤ Real.sqrt (p ^ k : ℕ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast h₀)
    have hs₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (p ^ k))
    nlinarith [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (p ^ k : ℕ))]

theorem rootCount_sqrt_aux {d : ℕ} (hd : 0 < d) (b : ℕ) :
    (rootCount b d : ℝ) * Real.sqrt b ≤
      (4 * (d : ℝ)) ^ smallCount d b * b.totient := by
  induction b using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [smallCount, rootCount_one]
  | Nat.multiplicity_prime_pow p k hp hk => exact rootCount_prime_pow_sqrt hp hk hd
  | coprime b n hb hn h ihb ihn =>
    have : NeZero b := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    rw [rootCount_mul h, smallCount_mul d h, Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), pow_add]
    rw [mul_mul_mul_comm (rootCount b d : ℝ),
      mul_mul_mul_comm ((4 * (d : ℝ)) ^ smallCount d b)]
    exact mul_le_mul ihb ihn (by positivity) (by positivity)

theorem rootCount_sqrt {d : ℕ} (hd : 0 < d) (b : ℕ) :
    (rootCount b d : ℝ) * Real.sqrt b ≤ rootLoss d * b.totient := by
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact (rootCount_sqrt_aux hd b).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) (smallCount_le d b)) (by positivity))

/-- A modulus saving uniform in the modulus with an explicit constant depending only on d. -/
theorem rootCount_ratio {d : ℕ} (hd : 0 < d) (b : ℕ) [NeZero b] :
    (rootCount b d : ℝ) / b.totient ≤ rootLoss d / Real.sqrt b := by
  have hφ : 0 < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos b)
  have hb : 0 < (b : ℝ) := by exact_mod_cast NeZero.pos b
  exact (div_le_div_iff₀ hφ (by positivity)).mpr (rootCount_sqrt hd b)

end Chowla.PrimeTwist.Spectrum
