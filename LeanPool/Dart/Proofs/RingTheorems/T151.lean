/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P39.Def
public import LeanPool.Dart.RingProperties.P41.Def

/-! # Database of Ring Theory logic entry 000151 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000151`: "ring is orthogonally finite ⟹ ring is Dedekind finite".

Proved by contraposition. If `R` is not Dedekind finite, pick `a b : R` with `a * b = 1` but
`b * a ≠ 1`. Then `p := 1 - b * a` is a nonzero idempotent killed on the left by `a` and on the
right by `b` (`a * p = 0`, `p * b = 0`), and the "matrix units on the diagonal"
`eₙ := bⁿ * p * aⁿ` form an infinite family of nonzero pairwise-orthogonal idempotents
(Lam, *Lectures on Modules and Rings*, §6C / Exercise 1.8). -/
@[dart_ring_theorem]
theorem T151 : P39 R → P41 R := by
  dsimp [P39, P41]
  intro h
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hba
  -- `aⁿ * bⁿ = 1` for every `n`.
  have hpow : ∀ n : ℕ, a ^ n * b ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, pow_succ' b n, mul_assoc, ← mul_assoc a b, hab, one_mul, ih]
  set p : R := 1 - b * a with hp
  have hap : a * p = 0 := by rw [hp, mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
  have hpb : p * b = 0 := by rw [hp, sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]
  have hbaba : b * a * (b * a) = b * a := by
    rw [mul_assoc b a (b * a), ← mul_assoc a b a, hab, one_mul]
  have hpp : p * p = p := by
    rw [hp, sub_mul, one_mul, mul_sub, mul_one, hbaba, sub_self, sub_zero]
  -- `p` is annihilated by any positive power of `a` on the left / of `b` on the right.
  have hapow : ∀ d : ℕ, a ^ (d + 1) * p = 0 := by
    intro d
    rw [pow_succ a d, mul_assoc, hap, mul_zero]
  have hpbpow : ∀ d : ℕ, p * b ^ (d + 1) = 0 := by
    intro d
    rw [pow_succ' b d, ← mul_assoc, hpb, zero_mul]
  refine h ⟨fun n => b ^ n * p * a ^ n, ⟨fun n => ?_, fun i j hij => ?_⟩, fun n hn => ?_⟩
  · -- idempotent
    change (b ^ n * p * a ^ n) * (b ^ n * p * a ^ n) = b ^ n * p * a ^ n
    calc (b ^ n * p * a ^ n) * (b ^ n * p * a ^ n)
        = b ^ n * p * (a ^ n * b ^ n) * p * a ^ n := by simp only [mul_assoc]
      _ = b ^ n * p * a ^ n := by rw [hpow, mul_one, mul_assoc (b ^ n) p p, hpp]
  · -- pairwise orthogonal
    change (b ^ i * p * a ^ i) * (b ^ j * p * a ^ j) = 0
    have key : b ^ i * p * a ^ i * (b ^ j * p * a ^ j)
        = b ^ i * (p * (a ^ i * b ^ j) * p) * a ^ j := by simp only [mul_assoc]
    rw [key]
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · -- `i < j`: `aⁱ * bʲ = b^(j - i)` with `j - i ≥ 1`, and `p * b^(j-i) = 0`.
      obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
      have hmid : a ^ i * b ^ (i + (d + 1)) = b ^ (d + 1) := by
        rw [pow_add, ← mul_assoc, hpow, one_mul]
      rw [hmid, hpbpow, zero_mul, mul_zero, zero_mul]
    · -- `j < i`: `aⁱ * bʲ = a^(i - j)` with `i - j ≥ 1`, and `a^(i-j) * p = 0`.
      obtain ⟨d, rfl⟩ : ∃ d, i = j + (d + 1) := ⟨i - j - 1, by omega⟩
      have hmid : a ^ (j + (d + 1)) * b ^ j = a ^ (d + 1) := by
        rw [add_comm j (d + 1), pow_add, mul_assoc, hpow, mul_one]
      rw [hmid, mul_assoc p (a ^ (d + 1)) p, hapow]
      simp
  · -- nonzero
    replace hn : b ^ n * p * a ^ n = 0 := hn
    apply hba
    have key : (a ^ n * b ^ n) * p * (a ^ n * b ^ n) = 0 := by
      rw [show (a ^ n * b ^ n) * p * (a ^ n * b ^ n) = a ^ n * (b ^ n * p * a ^ n) * b ^ n by
        simp only [mul_assoc], hn, mul_zero, zero_mul]
    rw [hpow, one_mul, mul_one, hp, sub_eq_zero] at key
    exact key.symm

end DartLean
