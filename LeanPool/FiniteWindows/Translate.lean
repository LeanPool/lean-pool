/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.RepeatBlock

/-!
# Equality of two translates from all but one comparison

A periodic word and one of its translates cannot differ in just one position per period. No
finite output alphabet or decidable equality is needed.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u} {g : Int → α} {p : Int}

theorem period_mul (h : repeats g p) (t n : Int) : g (t + p * n) = g t := by
  have step (i : Int) (k : Nat) : g (i + p * (k : Int)) = g i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc, h, ih]
  by_cases e : 0 ≤ n
  · simpa only [Int.toNat_of_nonneg e] using step t n.toNat
  have z := step (t + p * n) (-n).toNat
  rw [Int.toNat_of_nonneg (by omega), Int.mul_neg, show t + p * n+ -(p * n) = t by omega] at z
  exact z.symm

theorem one_missing (hp : 0 < p) (h : repeats g p) (a k : Int)
    (same : ∀ t, a ≤ t → t < a + p - 1 → g t = g (t + k)) :
    ∀ t, g t = g (t + k) := by
  let b := a + p - 1
  have reduce (i : Int) :
      g i = g (i + k) ∨ (g i = g b ∧ g (i + k) = g (b + k)) := by
    let j := a + (i - a) % p
    have mem : a ≤ j ∧ j ≤ b := by
      have := Int.emod_nonneg (i - a) (by omega : p ≠ 0)
      have := Int.emod_lt_of_pos (i - a) hp
      unfold j b
      omega
    have r : j + p * ((i - a) / p) = i := by
      have := Int.emod_add_mul_ediv (i - a) p
      unfold j
      omega
    have r₀ := period_mul h j ((i - a) / p)
    have r₁ := period_mul h (j + k) ((i - a) / p)
    rw [r] at r₀
    rw [show j + k + p * ((i - a) / p) = i + k by omega] at r₁
    rw [r₀, r₁]
    by_cases z : j = b
    · right; rw [z]; exact ⟨rfl, rfl⟩
    · left; exact same j mem.1 (by unfold b at *; omega)
  have travel (n : Nat) : g (b + ((n : Int) + 1) * k) = g (b + k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, Int.add_mul _ 1, Int.one_mul, ← Int.add_assoc]
      rcases reduce (b + ((n : Int) + 1) * k) with z | z
      · exact z.symm.trans ih
      · exact z.2
  have ret := travel (p - 1).toNat
  rw [Int.toNat_of_nonneg (by omega), show p - 1 + 1 = p by omega,
    period_mul h] at ret
  intro i
  rcases reduce i with z | z
  · exact z
  · exact z.1.trans (ret.trans z.2.symm)

end DiscreteTheory.Rows
