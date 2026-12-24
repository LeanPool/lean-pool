/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200RivalMeter

/-! # Bit widths of the actual exact greedy and expurgation comparisons -/

@[expose] public section

namespace C200.Coding.InnerScan
open C200.Coding U3 Finset
variable {L j : ℕ}

/-- The sum of at most two directed risks per old word cannot exceed 2jD
when every native displacement numerator is bounded by its denominator D. -/
theorem bump_width (n : G L → ℕ) (D : ℕ) (bd : ∀ x, n x ≤ D) (c : Fin j → G L) (x : G L) :
    bumpNum n c x ≤ 2 * j * D := by
  unfold bumpNum
  calc
    _ ≤ ∑ _ : Fin j, (D + D) := sum_le_sum (fun i _ => Nat.add_le_add (bd _) (bd _))
    _ = _ := by simp; ring

/-- Directed per-word sums also stay bounded throughout the nonnegative traversal. -/
theorem word_width (n : G L → ℕ) (D : ℕ) (bd : ∀ x, n x ≤ D) (c : Fin j → G L) (i : Fin j) :
    wordNum n c i ≤ j * D := by
  unfold wordNum
  calc
    _ ≤ ∑ _ : Fin j, D := by apply sum_le_sum; intro z _; split <;> simp [bd]
    _ = _ := by simp

/-- Actual accumulator on all scalar displacements, before multiplying by the threshold. -/
theorem all_width (n : G L → ℕ) (D : ℕ) (bd : ∀ x, n x ≤ D) : (∑ x, n x) ≤ (2 ^ L) * D := by
  calc
    _ ≤ ∑ _ : G L, D := sum_le_sum (fun i _ => bd _)
    _ = _ := by simp [G, ZMod.card]

/-- The same explicit binary bit window controls both integer operands in the
actual expurgation test. Probability magnitudes do not have to be restored as
unbounded rationals: D=2^P cancels and contributes P bits here, not D bits. -/
theorem expurgation_bits (n : G L → ℕ) (P w : ℕ) (bd : ∀ x, n x ≤ 2 ^ P)
    (c : Fin (2 * 2 ^ w) → G L) (i : Fin (2 * 2 ^ w)) :
    (2 ^ L) * wordNum n c i < 2 ^ (P + L + w + 3) ∧
      2 * (2 * 2 ^ w - 1) * (∑ z, n z) < 2 ^ (P + L + w + 3) :=
  by
  have l : (2 ^ L) * wordNum n c i ≤ (2 ^ L) * (2 * 2 ^ w * 2 ^ P) :=
    Nat.mul_le_mul_left _ (word_width n _ bd c i)
  have s := all_width n _ bd
  have r : 2 * (2 * 2 ^ w - 1) * (∑ z, n z) ≤ 2 * (2 * 2 ^ w) * (2 ^ L * 2 ^ P) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) s
  have base : 0 < (2 : ℕ) ^ P * 2 ^ L * 2 ^ w := by positivity
  constructor
  · apply lt_of_le_of_lt l
    simp only [pow_add]; nlinarith only [base]
  · apply lt_of_le_of_lt r
    simp only [pow_add]; nlinarith only [base]

/-- Expurgation is one pass over 2m words, each with at most 2m directed
lookups. The initial full displacement sum need only be evaluated once. -/
def keepMeter (n : G L → ℕ) (c : Fin (2 * j) → G L) : Finset (Fin (2 * j)) × ℕ :=
  let total := ∑ z, n z
  let rows :=
    Vector.ofFn fun i : Fin (2 * j) =>
      let scored : ℕ × ℕ := ∑ z : Fin (2 * j), (if i = z then 0 else n (c z - c i), 1)
      (decide ((2 ^ L) * scored.1 ≤ 2 * (2 * j - 1) * total), scored.2)
  (univ.filter (fun i => rows[i].1), 2 ^ L + ∑ i : Fin (2 * j), rows[i].2)

/-- Exact tie-inclusive retained set on the actual book, with total number
of charged row-entry visits including zero diagonal tests. -/
theorem keepMeter_spec (n : G L → ℕ) (c : Fin (2 * j) → G L) :
    keepMeter n c = (intRetained n c, 2 ^ L + (2 * j) ^ 2) :=
  by
  apply Prod.ext
  · ext i; change i ∈ (keepMeter n c).1 ↔ i ∈ intRetained n c
    rw [intRetained, Finset.mem_filter]
    simp [keepMeter, wordNum, Prod.fst_sum]
  · simp [keepMeter, Prod.snd_sum, pow_two]

end C200.Coding.InnerScan
