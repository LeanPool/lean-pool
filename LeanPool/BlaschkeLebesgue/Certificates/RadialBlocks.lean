/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.RadialArithmetic

/-! # Joining independently checked blocks of a radial certificate row -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.RadialArithmetic

/-- The predecessor passed to the next block after reading these candidates. -/
def blockEnd : ℚ → List ℕ → ℚ
  | previous, [] => previous
  | _, x :: xs => blockEnd (x / candidateScale) xs

/-- Select the original row checker for either side of the radial estimate. -/
def blockChecks (pos : Bool) (p : Parameters) (k : ℕ) (previous : ℚ) (xs : List ℕ) : Bool :=
  if pos then positiveChecks p k previous xs else negativeChecks p k previous xs

private theorem blockChecks_nil (pos : Bool) (p : Parameters) (k : ℕ) (previous : ℚ) :
    blockChecks pos p k previous [] = true := by
  cases pos <;> rfl

private theorem blockChecks_cons (pos : Bool) (p : Parameters) (k : ℕ) (previous : ℚ)
    (x : ℕ) (xs : List ℕ) :
    blockChecks pos p k previous (x :: xs) =
      ((if pos then positiveStep else negativeStep) p k previous (x / candidateScale) &&
        blockChecks pos p (k + 1) (x / candidateScale) xs) := by
  cases pos <;> rfl

private theorem blockChecks_append (pos : Bool) (p : Parameters) (k : ℕ) (previous : ℚ)
    (xs ys : List ℕ) :
    blockChecks pos p k previous (xs ++ ys) =
      (blockChecks pos p k previous xs &&
        blockChecks pos p (k + xs.length) (blockEnd previous xs) ys) := by
  induction xs generalizing k previous with
  | nil => simp [blockChecks_nil, blockEnd]
  | cons x xs ih =>
    simp [blockChecks_cons, ih, blockEnd, Bool.and_assoc, Nat.add_assoc, Nat.add_comm 1 xs.length]

private theorem roundedSum_append (p : Parameters) (k : ℕ) (xs ys : List ℕ) :
    roundedSum p k (xs ++ ys) = roundedSum p k xs + roundedSum p (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [roundedSum]
  | cons x xs ih =>
    simp [roundedSum, ih, Int.add_assoc, Nat.add_assoc, Nat.add_comm 1 xs.length]

/-- A block has the stated length, passes each step check and gives the stated rounded ring sum. -/
def BlockVerified (pos : Bool) (p : Parameters) (k : ℕ) (previous : ℚ)
    (xs : List ℕ) (count : ℕ) (total : ℤ) : Prop :=
  xs.length = count ∧ blockChecks pos p k previous xs = true ∧ roundedSum p k xs = total

theorem BlockVerified.append {pos : Bool} {p : Parameters} {k : ℕ} {previous : ℚ}
    {xs ys : List ℕ} {n m : ℕ} {a b : ℤ} (hx : BlockVerified pos p k previous xs n a)
    (hy : BlockVerified pos p (k + n) (blockEnd previous xs) ys m b) :
    BlockVerified pos p k previous (xs ++ ys) (n + m) (a + b) :=
  ⟨by rw [List.length_append, hx.1, hy.1],
   by rw [blockChecks_append, hx.1, hx.2.1, hy.2.1]; rfl,
   by rw [roundedSum_append, hx.1, hx.2.2, hy.2.2]⟩

/-- Assemble the original row check using just the lengths and sums for its scalar tests. -/
theorem checkRow_of_blocks {p : Parameters} {xs ys : List ℕ} {n m : ℕ} {a b : ℤ}
    (hx : BlockVerified true p 1 p.lo xs n a) (hy : BlockVerified false p 1 0 ys m b)
    (hparams : 3 / 5 ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ 60849 / 100000 ∧
      5 / 8 ≤ parameterM p ∧ 1 - p.lo < p.tangentPoint ∧ p.tangentPoint < p.lo ∧
      1 / 3 < p.lo ^ 2 ∧ 0 < 3 * parameterA p - 2 ∧
      0 < n ∧ n < gridSize ∧ 0 < m ∧ m < gridSize)
    (hbound : let c := (2 / 3 - 4 * parameterB p + 8 * ((a + b : ℤ) : ℚ) / roundingScale) /
        (3 * parameterA p - 2)
      c = p.expectedCoefficient ∧ 0 < c ∧ 4144109 / 10000000 < piLower * c) :
    checkRow p xs ys = true := by
  have hp : positiveChecks p 1 p.lo xs = true := hx.2.1
  have hn : negativeChecks p 1 0 ys = true := hy.2.1
  simp only [checkRow, coefficient, hp, hn, hx.1, hy.1, hx.2.2, hy.2.2, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hparams, hbound⟩

end BlaschkeLebesgue.Certificates.RadialArithmetic
