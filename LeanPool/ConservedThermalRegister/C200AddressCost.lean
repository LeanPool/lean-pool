/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200AddressPeel

/-! # Polynomial time and signed intermediate sizes of the actual inverse-charge routine -/

@[expose] public section

namespace C200.Coding.InnerBits
open U3

/-- Both signed register recurrence states have only linearly many bits in
their index, even though the underlying signed values can be exponential. -/
theorem adjacent_bound (n : ℕ) :
    |(adjacent n).1| ≤ (5 : ℤ) ^ n ∧ |(adjacent n).2| ≤ (5 : ℤ) ^ n := by
  induction n with
  | zero => norm_num [adjacent]
  | succ n ih =>
    rcases ih with ⟨a, b⟩
    simp only [adjacent, pow_succ]
    have t := abs_add_le (adjacent n).2 (-(4 * (adjacent n).1))
    rw [← sub_eq_add_neg, abs_neg, abs_mul] at t; norm_num at t
    constructor <;> linarith [show (0 : ℤ) ≤ 5 ^ n by positivity]

/-- Exact parity peeling cannot increase the envelope when both its input and
its signed terminal coefficient fit within that envelope. -/
theorem peel_bound {n : ℕ} {y B : ℤ} (hy : |y| ≤ B) (hf : |F (n + 1)| ≤ B) :
    |peel (F (n + 1)) y| ≤ B := by
  have E := peel_exact y n
  have yy := abs_le.mp hy
  have ff := abs_le.mp hf
  have bb : 0 ≤ B := (abs_nonneg y).trans hy
  cases H : lastBit y <;> simp [H, bit] at E <;> apply abs_le.mpr <;> constructor <;> linarith

/-- Execution stack of intermediate signed charges; the last entry is the
terminal quotient and all others are consumed in descending coefficient order. -/
def stack : (d : ℕ) → ℤ → List ℤ
  | 0, y => [y]
  | n + 1, y => y :: stack n (peel (adjacent n).2 y)

/-- One envelope for every integer consumed by the global inverse; applies to
negative intermediate charges as well as the original unsigned residue. -/
theorem stack_bound (d : ℕ) {y B : ℤ} (hy : |y| ≤ B) (dom : (5 : ℤ) ^ d ≤ B) :
    ∀ z ∈ stack d y, |z| ≤ B := by
  induction d generalizing y with
  | zero =>
    intro z hz
    simpa [stack] using (List.mem_singleton.mp (show z ∈ [y] from hz) ▸ hy : |z| ≤ B)
  | succ n
    ih =>
    have small : (5 : ℤ) ^ n ≤ B :=
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)).trans dom
    have f : |F (n + 1)| ≤ B := ((adjacent_eq n) ▸ (adjacent_bound n).2).trans small
    intro z hz
    rcases List.mem_cons.mp (show z ∈ y :: stack n (peel (adjacent n).2 y) from hz) with H | H
    · simpa [H] using hy
    · apply ih (y := peel (adjacent n).2 y) _ small z H
      rw [adjacent_eq]; exact peel_bound hy f

/-- Input and every intermediate in an actual global-charge inversion fit
within 3d+1 magnitude bits irrespective of the noise path. -/
theorem native_stack (d : ℕ) (g : G d) : ∀ z ∈ stack d (g.val : ℤ), |z| ≤ (2 : ℤ) ^ (3 * d) :=
  by
  have hi : (5 : ℤ) ^ d ≤ (2 : ℤ) ^ (3 * d) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  apply stack_bound _ _ hi
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have v : (g.val : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast g.val_lt.le
  exact v.trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- Count one signed recurrence-update step per generated pair. -/
def getWeight : ℕ → (ℤ × ℤ) × ℕ
  | 0 => ((0, 1), 0)
  | n + 1 =>
    let v := getWeight n;
    ((v.1.2, v.1.2 - 4 * v.1.1), v.2 + 1)

/-- The counted recurrence computes the manuscript's two actual coefficients. -/
theorem getWeight_spec (d : ℕ) : getWeight d = (adjacent d, d) := by
  induction d with
  | zero => rfl
  | succ d ih => simp [getWeight, adjacent, ih]

/-- Materializes the decoded word once, counting each recurrence update and
each parity/subtract/halve coordinate step. No search across 2^d inputs. -/
def unpackBuf : (d : ℕ) → ℤ → Vector Bool d × ℕ
  | 0, _ => (#v[], 0)
  | n + 1, y =>
    let w := getWeight n
    let rest := unpackBuf n (peel w.1.2 y)
    (rest.1.push (lastBit y), rest.2 + w.2 + 1)

/-- Recursively rebuilt coefficients cost only quadratically many updates per
global register; the actual output is precisely the inverse charge bit for
every site index. -/
theorem unpackBuf_spec (d : ℕ) (y : ℤ) :
    (∀ i : Fin d, (unpackBuf d y).1[i] = unpack d y i) ∧ (unpackBuf d y).2 ≤ d ^ 2 := by
  induction d generalizing y with
  | zero => exact ⟨fun i => Fin.elim0 i, by simp [unpackBuf]⟩
  | succ n ih =>
    have h := ih (peel (adjacent n).2 y)
    constructor
    · intro i; refine Fin.lastCases ?_ (fun z => ?_) i
      · simp [unpackBuf, unpack, getWeight_spec]
      · simpa [unpackBuf, unpack, getWeight_spec, z.isLt] using h.1 z
    · simp [unpackBuf, getWeight_spec]; nlinarith only [h.2]

end C200.Coding.InnerBits
