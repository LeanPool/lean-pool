/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.IntervalProgram
public import LeanPool.Hilbert16.Proof.Certificate.DirectedDivision
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Unguarded Taylor term and partial-sum invariants

Source: `literature/source/verify_template.py`, lines 60–67;
DAG node `R01_TaylorTermInvariants`.

This statement concerns the source's rounded term updates without its stopping guard.
The scale, integer division and upward division are the existing program's operations.
The sequences are arbitrary subject to their full initial and recurrence equations;
the consumer `R01_ReducedTaylorLoop` instantiates them by local primitive recursions.
No upper bound on the positive real argument is required. The stopping bound, guarded
state agreement and analytic remainder are separate nodes. In particular, these sums
include the term of index `k` and do not include the final one-unit tail allowance.
-/

@[expose] public section

namespace Hilbert16.Certificate.IntervalProgram

open scoped BigOperators

/-- Rounded Taylor terms and their inclusive sums enclose the exact scaled Taylor terms.

Source: `literature/source/verify_template.py`, lines 60–67;
DAG node `R01_TaylorTermInvariants`. The source supplies the integer recurrence;
the following induction supplies its arithmetic justification.

Proof, following the seven steps of the DAG node:

1. Write `S = scale = 2 ^ 960`, `D j = d * (j + 1)` in integers, and
`t = (a : ℝ) / (d : ℝ)`. Induction on natural powers of two gives `1 ≤ S`.
Since `d > 0` and `j + 1 ≥ 1`, every `D j` is positive. Casts preserve these
signs; thus `t > 0` and `c j = (a : ℝ) / (D j : ℝ) > 0`.

2. Put `A j = (S : ℝ) * t ^ j / (j.factorial : ℝ)`. The factorial successor
identity `Nat.factorial_succ`, the power successor identity and the definition of
`t` give `A (j + 1) = A j * c j`. This is an identity of real quotients.
All factors cleared from denominators are nonzero: `d` and `j + 1` are positive
by step 1 and `j.factorial` is positive by `Nat.factorial_pos`.

3. Induct simultaneously on the assertions `0 ≤ p j`, `(p j : ℝ) ≤ A j`,
`A j ≤ (q j : ℝ)` and `1 ≤ q j`. At zero, both integer terms equal `S`, while
`t ^ 0 = 1` and `0! = 1` imply `A 0 = (S : ℝ)`. Thus both enclosures are
equalities, and both integer sign bounds follow from `1 ≤ S`.

4. For the induction step, multiply the two real enclosure inequalities by the
positive `c j`. Apply `directedDivision_correct.floor_bounds` to numerator
`p j * (a : ℤ)` and denominator `D j`, and apply its `ceil_bounds` to numerator
`q j * (a : ℤ)` and the same denominator. Integer casts preserve multiplication,
so the resulting exact real quotients are `(p j : ℝ) * c j` and
`(q j : ℝ) * c j`. Using the two recurrence hypotheses and step 2 gives
`(p (j + 1) : ℝ) ≤ A (j + 1) ≤ (q (j + 1) : ℝ)`.

5. The lower numerator is nonnegative, so the `nonneg` field of directed division
gives `0 ≤ p (j + 1)`. The upper term is at least one and `a > 0`, so the upper
numerator is positive; the `ceil_pos` field gives `1 ≤ q (j + 1)`. This completes
the simultaneous induction. Composing the two real enclosures and reflecting the
integer casts also gives `p j ≤ q j` for every index. The lower term need not be
strictly positive.

6. Let `L k` and `U k` be the integer sums over `Finset.range (k + 1)` displayed
below. Add the term enclosures to obtain
`(L k : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), A j ≤ (U k : ℝ)`.
Explicitly, the base case is the term-zero enclosure. At the successor, each sum
is its preceding value plus the term at index `k + 1`; add the corresponding
term inequalities. Integer casts commute with finite addition. Distributing the
common factor `S` through the real sum identifies its middle expression with
`(S : ℝ) * P k`, where `P k` is the exact unscaled partial sum below.

7. At zero, `L 0 = U 0 = S`. Since all lower terms are nonnegative, the recurrence
`L (k + 1) = L k + p (k + 1)` proves `S ≤ L k` by induction. Adding the pointwise
integer inequalities `p j ≤ q j` proves `L k ≤ U k`. Combine these facts with
the term invariants, the real sum enclosures and the denominator positivity.

Edge cases: at `k = 0` both enclosures are equalities. For `a = 1, d = S + 1`,
every positive-index lower term is zero and upper term is one; hence the unguarded
sums are `L k = S` and `U k = S + k`. This does not describe a halted guarded
state. The choices `a = d = 1` and `a = 2, d = 1` are allowed, so neither a
strict term enclosure nor `t < 1` is assumed. The excluded value `a = 0` would
give `q 1 = 0` and invalidate `1 ≤ q 1`. Nonpositive denominators are excluded.
-/
theorem taylorTermInvariants (a : ℕ) (d : ℤ) (ha : 0 < a) (hd : 0 < d)
    (p q : ℕ → ℤ) (hp0 : p 0 = scale) (hq0 : q 0 = scale)
    (hp : ∀ j : ℕ, p (j + 1) = p j * (a : ℤ) / (d * ((j + 1 : ℕ) : ℤ)))
    (hq : ∀ j : ℕ,
      q (j + 1) = ceilDiv (q j * (a : ℤ)) (d * ((j + 1 : ℕ) : ℤ))) :
    let t : ℝ := (a : ℝ) / (d : ℝ)
    let L : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.range (k + 1), p j
    let U : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.range (k + 1), q j
    let P : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)
    (∀ j : ℕ, 0 < d * ((j + 1 : ℕ) : ℤ)) ∧
    (∀ k : ℕ,
      0 ≤ p k ∧
      (p k : ℝ) ≤ (scale : ℝ) * t ^ k / (k.factorial : ℝ) ∧
      (scale : ℝ) * t ^ k / (k.factorial : ℝ) ≤ (q k : ℝ) ∧
      1 ≤ q k ∧ scale ≤ L k ∧ L k ≤ U k ∧
      (L k : ℝ) ≤ (scale : ℝ) * P k ∧ (scale : ℝ) * P k ≤ (U k : ℝ)) := by
  dsimp only
  let t : ℝ := (a : ℝ) / (d : ℝ)
  let A : ℕ → ℝ := fun j ↦ (scale : ℝ) * t ^ j / (j.factorial : ℝ)
  have hscale : 1 ≤ scale := one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  have haInt : 0 < (a : ℤ) := Nat.cast_pos.mpr ha
  have hden (j : ℕ) : 0 < d * ((j + 1 : ℕ) : ℤ) :=
    mul_pos hd (Nat.cast_pos.mpr (Nat.succ_pos j))
  have hcoeff (j : ℕ) : 0 ≤ (a : ℝ) / ((d * ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) :=
    (div_pos (Nat.cast_pos.mpr ha) (Int.cast_pos.mpr (hden j))).le
  have hA (j : ℕ) : A (j + 1) =
      A j * ((a : ℝ) / ((d * ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
    simp only [A, t, pow_succ, Nat.factorial_succ, Nat.cast_mul, Int.cast_mul,
      Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, Int.cast_natCast,
      div_eq_mul_inv, mul_inv_rev]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  have hterm (k : ℕ) :
      0 ≤ p k ∧ (p k : ℝ) ≤ A k ∧ A k ≤ (q k : ℝ) ∧ 1 ≤ q k := by
    induction k with
    | zero =>
        simpa [A, hp0, hq0] using And.intro (le_trans (by decide : (0 : ℤ) ≤ 1)
          hscale) (And.intro (le_refl (scale : ℝ)) (And.intro
            (le_refl (scale : ℝ)) hscale))
    | succ k ih =>
        obtain ⟨hpnonneg, hplower, hqupper, hqone⟩ := ih
        have hfloor := (directedDivision_correct.floor_bounds
          (p k * (a : ℤ)) (d * ((k + 1 : ℕ) : ℤ)) (hden k)).1
        have hceil := (directedDivision_correct.ceil_bounds
          (q k * (a : ℤ)) (d * ((k + 1 : ℕ) : ℤ)) (hden k)).2
        rw [Int.cast_mul (p k) (a : ℤ), Int.cast_natCast, mul_div_assoc] at hfloor
        rw [Int.cast_mul (q k) (a : ℤ), Int.cast_natCast, mul_div_assoc] at hceil
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hp]
          exact (directedDivision_correct.nonneg _ _
            (mul_nonneg hpnonneg haInt.le) (hden k)).1
        · rw [hp, hA]
          exact hfloor.trans (mul_le_mul_of_nonneg_right hplower (hcoeff k))
        · rw [hq, hA]
          exact (mul_le_mul_of_nonneg_right hqupper (hcoeff k)).trans hceil
        · rw [hq]
          exact directedDivision_correct.ceil_pos _ _
            (mul_pos (lt_of_lt_of_le (by decide : (0 : ℤ) < 1) hqone) haInt) (hden k)
  refine ⟨hden, fun k ↦ ?_⟩
  refine ⟨(hterm k).1, (hterm k).2.1, (hterm k).2.2.1, (hterm k).2.2.2, ?_⟩
  have hpq (j : ℕ) : p j ≤ q j :=
    Int.cast_le.mp ((hterm j).2.1.trans (hterm j).2.2.1)
  induction k with
  | zero => simp [hp0, hq0]
  | succ k ih =>
      simp only [Finset.sum_range_succ, Int.cast_add, mul_add] at ih ⊢
      obtain ⟨hscaleSum, hsumOrder, hsumLower, hsumUpper⟩ := ih
      refine ⟨?_, add_le_add hsumOrder (hpq (k + 1)), ?_, ?_⟩
      · exact hscaleSum.trans (le_add_of_nonneg_right (hterm (k + 1)).1)
      · exact add_le_add hsumLower (by simpa only [A, mul_div_assoc] using
          (hterm (k + 1)).2.1)
      · exact add_le_add hsumUpper (by simpa only [A, mul_div_assoc] using
          (hterm (k + 1)).2.2.1)

end Hilbert16.Certificate.IntervalProgram
