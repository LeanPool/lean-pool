/-
Copyright (c) 2027 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.GaussCyclotomy.Periods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The periods for `n = 19` and `n = 17`

C. F. Gauss, *Disquisitiones Arithmeticae* (1801), section VII, arts. 353 and 354, in *Werke* I
(Göttingen, 1863), pp. 433–440.

The equations between the periods for the two examples of Gauss. They are proved for each `a` not
divisible by `n` in place of `1`, so that Gauss's equations for the other periods are contained in
them. The equations for `n = 17` lead to the cosine of the seventeenth part of the circle in
`Constructible.lean`. The numerical values of the roots are not formalized.

Art. 354 has `½ (2, 1) ± i √(4 - (2, 1)²)` for the roots of `x x - (2, 1) x + 1 = 0`; a factor `½`
is missing before `i`.
-/

@[expose] public section

namespace GaussCyclotomy

open Finset Polynomial

/-! ### Arts. 345, 346, 351, 353: the example `n = 19` -/

section Examples

variable {K : Type*} [Field K] {r : K}

theorem br_expl {n : ℕ} [NeZero n] (hr : IsPrimitiveRoot r n) (a c : ZMod n) :
    br hr (a * c) = br hr a ^ c.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val]

theorem per_expl {n : ℕ} [NeZero n] (hr : IsPrimitiveRoot r n) (a b h : ZMod n) (f : ℕ) :
    per (br hr) h f (a * b) = ∑ k ∈ range f, br hr a ^ (b * h ^ k).val := by
  simp only [per, mul_assoc, br_expl]

theorem per_expl' {n : ℕ} [NeZero n] (hr : IsPrimitiveRoot r n) (a h : ZMod n) (f : ℕ) :
    per (br hr) h f a = ∑ k ∈ range f, br hr a ^ (h ^ k).val := by
  simp only [per, br_expl]

theorem geom {n : ℕ} [Fact n.Prime] (hr : IsPrimitiveRoot r n) {a : ZMod n} (ha : a ≠ 0) :
    ∑ i ∈ range n, br hr a ^ i = 0 := by
  have h1 : br hr a ≠ 1 := fun h ↦ ha ((br_inj hr).1 (h.trans (AddChar.map_zero_eq_one _).symm))
  have h2 : br hr a ^ n = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one]
  have h3 := mul_geom_sum (br hr a) n
  rw [h2, sub_self] at h3
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h1)

scoped instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
scoped instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- Arts. 345, 346, 353: for `n = 19` the products of the periods of six terms. Here `a` is any
number not divisible by `19`; for `a = 1` these are the periods `(6, 1)`, `(6, 2)`, `(6, 4)`. -/
theorem prod_19 (hr : IsPrimitiveRoot r 19) {a : ZMod 19} (ha : a ≠ 0) :
    per (br hr) 8 6 a + per (br hr) 8 6 (a * 2) + per (br hr) 8 6 (a * 4) = -1 ∧
    per (br hr) 8 6 a ^ 2 = 6 + 2 * per (br hr) 8 6 a + per (br hr) 8 6 (a * 2) +
        2 * per (br hr) 8 6 (a * 4) ∧
    per (br hr) 8 6 a * per (br hr) 8 6 (a * 2) = per (br hr) 8 6 a +
        2 * per (br hr) 8 6 (a * 2) + 3 * per (br hr) 8 6 (a * 4) ∧
    per (br hr) 8 6 (a * 2) = 4 - per (br hr) 8 6 a ^ 2 ∧
    per (br hr) 8 6 (a * 4) = -5 - per (br hr) 8 6 a + per (br hr) 8 6 a ^ 2 := by
  have hS := geom hr ha
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hS
  have p6_1 : per (br hr) 8 6 a = br hr a ^ 1 + br hr a ^ 8 + br hr a ^ 7 + br hr a ^ 18 +
      br hr a ^ 11 + br hr a ^ 12 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p6_2 : per (br hr) 8 6 (a * 2) = br hr a ^ 2 + br hr a ^ 16 + br hr a ^ 14 +
      br hr a ^ 17 + br hr a ^ 3 + br hr a ^ 5 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p6_4 : per (br hr) 8 6 (a * 4) = br hr a ^ 4 + br hr a ^ 13 + br hr a ^ 9 + br hr a ^ 15 +
      br hr a ^ 6 + br hr a ^ 10 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  simp only [p6_1, p6_2, p6_4]
  generalize br hr a = x at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1 * x ^ 0) * hS
  · linear_combination (-6 * x ^ 0 + 4 * x ^ 1 + 2 * x ^ 2 + -1 * x ^ 3 + -1 * x ^ 4 +
        1 * x ^ 5 + -1 * x ^ 6 + 2 * x ^ 8 + -2 * x ^ 10 + 2 * x ^ 12 + -1 * x ^ 17 +
        1 * x ^ 18) * hS
  · linear_combination (-1 * x ^ 1 + -1 * x ^ 2 + 1 * x ^ 3 + -1 * x ^ 4 + 1 * x ^ 7 +
        -1 * x ^ 9 + 1 * x ^ 10 + 1 * x ^ 11 + -1 * x ^ 13 + 1 * x ^ 14 + -1 * x ^ 15 +
        1 * x ^ 17) * hS
  · linear_combination (-4 * x ^ 0 + 4 * x ^ 1 + 2 * x ^ 2 + -1 * x ^ 3 + -1 * x ^ 4 +
        1 * x ^ 5 + -1 * x ^ 6 + 2 * x ^ 8 + -2 * x ^ 10 + 2 * x ^ 12 + -1 * x ^ 17 +
        1 * x ^ 18) * hS
  · linear_combination (5 * x ^ 0 + -4 * x ^ 1 + -2 * x ^ 2 + 1 * x ^ 3 + 1 * x ^ 4 +
        -1 * x ^ 5 + 1 * x ^ 6 + -2 * x ^ 8 + 2 * x ^ 10 + -2 * x ^ 12 + 1 * x ^ 17 +
        -1 * x ^ 18) * hS

/-- Art. 351: the cubic equation for the periods of six terms. -/
theorem cubic_19 (hr : IsPrimitiveRoot r 19) {a : ZMod 19} (ha : a ≠ 0) :
    per (br hr) 8 6 a ^ 3 + per (br hr) 8 6 a ^ 2 - 6 * per (br hr) 8 6 a - 7 = 0 := by
  have hS := geom hr ha
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hS
  have p6_1 : per (br hr) 8 6 a = br hr a ^ 1 + br hr a ^ 8 + br hr a ^ 7 + br hr a ^ 18 +
      br hr a ^ 11 + br hr a ^ 12 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  simp only [p6_1]
  generalize br hr a = x at *
  linear_combination (-7 * x ^ 0 + 1 * x ^ 1 + 7 * x ^ 2 + -1 * x ^ 4 + -6 * x ^ 7 + 2 * x ^ 8 +
      9 * x ^ 9 + -2 * x ^ 10 + -9 * x ^ 11 + 2 * x ^ 12 + 9 * x ^ 13 + -1 * x ^ 14 +
      1 * x ^ 15 + 2 * x ^ 16 + -4 * x ^ 17 + -7 * x ^ 18 + 9 * x ^ 19 + 6 * x ^ 20 +
      -3 * x ^ 21 + -3 * x ^ 22 + 3 * x ^ 23 + 3 * x ^ 26 + -3 * x ^ 28 + 3 * x ^ 30 +
      -1 * x ^ 35 + 1 * x ^ 36) * hS

/-- Arts. 351, 353: the coefficients of the cubic equation
`x³ - (6, 1) x² + ((6, 1) + (6, 4)) x - 2 - (6, 2) = 0`, whose roots are the periods of two terms
`(2, 1)`, `(2, 7)`, `(2, 8)`. -/
theorem two_19 (hr : IsPrimitiveRoot r 19) {a : ZMod 19} (ha : a ≠ 0) :
    per (br hr) 18 2 a + per (br hr) 18 2 (a * 7) + per (br hr) 18 2 (a * 8) = per (br hr) 8 6 a ∧
    per (br hr) 18 2 a * per (br hr) 18 2 (a * 7) +
        per (br hr) 18 2 (a * 7) * per (br hr) 18 2 (a * 8) +
        per (br hr) 18 2 (a * 8) * per (br hr) 18 2 a = per (br hr) 8 6 a +
        per (br hr) 8 6 (a * 4) ∧
    per (br hr) 18 2 a * per (br hr) 18 2 (a * 7) * per (br hr) 18 2 (a * 8) = 2 +
        per (br hr) 8 6 (a * 2) := by
  have hS := geom hr ha
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hS
  have p2_1 : per (br hr) 18 2 a = br hr a ^ 1 + br hr a ^ 18 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_7 : per (br hr) 18 2 (a * 7) = br hr a ^ 7 + br hr a ^ 12 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_8 : per (br hr) 18 2 (a * 8) = br hr a ^ 8 + br hr a ^ 11 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p6_1 : per (br hr) 8 6 a = br hr a ^ 1 + br hr a ^ 8 + br hr a ^ 7 + br hr a ^ 18 +
      br hr a ^ 11 + br hr a ^ 12 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p6_2 : per (br hr) 8 6 (a * 2) = br hr a ^ 2 + br hr a ^ 16 + br hr a ^ 14 +
      br hr a ^ 17 + br hr a ^ 3 + br hr a ^ 5 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p6_4 : per (br hr) 8 6 (a * 4) = br hr a ^ 4 + br hr a ^ 13 + br hr a ^ 9 + br hr a ^ 15 +
      br hr a ^ 6 + br hr a ^ 10 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  simp only [p2_1, p2_7, p2_8, p6_1, p6_2, p6_4]
  generalize br hr a = x at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (0) * hS
  · linear_combination (-1 * x ^ 1 + 1 * x ^ 2 + -1 * x ^ 4 + 1 * x ^ 5 + -1 * x ^ 6 +
        1 * x ^ 8 + -1 * x ^ 10 + 1 * x ^ 12) * hS
  · linear_combination (-2 * x ^ 0 + 2 * x ^ 1 + -1 * x ^ 2 + 1 * x ^ 4 + -1 * x ^ 5 +
        1 * x ^ 6 + -1 * x ^ 14 + 1 * x ^ 15 + -1 * x ^ 17 + 1 * x ^ 18 + -1 * x ^ 19 +
        1 * x ^ 20 + -1 * x ^ 22 + 1 * x ^ 23) * hS

/-- Arts. 353, 355: the recursion for the periods of two terms (`n` odd). -/
theorem two_rec {n : ℕ} [NeZero n] (hr : IsPrimitiveRoot r n) (a b : ZMod n) :
    per (br hr) (-1) 2 (a + b) =
      per (br hr) (-1) 2 a * per (br hr) (-1) 2 b - per (br hr) (-1) 2 (a - b) := by
  rw [per_mul (by norm_num)]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, mul_one, pow_one]
  have h := per_shift (ψ := br hr) (h := (-1 : ZMod n)) (f := 2) (by norm_num) (a - b) 1
  rw [← h]
  have e : (a - b) * (-1) ^ 1 = a * -1 + b := by ring
  rw [e]
  ring

/-- Art. 353: the periods `(2, 2)`, …, `(2, 9)` as polynomials in `q = (2, 1)`. They are the
formulas for the cosines of the multiples of an angle. -/
theorem multiples {n : ℕ} [NeZero n] (hr : IsPrimitiveRoot r n) (q : K)
    (hq : q = per (br hr) (-1) 2 1) :
    per (br hr) (-1) 2 2 = q ^ 2 - 2 ∧ per (br hr) (-1) 2 3 = q ^ 3 - 3 * q ∧
    per (br hr) (-1) 2 4 = q ^ 4 - 4 * q ^ 2 + 2 ∧
    per (br hr) (-1) 2 5 = q ^ 5 - 5 * q ^ 3 + 5 * q ∧
    per (br hr) (-1) 2 6 = q ^ 6 - 6 * q ^ 4 + 9 * q ^ 2 - 2 ∧
    per (br hr) (-1) 2 7 = q ^ 7 - 7 * q ^ 5 + 14 * q ^ 3 - 7 * q ∧
    per (br hr) (-1) 2 8 = q ^ 8 - 8 * q ^ 6 + 20 * q ^ 4 - 16 * q ^ 2 + 2 ∧
    per (br hr) (-1) 2 9 = q ^ 9 - 9 * q ^ 7 + 27 * q ^ 5 - 30 * q ^ 3 + 9 * q := by
  have step (k : ZMod n) : per (br hr) (-1) 2 (k + 1) =
      per (br hr) (-1) 2 k * q - per (br hr) (-1) 2 (k - 1) := by rw [hq, two_rec]
  have h0 : per (br hr) (-1) 2 (0 : ZMod n) = 2 := by rw [per_zero]; norm_num
  have h2 := step 1
  rw [sub_self, h0, ← hq] at h2
  norm_num at h2
  have h3 := step 2
  norm_num at h3
  have h4 := step 3
  norm_num at h4
  have h5 := step 4
  norm_num at h5
  have h6 := step 5
  norm_num at h6
  have h7 := step 6
  norm_num at h7
  have h8 := step 7
  norm_num at h8
  have h9 := step 8
  norm_num at h9
  rw [← hq, h2] at h3
  rw [h2, h3] at h4
  rw [h3, h4] at h5
  rw [h4, h5] at h6
  rw [h5, h6] at h7
  rw [h6, h7] at h8
  rw [h7, h8] at h9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2]; ring
  · rw [h3]; ring
  · rw [h4]; ring
  · rw [h5]; ring
  · rw [h6]; ring
  · rw [h7]; ring
  · rw [h8]; ring
  · rw [h9]; ring

/-! ### Art. 354: the example `n = 17` -/

/-- Art. 354: for `n = 17` the two periods of eight terms are the roots of `x x + x - 4 = 0`. -/
theorem eight_17 (hr : IsPrimitiveRoot r 17) {a : ZMod 17} (ha : a ≠ 0) :
    per (br hr) 9 8 a + per (br hr) 9 8 (a * 3) = -1 ∧
    per (br hr) 9 8 a * per (br hr) 9 8 (a * 3) = -4 ∧
    per (br hr) 9 8 a ^ 2 + per (br hr) 9 8 a - 4 = 0 := by
  have hS := geom hr ha
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hS
  have p8_1 : per (br hr) 9 8 a = br hr a ^ 1 + br hr a ^ 9 + br hr a ^ 13 + br hr a ^ 15 +
      br hr a ^ 16 + br hr a ^ 8 + br hr a ^ 4 + br hr a ^ 2 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p8_3 : per (br hr) 9 8 (a * 3) = br hr a ^ 3 + br hr a ^ 10 + br hr a ^ 5 + br hr a ^ 11 +
      br hr a ^ 14 + br hr a ^ 7 + br hr a ^ 12 + br hr a ^ 6 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  simp only [p8_1, p8_3]
  generalize br hr a = x at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 * x ^ 0) * hS
  · linear_combination (4 * x ^ 0 + -4 * x ^ 1 + 1 * x ^ 4 + 2 * x ^ 7 + -1 * x ^ 8 +
        -1 * x ^ 10 + 2 * x ^ 11 + 1 * x ^ 14) * hS
  · linear_combination (-4 * x ^ 0 + 5 * x ^ 1 + 1 * x ^ 2 + -2 * x ^ 7 + 2 * x ^ 8 + 1 * x ^ 9 +
        1 * x ^ 10 + -2 * x ^ 11 + 1 * x ^ 13 + -1 * x ^ 14 + 1 * x ^ 15 + 1 * x ^ 16) * hS

/-- Art. 354: the periods `(4, 1)`, `(4, 9)` are the roots of `x x - (8, 1) x - 1 = 0`, and the
device by which the signs of the radicals are determined. -/
theorem four_17 (hr : IsPrimitiveRoot r 17) {a : ZMod 17} (ha : a ≠ 0) :
    per (br hr) 13 4 a + per (br hr) 13 4 (a * 9) = per (br hr) 9 8 a ∧
    per (br hr) 13 4 a * per (br hr) 13 4 (a * 9) = -1 ∧
    (per (br hr) 13 4 a - per (br hr) 13 4 (a * 9)) * (per (br hr) 13 4 (a * 3) -
        per (br hr) 13 4 (a * 10)) = 2 * per (br hr) 9 8 a - 2 * per (br hr) 9 8 (a * 3) ∧
    per (br hr) 9 8 a ^ 2 + 4 = 12 + 3 * per (br hr) 9 8 a + 4 * per (br hr) 9 8 (a * 3) := by
  have hS := geom hr ha
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hS
  have p4_1 : per (br hr) 13 4 a = br hr a ^ 1 + br hr a ^ 13 + br hr a ^ 16 + br hr a ^ 4 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_3 : per (br hr) 13 4 (a * 3) = br hr a ^ 3 + br hr a ^ 5 + br hr a ^ 14 +
      br hr a ^ 12 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_9 : per (br hr) 13 4 (a * 9) = br hr a ^ 9 + br hr a ^ 15 + br hr a ^ 8 +
      br hr a ^ 2 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_10 : per (br hr) 13 4 (a * 10) = br hr a ^ 10 + br hr a ^ 11 + br hr a ^ 7 +
      br hr a ^ 6 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p8_1 : per (br hr) 9 8 a = br hr a ^ 1 + br hr a ^ 9 + br hr a ^ 13 + br hr a ^ 15 +
      br hr a ^ 16 + br hr a ^ 8 + br hr a ^ 4 + br hr a ^ 2 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p8_3 : per (br hr) 9 8 (a * 3) = br hr a ^ 3 + br hr a ^ 10 + br hr a ^ 5 + br hr a ^ 11 +
      br hr a ^ 14 + br hr a ^ 7 + br hr a ^ 12 + br hr a ^ 6 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  simp only [p4_1, p4_3, p4_9, p4_10, p8_1, p8_3]
  generalize br hr a = x at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (0) * hS
  · linear_combination (1 * x ^ 0 + -1 * x ^ 1 + 1 * x ^ 3 + -1 * x ^ 4 + 1 * x ^ 6 +
        -1 * x ^ 7 + 1 * x ^ 9 + -1 * x ^ 11 + 1 * x ^ 12 + -1 * x ^ 14 + 1 * x ^ 15) * hS
  · linear_combination (-2 * x ^ 1 + 4 * x ^ 3 + -3 * x ^ 4 + 2 * x ^ 5 + 2 * x ^ 6 +
        -2 * x ^ 7 + -3 * x ^ 8 + 2 * x ^ 9 + 1 * x ^ 10 + -2 * x ^ 11 + 2 * x ^ 12 +
        -2 * x ^ 13 + 1 * x ^ 14) * hS
  · linear_combination (-8 * x ^ 0 + 5 * x ^ 1 + 1 * x ^ 2 + -2 * x ^ 7 + 2 * x ^ 8 + 1 * x ^ 9 +
        1 * x ^ 10 + -2 * x ^ 11 + 1 * x ^ 13 + -1 * x ^ 14 + 1 * x ^ 15 + 1 * x ^ 16) * hS

/-- Art. 354: the other periods of four terms as polynomials in `p = (4, 1)`. -/
theorem four_rat_17 [CharZero K] (hr : IsPrimitiveRoot r 17) {a : ZMod 17} (ha : a ≠ 0) :
    per (br hr) 13 4 (a * 3) = -3/2 + 3 * per (br hr) 13 4 a - per (br hr) 13 4 a ^ 3/2 ∧
    per (br hr) 13 4 (a * 10) = 3/2 + 2 * per (br hr) 13 4 a - per (br hr) 13 4 a ^ 2 -
        per (br hr) 13 4 a ^ 3/2 ∧
    per (br hr) 13 4 (a * 9) = -1 - 6 * per (br hr) 13 4 a + per (br hr) 13 4 a ^ 2 +
        per (br hr) 13 4 a ^ 3 := by
  have hS := geom hr ha
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hS
  have p4_1 : per (br hr) 13 4 a = br hr a ^ 1 + br hr a ^ 13 + br hr a ^ 16 + br hr a ^ 4 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_3 : per (br hr) 13 4 (a * 3) = br hr a ^ 3 + br hr a ^ 5 + br hr a ^ 14 +
      br hr a ^ 12 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_9 : per (br hr) 13 4 (a * 9) = br hr a ^ 9 + br hr a ^ 15 + br hr a ^ 8 +
      br hr a ^ 2 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_10 : per (br hr) 13 4 (a * 10) = br hr a ^ 10 + br hr a ^ 11 + br hr a ^ 7 +
      br hr a ^ 6 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  simp only [p4_1, p4_3, p4_9, p4_10]
  generalize br hr a = x at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (3/2 * x ^ 0 + -9/2 * x ^ 1 + 3 * x ^ 2 + 3/2 * x ^ 3 + -9/2 * x ^ 4 +
        4 * x ^ 5 + 1/2 * x ^ 6 + -3/2 * x ^ 7 + 3/2 * x ^ 9 + -3/2 * x ^ 10 + 3/2 * x ^ 12 +
        -9/2 * x ^ 13 + 4 * x ^ 14 + 1/2 * x ^ 15 + -9/2 * x ^ 16 + 9/2 * x ^ 17 +
        -3/2 * x ^ 19 + 3/2 * x ^ 20 + -1/2 * x ^ 22 + 1/2 * x ^ 23 + -3/2 * x ^ 25 +
        3/2 * x ^ 26 + -3/2 * x ^ 28 + 3/2 * x ^ 29 + -1/2 * x ^ 31 + 1/2 * x ^ 32) * hS
  · linear_combination (-3/2 * x ^ 0 + -1/2 * x ^ 1 + 3 * x ^ 2 + -1/2 * x ^ 3 + -5/2 * x ^ 4 +
        4 * x ^ 5 + 1/2 * x ^ 6 + -3/2 * x ^ 7 + 1/2 * x ^ 9 + -1/2 * x ^ 10 + -1/2 * x ^ 12 +
        -5/2 * x ^ 13 + 4 * x ^ 14 + -1/2 * x ^ 15 + -7/2 * x ^ 16 + 9/2 * x ^ 17 +
        -3/2 * x ^ 19 + 3/2 * x ^ 20 + -1/2 * x ^ 22 + 1/2 * x ^ 23 + -3/2 * x ^ 25 +
        3/2 * x ^ 26 + -3/2 * x ^ 28 + 3/2 * x ^ 29 + -1/2 * x ^ 31 + 1/2 * x ^ 32) * hS
  · linear_combination (1 * x ^ 0 + 5 * x ^ 1 + -6 * x ^ 2 + -1 * x ^ 3 + 7 * x ^ 4 +
        -8 * x ^ 5 + -1 * x ^ 6 + 3 * x ^ 7 + -2 * x ^ 9 + 2 * x ^ 10 + -1 * x ^ 12 +
        7 * x ^ 13 + -8 * x ^ 14 + 8 * x ^ 16 + -9 * x ^ 17 + 3 * x ^ 19 + -3 * x ^ 20 +
        1 * x ^ 22 + -1 * x ^ 23 + 3 * x ^ 25 + -3 * x ^ 26 + 3 * x ^ 28 + -3 * x ^ 29 +
        1 * x ^ 31 + -1 * x ^ 32) * hS

/-- Art. 354: the periods `(2, 1)`, `(2, 13)` are the roots of `x x - (4, 1) x + (4, 3) = 0`, and
the products which determine the signs. -/
theorem two_17 (hr : IsPrimitiveRoot r 17) {a : ZMod 17} (ha : a ≠ 0) :
    per (br hr) 16 2 a + per (br hr) 16 2 (a * 13) = per (br hr) 13 4 a ∧
    per (br hr) 16 2 a * per (br hr) 16 2 (a * 13) = per (br hr) 13 4 (a * 3) ∧
    per (br hr) 13 4 a ^ 2 - 4 * per (br hr) 13 4 (a * 3) = 4 + per (br hr) 13 4 (a * 9) -
        2 * per (br hr) 13 4 (a * 3) ∧
    (per (br hr) 16 2 a - per (br hr) 16 2 (a * 13)) * (per (br hr) 16 2 (a * 9) -
        per (br hr) 16 2 (a * 15)) = -per (br hr) 13 4 a + per (br hr) 13 4 (a * 9) -
        per (br hr) 13 4 (a * 3) + per (br hr) 13 4 (a * 10) ∧
    (per (br hr) 16 2 a - per (br hr) 16 2 (a * 13)) * (per (br hr) 16 2 (a * 3) -
        per (br hr) 16 2 (a * 5)) = per (br hr) 13 4 (a * 9) - per (br hr) 13 4 (a * 10) := by
  have hS := geom hr ha
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hS
  have p2_1 : per (br hr) 16 2 a = br hr a ^ 1 + br hr a ^ 16 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_3 : per (br hr) 16 2 (a * 3) = br hr a ^ 3 + br hr a ^ 14 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_5 : per (br hr) 16 2 (a * 5) = br hr a ^ 5 + br hr a ^ 12 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_9 : per (br hr) 16 2 (a * 9) = br hr a ^ 9 + br hr a ^ 8 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_13 : per (br hr) 16 2 (a * 13) = br hr a ^ 13 + br hr a ^ 4 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_15 : per (br hr) 16 2 (a * 15) = br hr a ^ 15 + br hr a ^ 2 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_1 : per (br hr) 13 4 a = br hr a ^ 1 + br hr a ^ 13 + br hr a ^ 16 + br hr a ^ 4 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_3 : per (br hr) 13 4 (a * 3) = br hr a ^ 3 + br hr a ^ 5 + br hr a ^ 14 +
      br hr a ^ 12 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_9 : per (br hr) 13 4 (a * 9) = br hr a ^ 9 + br hr a ^ 15 + br hr a ^ 8 +
      br hr a ^ 2 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p4_10 : per (br hr) 13 4 (a * 10) = br hr a ^ 10 + br hr a ^ 11 + br hr a ^ 7 +
      br hr a ^ 6 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  simp only [p2_1, p2_3, p2_5, p2_9, p2_13, p2_15, p4_1, p4_3, p4_9, p4_10]
  generalize br hr a = x at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (0) * hS
  · linear_combination (-1 * x ^ 3 + 1 * x ^ 4 + -1 * x ^ 12 + 1 * x ^ 13) * hS
  · linear_combination (-4 * x ^ 0 + 4 * x ^ 1 + -2 * x ^ 3 + 2 * x ^ 4 + -1 * x ^ 9 +
        1 * x ^ 10 + -2 * x ^ 12 + 2 * x ^ 13 + -1 * x ^ 15 + 1 * x ^ 16) * hS
  · linear_combination (1 * x ^ 1 + -2 * x ^ 2 + 1 * x ^ 3 + 1 * x ^ 4 + -1 * x ^ 6 +
        -1 * x ^ 7 + 1 * x ^ 9 + -1 * x ^ 11 + 1 * x ^ 12 + 1 * x ^ 14 + -1 * x ^ 15) * hS
  · linear_combination (-1 * x ^ 2 + 1 * x ^ 3 + 1 * x ^ 4 + -1 * x ^ 5 + -1 * x ^ 8 +
        1 * x ^ 9 + 1 * x ^ 10 + -1 * x ^ 12 + -1 * x ^ 13 + 1 * x ^ 14) * hS

/-- Art. 354: the roots `[1]`, `[16]` satisfy `x x - (2, 1) x + 1 = 0`, and the products which
determine the signs of the other imaginary parts. -/
theorem one_17 (hr : IsPrimitiveRoot r 17) {a : ZMod 17} (ha : a ≠ 0) :
    br hr a + br hr (a * 16) = per (br hr) 16 2 a ∧
    br hr a * br hr (a * 16) = 1 ∧
    per (br hr) 16 2 a ^ 2 - 4 = -(2 - per (br hr) 16 2 (a * 15)) ∧
    (br hr a - br hr (a * 16)) * (br hr (a * 4) - br hr (a * 13)) = per (br hr) 16 2 (a * 5) -
        per (br hr) 16 2 (a * 3) ∧
    (br hr a - br hr (a * 16)) * (br hr (a * 8) - br hr (a * 9)) = per (br hr) 16 2 (a * 9) -
        per (br hr) 16 2 (a * 10) := by
  have hS := geom hr ha
  simp only [sum_range_succ, range_zero, sum_empty, zero_add] at hS
  have p2_1 : per (br hr) 16 2 a = br hr a ^ 1 + br hr a ^ 16 := by
    rw [per_expl']
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_3 : per (br hr) 16 2 (a * 3) = br hr a ^ 3 + br hr a ^ 14 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_5 : per (br hr) 16 2 (a * 5) = br hr a ^ 5 + br hr a ^ 12 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_9 : per (br hr) 16 2 (a * 9) = br hr a ^ 9 + br hr a ^ 8 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_10 : per (br hr) 16 2 (a * 10) = br hr a ^ 10 + br hr a ^ 7 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have p2_15 : per (br hr) 16 2 (a * 15) = br hr a ^ 15 + br hr a ^ 2 := by
    rw [per_expl]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rfl
  have r_4 : br hr (a * 4) = br hr a ^ 4 := br_expl hr a 4
  have r_8 : br hr (a * 8) = br hr a ^ 8 := br_expl hr a 8
  have r_9 : br hr (a * 9) = br hr a ^ 9 := br_expl hr a 9
  have r_13 : br hr (a * 13) = br hr a ^ 13 := br_expl hr a 13
  have r_16 : br hr (a * 16) = br hr a ^ 16 := br_expl hr a 16
  simp only [p2_1, p2_3, p2_5, p2_9, p2_10, p2_15, r_4, r_8, r_9, r_13, r_16]
  generalize br hr a = x at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (0) * hS
  · linear_combination (-1 * x ^ 0 + 1 * x ^ 1) * hS
  · linear_combination (-2 * x ^ 0 + 2 * x ^ 1 + -1 * x ^ 15 + 1 * x ^ 16) * hS
  · linear_combination (1 * x ^ 3 + -1 * x ^ 4 + -1 * x ^ 12 + 1 * x ^ 13) * hS
  · linear_combination (1 * x ^ 7 + -2 * x ^ 8 + 1 * x ^ 9) * hS

end Examples

end GaussCyclotomy
