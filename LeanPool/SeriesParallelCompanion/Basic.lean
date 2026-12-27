/- Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Series-parallel companion: rational toolkit

Original finite-core companion by Joe Bolle with Kai (AI
assistant), directed by Joe Bolle, licensed Apache-2.0.
Claims only what Lean proves here.

This package is a companion to, not a formalization of, the
original proposal by Fierthraix, "Cubic obstruction for
power moments of series-parallel resistance" (LeanPool
issue #1542; repository Fierthraix/series-parallel-power-means,
which is Fierthraix's own work under its own terms).  No
code or theorem is copied from that repository, its cubic
obstruction theorem is not reproved, and it is not claimed
here.  Fierthraix is credited as the original proposer
throughout; Joe Bolle and Kai are authors of this companion
only, and its Apache-2.0 license covers this companion code
only, not Fierthraix's original.

Everything is exact rational arithmetic in Lean core: no
Mathlib, no real numbers, no limit, and no claim about any
physical circuit beyond the inductive network model defined
in the next module.  This file is the order, division, and
Cauchy-Schwarz toolkit that the structural inductions use,
plus the parallel-resistance operation on positive rationals.
-/

namespace LeanPool.SeriesParallelCompanion

public section

/-! ## Squares and products of rationals -/

/-- Squares of rationals are nonnegative; every defect and
discriminant argument in this package starts here. -/
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind)
      (show (0 : Rat) ≤ -x by grind)
    grind

/-- A nonzero rational has strictly positive square, so a
vanishing square forces the quantity itself to vanish. -/
theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  by_cases hx : 0 < x
  · exact Rat.mul_pos hx hx
  · have hpos := Rat.mul_pos (show (0 : Rat) < -x by grind)
      (show (0 : Rat) < -x by grind)
    grind

/-- A square vanishes only at zero: the equality case of
every defect identity below. -/
theorem eq_zero_of_sq_eq_zero {x : Rat} (h : x * x = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · exfalso
    have hpos := sq_pos_of_ne hx
    grind

/-- Product of nonnegative quantities is monotone in both
factors; the workhorse for multiplying moment inequalities
together along a network node. -/
theorem mul_le_mul_nonneg {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d := Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-- Strict version: one strict factor with a positive
partner makes the product strict. -/
theorem mul_lt_mul_nonneg {a b c d : Rat} (hab : a < b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 < c) :
    a * c < b * d := by
  have h1 : a * c < b * c := Rat.mul_lt_mul_of_pos_right hab hc
  have h2 : b * c ≤ b * d := Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-- Squaring is monotone on nonnegative quantities, so
moment bounds can be compared through their squares. -/
theorem sq_le_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  mul_le_mul_nonneg h h ha ha

/-- Strict squaring monotonicity on nonnegative quantities,
including the zero endpoint. -/
theorem sq_lt_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a) (h : a < b) : a * a < b * b := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb : b ≠ 0 := by grind
    have hpos := sq_pos_of_ne hb
    grind
  · exact mul_lt_mul_nonneg h (by grind) ha (by grind)

/-- Comparing squares of nonnegative quantities compares the
quantities themselves; this replaces square roots, which
`Rat` does not have, in every power-mean step. -/
theorem le_of_sq_le_sq {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b * b < a * a := sq_lt_sq_of_nonneg hb (by grind)
    grind

/-- Strict companion of `le_of_sq_le_sq`. -/
theorem lt_of_sq_lt_sq {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * b ≤ a * a := sq_le_sq_of_nonneg hb (by grind)
    grind

/-- Cancelling a positive factor from a non-strict
inequality, used to strip a common moment factor. -/
theorem le_of_mul_le_mul_pos {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b * c < a * c := Rat.mul_lt_mul_of_pos_right (by grind) hc
    grind

/-- Cancelling a positive factor from a strict inequality. -/
theorem lt_of_mul_lt_mul_pos {a b c : Rat} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * c ≤ a * c := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    grind

/-- Cancelling a nonzero factor from an equality, used to
identify two parallel combinations through a common
denominator. -/
theorem eq_of_mul_eq_mul_ne {a b c : Rat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  by_cases hab : a = b
  · exact hab
  · exfalso
    by_cases hlt : a < b
    · by_cases hcpos : 0 < c
      · have := Rat.mul_lt_mul_of_pos_right hlt hcpos
        grind
      · have := Rat.mul_lt_mul_of_pos_right hlt
          (show (0 : Rat) < -c by grind)
        grind
    · by_cases hcpos : 0 < c
      · have := Rat.mul_lt_mul_of_pos_right
          (show b < a by grind) hcpos
        grind
      · have := Rat.mul_lt_mul_of_pos_right
          (show b < a by grind) (show (0 : Rat) < -c by grind)
        grind

/-- Arithmetic-geometric mean step without roots: if
`u^2 <= X * Y` for nonnegative `u, X, Y` then `2u <= X + Y`.
This is the algebraic heart of the moment inequalities. -/
theorem two_mul_le_of_sq_le_mul {u X Y : Rat} (hu : 0 ≤ u) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : u * u ≤ X * Y) : 2 * u ≤ X + Y := by
  have hsq : (2 * u) * (2 * u) ≤ (X + Y) * (X + Y) := by
    have hdiff : 0 ≤ (X - Y) * (X - Y) := sq_nonneg _
    grind
  exact le_of_sq_le_sq (by grind) (by grind) hsq

/-- The cross term of a Cauchy-Schwarz combination: from
`a^2 <= b * c` and `d^2 <= e * f` for nonnegative quantities, -/
theorem cauchy_cross {a b c d e f : Rat} (h1 : a * a ≤ b * c) (h2 : d * d ≤ e * f)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    2 * (a * d) ≤ b * f + e * c := by
  have hprod : (a * d) * (a * d) ≤ (b * f) * (e * c) := by
    have hstep : (a * a) * (d * d) ≤ (b * c) * (e * f) :=
      mul_le_mul_nonneg h1 h2 (sq_nonneg a) (sq_nonneg d)
    grind
  have h := two_mul_le_of_sq_le_mul
    (Rat.mul_nonneg ha hd) (Rat.mul_nonneg hb hf)
    (Rat.mul_nonneg he hc) hprod
  grind

/-- Two-term Cauchy-Schwarz combination: bounds of the form
`a^2 <= b * c` are preserved when two systems are joined,
which is how every moment inequality climbs a network node. -/
theorem cauchy_combine {a b c d e f : Rat} (h1 : a * a ≤ b * c) (h2 : d * d ≤ e * f)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    (a + d) * (a + d) ≤ (b + e) * (c + f) := by
  have hcross := cauchy_cross h1 h2 ha hd hb hc he hf
  grind

/-- The square of a sum splits with the cross term that the
defect identities isolate. -/
theorem sq_add (x y : Rat) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  grind

/-- The square of a difference, the two-leaf defect in its
raw form. -/
theorem sq_sub (x y : Rat) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  grind

/-! ## Rational powers -/

/-- Powers of a nonnegative rational stay nonnegative, so
leaf moments of every order are legitimate summands. -/
theorem pow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by grind
  | n + 1 => by
      have ih := pow_nonneg hx n
      have hstep : x ^ (n + 1) = x ^ n * x := by grind
      rw [hstep]
      exact Rat.mul_nonneg ih hx

/-- Powers of a positive rational stay positive: a valid
leaf contributes positively to every moment. -/
theorem pow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by grind
  | n + 1 => by
      have ih := pow_pos hx n
      have hstep : x ^ (n + 1) = x ^ n * x := by grind
      rw [hstep]
      exact Rat.mul_pos ih hx

/-- Exponent addition for rational powers, proved by
induction since Lean core has no `Rat` power algebra in the -/
theorem pow_add_rat (x : Rat) : ∀ m n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0, n => by grind
  | m + 1, n => by
      have ih := pow_add_rat x m n
      have h1 : x ^ (m + 1 + n) = x ^ (m + n) * x := by
        have he : m + 1 + n = (m + n) + 1 := by grind
        rw [he]; grind
      have h2 : x ^ (m + 1) = x ^ m * x := by grind
      rw [h1, ih, h2]; grind

/-- A power of a product splits, the leaf identity behind
scaling a network. -/
theorem pow_mul_rat (x y : Rat) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by grind
  | n + 1 => by
      have ih := pow_mul_rat x y n
      have h1 : (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := by
        grind
      have h2 : x ^ (n + 1) = x ^ n * x := by grind
      have h3 : y ^ (n + 1) = y ^ n * y := by grind
      rw [h1, ih, h2, h3]; grind

/-- Powers of one are one, the unit leaf's every moment. -/
theorem pow_one_rat : ∀ n : Nat, (1 : Rat) ^ n = 1
  | 0 => rfl
  | n + 1 => by
      have ih := pow_one_rat n
      have hstep : (1 : Rat) ^ (n + 1) = 1 ^ n * 1 := by grind
      rw [hstep, ih]
      grind

/-- The first three powers in product form, so moment
statements can be read without exponent notation. -/
theorem pow_two (x : Rat) : x ^ 2 = x * x := by grind

theorem pow_three (x : Rat) : x ^ 3 = x * x * x := by grind

theorem pow_one_eq (x : Rat) : x ^ 1 = x := by grind

/-! ## Division and reciprocals -/

/-- Division form of a multiplied inequality: from
`a <= b * c` with `c` positive, `a / c <= b`.  Lean core
has no `Rat` division-order lemma in this form. -/
theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hle : a / c ≤ b
  · exact hle
  · exfalso
    have hlt : b < a / c := by grind
    have hmul : b * c < (a / c) * c := Rat.mul_lt_mul_of_pos_right hlt hc
    rw [Rat.div_mul_cancel (by grind : c ≠ 0)] at hmul
    grind

/-- Strict division form: from `a < b * c` with `c`
positive, `a / c < b`. -/
theorem div_lt_of_lt_mul {a b c : Rat} (hc : 0 < c) (h : a < b * c) : a / c < b := by
  by_cases hlt : a / c < b
  · exact hlt
  · exfalso
    have hmul : b * c ≤ (a / c) * c := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    rw [Rat.div_mul_cancel (by grind : c ≠ 0)] at hmul
    grind

/-- A quotient of positives is positive: a parallel
combination of positive resistances is positive. -/
theorem div_pos_of_pos {x y : Rat} (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  by_cases hle : 0 < x / y
  · exact hle
  · exfalso
    have hmul : (x / y) * y ≤ 0 * y := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    rw [Rat.div_mul_cancel (by grind : y ≠ 0)] at hmul
    grind

/-- A quotient of a nonnegative by a positive is
nonnegative. -/
theorem div_nonneg_of_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y := by
  by_cases hx0 : x = 0
  · subst hx0; grind
  · have h := div_pos_of_pos (show 0 < x by grind) hy
    grind

/-- Cross-multiplication for quotients with positive
denominators, the comparison rule for parallel values. -/
theorem div_le_div_cross {a b c d : Rat} (hb : 0 < b)
    (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  by_cases hle : a / b ≤ c / d
  · exact hle
  · exfalso
    have hmul : (c / d) * (b * d) < (a / b) * (b * d) := Rat.mul_lt_mul_of_pos_right (by grind)
        (Rat.mul_pos hb hd)
    have e1 : (c / d) * (b * d) = c * b := by
      have hd' : d ≠ 0 := by grind
      grind
    have e2 : (a / b) * (b * d) = a * d := by
      have hb' : b ≠ 0 := by grind
      grind
    rw [e1, e2] at hmul
    grind

/-- Reciprocals reverse order on positives: larger
resistance, smaller conductance. -/
theorem inv_le_inv_of_le {a b : Rat} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) : 1 / b ≤ 1 / a := by
  by_cases hle : 1 / b ≤ 1 / a
  · exact hle
  · exfalso
    have hmul : (1 / a) * (a * b) < (1 / b) * (a * b) := Rat.mul_lt_mul_of_pos_right (by grind)
        (Rat.mul_pos ha hb)
    have e1 : (1 / a) * (a * b) = b := by
      have ha' : a ≠ 0 := by grind
      grind
    have e2 : (1 / b) * (a * b) = a := by
      have hb' : b ≠ 0 := by grind
      grind
    rw [e1, e2] at hmul
    grind

/-- Reciprocals of positives are positive, in `1 / x`
form. -/
theorem one_div_pos {x : Rat} (hx : 0 < x) : 0 < 1 / x := div_pos_of_pos (by grind) hx

/-- Double reciprocal of a nonzero rational is itself: the
leaf case of dual-of-dual. -/
theorem one_div_one_div {x : Rat} (_hx : x ≠ 0) : 1 / (1 / x) = x := by grind

/-- A positive rational times its reciprocal is one, in
`1 / x` form. -/
theorem mul_one_div_cancel {x : Rat} (_hx : x ≠ 0) : x * (1 / x) = 1 := by grind

/-! ## The parallel operation on resistances -/

/-- Parallel combination of two resistances,
`a * b / (a + b)`.  This is a definition on rationals; the -/
@[expose] def par (a b : Rat) : Rat := a * b / (a + b)

/-- Parallel combination of positives is positive. -/
theorem par_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < par a b :=
  div_pos_of_pos (Rat.mul_pos ha hb) (by grind)

/-- Parallel combination commutes: the two branches of a
parallel node are unordered as far as resistance goes. -/
theorem par_comm (a b : Rat) : par a b = par b a := by
  unfold par; grind

/-- A parallel combination is strictly below its left
branch: adding a parallel path always lowers resistance. -/
theorem par_lt_left {a b : Rat} (ha : 0 < a) (hb : 0 < b) : par a b < a := by
  unfold par
  apply div_lt_of_lt_mul (by grind : (0 : Rat) < a + b)
  have h : 0 < a * a := Rat.mul_pos ha ha
  grind

/-- A parallel combination is strictly below its right
branch, by commutativity. -/
theorem par_lt_right {a b : Rat} (ha : 0 < a) (hb : 0 < b) : par a b < b := by
  rw [par_comm]
  exact par_lt_left hb ha

/-- Non-strict form of `par_lt_left`. -/
theorem par_le_left {a b : Rat} (ha : 0 < a) (hb : 0 < b) : par a b ≤ a := by
  have h := par_lt_left ha hb
  grind

/-- Non-strict form of `par_lt_right`. -/
theorem par_le_right {a b : Rat} (ha : 0 < a) (hb : 0 < b) : par a b ≤ b := by
  have h := par_lt_right ha hb
  grind

/-- Conductance adds in parallel: the reciprocal of a
parallel combination is the sum of reciprocals.  This is
the identity the duality and conductance bounds run on. -/
theorem one_div_par {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 1 / par a b = 1 / a + 1 / b := by
  unfold par
  have h1 : a ≠ 0 := by grind
  have h2 : b ≠ 0 := by grind
  have h3 : a + b ≠ 0 := by grind
  have h4 : a * b / (a + b) ≠ 0 := by
    have hpos := div_pos_of_pos (Rat.mul_pos ha hb)
      (by grind : (0 : Rat) < a + b)
    grind
  grind

/-- Parallel combination is monotone in its left branch:
raising one branch resistance cannot lower the combination.
Proved through conductances, where it is addition. -/
theorem par_mono_left {a a' b : Rat} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (h : a ≤ a') :
    par a b ≤ par a' b := by
  have hcond : 1 / par a' b ≤ 1 / par a b := by
    rw [one_div_par ha' hb, one_div_par ha hb]
    have hinv := inv_le_inv_of_le ha ha' h
    grind
  have hpos1 := par_pos ha hb
  have hpos2 := par_pos ha' hb
  by_cases hle : par a b ≤ par a' b
  · exact hle
  · exfalso
    have hlt : par a' b < par a b := by grind
    have hinv := inv_le_inv_of_le hpos2 hpos1 (by grind)
    grind

/-- Parallel combination is monotone in both branches. -/
theorem par_mono {a a' b b' : Rat} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (hb' : 0 < b')
    (h1 : a ≤ a') (h2 : b ≤ b') :
    par a b ≤ par a' b' := by
  have step1 := par_mono_left ha ha' hb h1
  have step2 : par a' b ≤ par a' b' := by
    rw [par_comm a' b, par_comm a' b']
    exact par_mono_left hb hb' ha' h2
  grind

/-- Strict monotonicity in the left branch when the right
branch is fixed and finite: a strictly larger branch gives
a strictly larger combination. -/
theorem par_lt_par_left {a a' b : Rat} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (h : a < a') :
    par a b < par a' b := by
  have hcond : 1 / par a' b < 1 / par a b := by
    rw [one_div_par ha' hb, one_div_par ha hb]
    have hinv : 1 / a' < 1 / a := by
      by_cases hlt : 1 / a' < 1 / a
      · exact hlt
      · exfalso
        have hmul : (1 / a) * (a * a') ≤ (1 / a') * (a * a') :=
          Rat.mul_le_mul_of_nonneg_right (by grind)
            (Rat.mul_nonneg (by grind) (by grind))
        have e1 : (1 / a) * (a * a') = a' := by
          have ha0 : a ≠ 0 := by grind
          have ha1 : a' ≠ 0 := by grind
          grind
        have e2 : (1 / a') * (a * a') = a := by
          have ha0 : a' ≠ 0 := by grind
          have ha1 : a ≠ 0 := by grind
          grind
        rw [e1, e2] at hmul
        grind
    grind
  have hpos1 := par_pos ha hb
  have hpos2 := par_pos ha' hb
  by_cases hlt : par a b < par a' b
  · exact hlt
  · exfalso
    have hle : par a' b ≤ par a b := by grind
    have hinv := inv_le_inv_of_le hpos2 hpos1 hle
    grind

/-- Parallel combination is associative on positives:
grouping three parallel branches does not change the
resistance, though it changes the network. -/
theorem par_assoc {a b c : Rat} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : par (par a b) c = par a (par b c) := by
  have h1 : a ≠ 0 := by grind
  have h2 : b ≠ 0 := by grind
  have h3 : c ≠ 0 := by grind
  have h4 : a + b ≠ 0 := by grind
  have h5 : b + c ≠ 0 := by grind
  have hp1 : 0 < par a b := par_pos ha hb
  have hp2 : 0 < par b c := par_pos hb hc
  have h6 : par a b + c ≠ 0 := by grind
  have h7 : a + par b c ≠ 0 := by grind
  unfold par at *
  grind

/-- Two equal resistances in parallel give half of either:
the equal-leaf attainment case in miniature. -/
theorem par_self {a : Rat} (ha : 0 < a) : par a a = a / 2 := by
  unfold par
  have h1 : a ≠ 0 := by grind
  have h2 : a + a ≠ 0 := by grind
  grind

/-- Scaling both branches scales the combination: the
parallel node of the scaling theorem. -/
theorem par_scale {c a b : Rat} (_hc : c ≠ 0) (_ha : a ≠ 0) (_hb : b ≠ 0) (hab : a + b ≠ 0) :
    par (c * a) (c * b) = c * par a b := by
  unfold par
  have h1 : c * a + c * b ≠ 0 := by grind
  grind

/-- A parallel combination is at most a quarter of the
series sum, with the gap a square: arithmetic-harmonic
mean for two branches. -/
theorem par_le_quarter_add {a b : Rat} (_ha : 0 < a) (_hb : 0 < b) : par a b ≤ (a + b) / 4 := by
  unfold par
  apply div_le_of_le_mul (by grind : (0 : Rat) < a + b)
  have hdiff : 0 ≤ (a - b) * (a - b) := sq_nonneg _
  grind

/-- A parallel combination is at least half of the smaller
branch: stated with the smaller branch on the left. -/
theorem half_le_par_of_le {a b : Rat} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) : a / 2 ≤ par a b := by
  have hmono : par a a ≤ par a b := par_mono ha ha ha hb (by grind) h
  rw [par_self ha] at hmono
  exact hmono

/-- A parallel combination is at most half of the larger
branch, stated with the larger branch on the right. -/
theorem par_le_half_of_le {a b : Rat} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) : par a b ≤ b / 2 := by
  have hmono : par a b ≤ par b b := par_mono ha hb hb hb h (by grind)
  rw [par_self hb] at hmono
  exact hmono

/-- The parallel combination of a branch with a huge
branch is still below the branch, but above half of it -/
theorem par_sandwich {a b : Rat} (ha : 0 < a) (hb : 0 < b)
    (h : a ≤ b) : a / 2 ≤ par a b ∧ par a b < a := ⟨half_le_par_of_le ha hb h, par_lt_left ha hb⟩

end

end LeanPool.SeriesParallelCompanion
