/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Dark-port companion: finite-core vocabulary

Original finite-core companion by Joe Bolle with Kai (AI
assistant), directed by Joe Bolle, licensed Apache-2.0.
Claims only what Lean proves here.

This package is a companion to, not a formalization of, the
original proposal by Fierthraix, "Dark-port photon statistics
and log-convexity under loss" (LeanPool issue #1545;
Fierthraix/dark-port-log-convexity v1.0.0, MIT, developed
with OpenAI Codex for Fierthraix), which proves the detector
inequality `p1^2 <= 2 * p0 * p2`, equation (B8) of Hertz
et al. (2026), DOI 10.1007/s40509-026-00402-0, and
generating-function log-convexity under loss in a quantum
optics model.  No code is copied from that repository and
its detector theorem is not reproved or claimed here: the
inequality appears only as a hypothesis whose finite
consequences, sharpness, closure properties, generating
polynomial identities, and falsification and identifiability
limits are studied over the rationals.  Fierthraix and
Hertz et al., DOI 10.1007/s40509-026-00402-0, are credited
for the original result and its source equation; Joe Bolle
and Kai are authors of this companion only.

Everything is exact rational arithmetic in Lean core: no
Hilbert space, no trace norm, no limit, and no claim about
any physical state is proved.  A sequence is log-convex
when every middle term squared is at most the product of
its neighbours, the finite shadow of the generating
function inequality `F'^2 <= F * F''` studied later.
-/

namespace LeanPool.DarkPortCompanion

public section

/-! ## Rational order toolkit -/

/-- Squares of rationals are nonnegative; every slack and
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

/-- Product of two nonnegative-box quantities is monotone in
both factors; the workhorse for multiplying log-convexity
inequalities together. -/
theorem mul_le_mul_nonneg {a b c d : Rat}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c :=
    Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-- Strict version: one strict factor with a positive
partner makes the product strict. -/
theorem mul_lt_mul_nonneg {a b c d : Rat}
    (hab : a < b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 < c) :
    a * c < b * d := by
  have h1 : a * c < b * c :=
    Rat.mul_lt_mul_of_pos_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-- Squaring is monotone on nonnegative quantities, so
detector bounds can be compared through their squares. -/
theorem sq_le_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a)
    (h : a ≤ b) : a * a ≤ b * b :=
  mul_le_mul_nonneg h h ha ha

/-- Strict squaring monotonicity on nonnegative quantities,
including the zero endpoint. -/
theorem sq_lt_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a)
    (h : a < b) : a * a < b * b := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb : b ≠ 0 := by grind
    have hpos := sq_pos_of_ne hb
    grind
  · exact mul_lt_mul_nonneg h (by grind) ha (by grind)

/-- Comparing squares of nonnegative quantities compares the
quantities themselves; this replaces square roots, which
`Rat` does not have. -/
theorem le_of_sq_le_sq {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b * b < a * a :=
      sq_lt_sq_of_nonneg hb (by grind)
    grind

/-- Strict companion of `le_of_sq_le_sq`. -/
theorem lt_of_sq_lt_sq {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * a < b * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * b ≤ a * a :=
      sq_le_sq_of_nonneg hb (by grind)
    grind

/-- Cancelling a positive factor from a non-strict
inequality, used to strip common sequence terms. -/
theorem le_of_mul_le_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hlt : b * c < a * c :=
      Rat.mul_lt_mul_of_pos_right (by grind) hc
    grind

/-- Cancelling a positive factor from a strict inequality. -/
theorem lt_of_mul_lt_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * c ≤ a * c :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    grind

/-- Arithmetic-geometric mean step without roots: if
`u^2 <= X * Y` for nonnegative `u, X, Y` then `2u <= X + Y`.
This is the algebraic heart of closure of log-convex
sequences under mixture. -/
theorem two_mul_le_of_sq_le_mul {u X Y : Rat}
    (hu : 0 ≤ u) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : u * u ≤ X * Y) : 2 * u ≤ X + Y := by
  have hsq : (2 * u) * (2 * u) ≤ (X + Y) * (X + Y) := by
    have hdiff : 0 ≤ (X - Y) * (X - Y) := sq_nonneg _
    grind
  exact le_of_sq_le_sq (by grind) (by grind) hsq

/-- The square of a sum splits with the cross term that
mixture closure must control. -/
theorem sq_add (x y : Rat) :
    (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  grind

/-- Powers of a nonnegative rational stay nonnegative, so
loss weights `eta^n` are legitimate sequence multipliers. -/
theorem pow_nonneg {x : Rat} (hx : 0 ≤ x) :
    ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by grind
  | n + 1 => by
      have ih := pow_nonneg hx n
      have hstep : x ^ (n + 1) = x ^ n * x := by grind
      rw [hstep]
      exact Rat.mul_nonneg ih hx

/-- Powers of a positive rational stay positive. -/
theorem pow_pos {x : Rat} (hx : 0 < x) :
    ∀ n : Nat, 0 < x ^ n
  | 0 => by grind
  | n + 1 => by
      have ih := pow_pos hx n
      have hstep : x ^ (n + 1) = x ^ n * x := by grind
      rw [hstep]
      exact Rat.mul_pos ih hx

/-- Exponent addition for rational powers, proved by
induction since Lean core has no `Rat` power algebra in the
form needed here. -/
theorem pow_add_rat (x : Rat) :
    ∀ m n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0, n => by grind
  | m + 1, n => by
      have ih := pow_add_rat x m n
      have h1 : x ^ (m + 1 + n) = x ^ (m + n) * x := by
        have he : m + 1 + n = (m + n) + 1 := by grind
        rw [he]; grind
      have h2 : x ^ (m + 1) = x ^ m * x := by grind
      rw [h1, ih, h2]; grind

/-- A power of a product splits, the identity behind
pointwise products of geometric weights. -/
theorem pow_mul_rat (x y : Rat) :
    ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by grind
  | n + 1 => by
      have ih := pow_mul_rat x y n
      have h1 : (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := by
        grind
      have h2 : x ^ (n + 1) = x ^ n * x := by grind
      have h3 : y ^ (n + 1) = y ^ n * y := by grind
      rw [h1, ih, h2, h3]; grind


/-- Division form of a multiplied inequality: from
`a <= b * c` with `c` positive, `a / c <= b`.  Lean core
has no `Rat` division-order lemma in this form. -/
theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hle : a / c ≤ b
  · exact hle
  · exfalso
    have hlt : b < a / c := by grind
    have hmul : b * c < (a / c) * c :=
      Rat.mul_lt_mul_of_pos_right hlt hc
    rw [Rat.div_mul_cancel (by grind : c ≠ 0)] at hmul
    grind

/-- A quotient of positives is positive. -/
theorem div_pos_of_pos {x y : Rat} (hx : 0 < x)
    (hy : 0 < y) : 0 < x / y := by
  by_cases hle : 0 < x / y
  · exact hle
  · exfalso
    have hmul : (x / y) * y ≤ 0 * y :=
      Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    rw [Rat.div_mul_cancel (by grind : y ≠ 0)] at hmul
    grind

/-- A quotient of a nonnegative by a positive is
nonnegative. -/
theorem div_nonneg_of_nonneg {x y : Rat} (hx : 0 ≤ x)
    (hy : 0 < y) : 0 ≤ x / y := by
  by_cases hx0 : x = 0
  · subst hx0; grind
  · have := div_pos_of_pos (show 0 < x by grind) hy
    grind

/-- Division by a larger positive denominator gives a
smaller quotient, for nonnegative numerator: the
reciprocal form of an inequality. -/
theorem div_le_div_of_le {c a b : Rat} (ha : 0 < a)
    (hb : 0 < b) (h : a ≤ b) (hc : 0 ≤ c) :
    c / b ≤ c / a := by
  by_cases hle : c / b ≤ c / a
  · exact hle
  · exfalso
    have hlt : c / a < c / b := by grind
    have hpos : (0 : Rat) < a * b := Rat.mul_pos ha hb
    have hmul : (c / a) * (a * b) < (c / b) * (a * b) :=
      Rat.mul_lt_mul_of_pos_right hlt hpos
    have e1 : (c / a) * (a * b) = c * b := by grind
    have e2 : (c / b) * (a * b) = c * a := by grind
    rw [e1, e2] at hmul
    have hle2 : c * a ≤ c * b :=
      Rat.mul_le_mul_of_nonneg_left h hc
    grind

/-- Powers of one are one, the trivial loss factor. -/
theorem pow_one_rat : ∀ n : Nat, (1 : Rat) ^ n = 1
  | 0 => rfl
  | n + 1 => by
      have ih := pow_one_rat n
      have hstep : (1 : Rat) ^ (n + 1) = 1 ^ n * 1 := by grind
      rw [hstep, ih]
      grind

/-- Absolute value on `Rat`, for interval falsification
radii in the last module. -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) :
    absRat x = x := by
  simp [absRat, h]

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_le_iff {x c : Rat} :
    absRat x ≤ c ↔ -c ≤ x ∧ x ≤ c := by
  unfold absRat; split <;> grind

/-! ## Sequences, log-convexity, detector bound -/

/-- A rational sequence is log-convex when every middle
term squared is at most the product of its neighbours.
This is the finite coefficient shadow of the generating
function inequality in Fierthraix's proposal (issue #1545),
sourced to Hertz et al., DOI 10.1007/s40509-026-00402-0;
the quantum-optical theorem itself is not claimed here. -/
@[expose] def LogConvex (a : Nat → Rat) : Prop :=
  ∀ n, a (n + 1) * a (n + 1) ≤ a n * a (n + 2)

/-- Every term of the sequence is nonnegative, as photon
count probabilities would be in the original model. -/
@[expose] def NonnegSeq (a : Nat → Rat) : Prop :=
  ∀ n, 0 ≤ a n

/-- Every term of the sequence is strictly positive, the
hypothesis under which ratio and stride arguments run. -/
@[expose] def PosSeq (a : Nat → Rat) : Prop :=
  ∀ n, 0 < a n

/-- The detector bound `p1^2 <= 2 * p0 * p2` as a bare
rational hypothesis.  In the original proposal by
Fierthraix (issue #1545) this is proved for difference-port
counts, equation (B8) of Hertz et al.,
DOI 10.1007/s40509-026-00402-0.  Here it is only assumed,
never proved from physics and never claimed as ours. -/
@[expose] def DetectorBound (p0 p1 p2 : Rat) : Prop :=
  p1 * p1 ≤ 2 * p0 * p2

/-- Detector slack: how much room the bound has.  Zero is
the sharp boundary, negative is falsification. -/
@[expose] def detectorSlack (p0 p1 p2 : Rat) : Rat :=
  2 * p0 * p2 - p1 * p1

/-- Geometric sequence `c * r^n`, the equality case of
log-convexity and the model of pure loss weighting. -/
@[expose] def geomSeq (c r : Rat) (n : Nat) : Rat := c * r ^ n

/-- Shifted sequence, the simplest affine reindexing. -/
@[expose] def shiftSeq (m : Nat) (a : Nat → Rat) (n : Nat) :
    Rat :=
  a (n + m)

/-- Pointwise sum of two sequences: an unweighted mixture
of two count distributions, up to normalization. -/
@[expose] def addSeq (a b : Nat → Rat) (n : Nat) : Rat :=
  a n + b n

/-- Weighted mixture `w * a + (1 - w) * b` of sequences. -/
@[expose] def mixSeq (w : Rat) (a b : Nat → Rat) (n : Nat) :
    Rat :=
  w * a n + (1 - w) * b n

/-- Pointwise product of sequences. -/
@[expose] def prodSeq (a b : Nat → Rat) (n : Nat) : Rat :=
  a n * b n

/-- Loss-weighted sequence `eta^n * a n`: each count level
survives with one more factor of the transmission `eta`.
This is the coefficient-level shadow of the affine
transmission change in the original proposal. -/
@[expose] def lossSeq (eta : Rat) (a : Nat → Rat) (n : Nat) :
    Rat :=
  eta ^ n * a n

/-- Affine reindexing `a (m + k * n)`: offset `m`, stride
`k`.  Shift is stride one; even and odd subsequences are
stride two. -/
@[expose] def strideSeq (k m : Nat) (a : Nat → Rat)
    (n : Nat) : Rat :=
  a (m + k * n)

theorem logConvex_at {a : Nat → Rat} (h : LogConvex a)
    (n : Nat) :
    a (n + 1) * a (n + 1) ≤ a n * a (n + 2) :=
  h n

theorem posSeq_nonneg {a : Nat → Rat} (h : PosSeq a) :
    NonnegSeq a :=
  fun n => by have := h n; grind

/-- The detector bound holds exactly when its slack is
nonnegative; falsification is negative slack. -/
theorem detectorBound_iff_slack_nonneg {p0 p1 p2 : Rat} :
    DetectorBound p0 p1 p2 ↔ 0 ≤ detectorSlack p0 p1 p2 := by
  unfold DetectorBound detectorSlack; grind

/-- Log-convexity at the first triple is stronger than the
detector bound: the factor `2` is genuine slack, a point
the sharpness results in `Detector.lean` quantify. -/
theorem detector_of_logConvex_triple {p0 p1 p2 : Rat}
    (h0 : 0 ≤ p0) (h2 : 0 ≤ p2)
    (h : p1 * p1 ≤ p0 * p2) : DetectorBound p0 p1 p2 := by
  unfold DetectorBound
  have hprod : 0 ≤ p0 * p2 := Rat.mul_nonneg h0 h2
  grind

/-- A log-convex nonnegative sequence satisfies the
detector bound at every consecutive triple, with the
stronger constant `1` in place of `2`. -/
theorem detector_of_logConvex {a : Nat → Rat}
    (ha : NonnegSeq a) (h : LogConvex a) (n : Nat) :
    DetectorBound (a n) (a (n + 1)) (a (n + 2)) :=
  detector_of_logConvex_triple (ha n) (ha (n + 2)) (h n)

/-- Geometric sequences meet log-convexity with equality at
every index: they are the boundary case, not an interior
example. -/
theorem geomSeq_logConvex_eq (c r : Rat) (n : Nat) :
    geomSeq c r (n + 1) * geomSeq c r (n + 1)
      = geomSeq c r n * geomSeq c r (n + 2) := by
  unfold geomSeq
  have h1 : r ^ (n + 1) = r ^ n * r := by grind
  have h2 : r ^ (n + 2) = r ^ n * (r * r) := by
    have he : n + 2 = n + 2 := rfl
    have := pow_add_rat r n 2
    grind
  rw [h1, h2]; grind

theorem geomSeq_logConvex (c r : Rat) :
    LogConvex (geomSeq c r) :=
  fun n => by
    have h := geomSeq_logConvex_eq c r n
    grind

/-- Constant sequences are log-convex with equality, the
degenerate geometric case `r = 1`. -/
theorem constSeq_logConvex (c : Rat) :
    LogConvex (fun _ => c) :=
  fun _ => by grind

/-- The zero sequence is log-convex; nonnegativity
hypotheses elsewhere are what exclude this triviality from
ratio statements. -/
theorem zeroSeq_logConvex : LogConvex (fun _ => 0) :=
  fun _ => by grind

theorem geomSeq_nonneg {c r : Rat} (hc : 0 ≤ c)
    (hr : 0 ≤ r) : NonnegSeq (geomSeq c r) :=
  fun n => Rat.mul_nonneg hc (pow_nonneg hr n)

theorem geomSeq_pos {c r : Rat} (hc : 0 < c)
    (hr : 0 < r) : PosSeq (geomSeq c r) :=
  fun n => Rat.mul_pos hc (pow_pos hr n)

/-- First three geometric terms satisfy the detector bound
with slack exactly `c^2 * r^2`: half the allowed budget is
unused, so geometric counts never saturate the bound
unless they vanish. -/
theorem geomSeq_detector_slack (c r : Rat) :
    detectorSlack (geomSeq c r 0) (geomSeq c r 1)
        (geomSeq c r 2)
      = c * c * (r * r) := by
  unfold detectorSlack geomSeq
  grind

/-- Shifting a log-convex sequence keeps log-convexity:
affine reindexing with stride one is free. -/
theorem logConvex_shift {a : Nat → Rat} (h : LogConvex a)
    (m : Nat) : LogConvex (shiftSeq m a) := by
  intro n
  unfold shiftSeq
  have h' := h (n + m)
  have e1 : n + 1 + m = (n + m) + 1 := by grind
  have e2 : n + 2 + m = (n + m) + 2 := by grind
  rw [e1, e2]
  exact h'

theorem shiftSeq_zero (a : Nat → Rat) :
    shiftSeq 0 a = a := by
  funext n
  unfold shiftSeq
  grind

/-- Scaling a log-convex sequence by any rational factor
keeps log-convexity, since both sides scale by its square.
Normalization of a count distribution is therefore free. -/
theorem logConvex_scale {a : Nat → Rat} (h : LogConvex a)
    (c : Rat) : LogConvex (fun n => c * a n) := by
  intro n
  have h' := h n
  have hsq : 0 ≤ c * c := sq_nonneg c
  have hmul := Rat.mul_le_mul_of_nonneg_left h' hsq
  grind

/-- Scaling by a nonnegative factor preserves
nonnegativity of a sequence. -/
theorem nonnegSeq_scale {a : Nat → Rat} (ha : NonnegSeq a)
    {c : Rat} (hc : 0 ≤ c) :
    NonnegSeq (fun n => c * a n) :=
  fun n => Rat.mul_nonneg hc (ha n)

/-- A log-convex triple leaves at least half the detector
budget unused: slack is at least `p0 * p2`, so saturation
of the detector bound certifies failure of log-convexity
at that triple unless the outer product vanishes. -/
theorem logConvex_slack_ge {p0 p1 p2 : Rat}
    (h : p1 * p1 ≤ p0 * p2) :
    p0 * p2 ≤ detectorSlack p0 p1 p2 := by
  unfold detectorSlack
  grind

end

end LeanPool.DarkPortCompanion
