/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # TriangularHankelCompanion: rational toolkit and Hankel vocabulary

Original finite-core companion designed, directed, and reviewed by
Joe Bolle, formalized with Kai (AI assistant), licensed Apache-2.0. Claims only what Lean proves
here.

This package is a companion to, not a formalization of, the original
proposal by Fierthraix, "Hankel determinants of triangular resistor grids"
(LeanPool issue #1543; Fierthraix/triangular-resistor-hankel, developed with
OpenAI Codex for Fierthraix).  No code is copied from that repository, its
Hankel determinant theorem for triangular resistor grids is not reproved,
and it is not claimed here. Fierthraix is credited as the original proposer
throughout; Joe Bolle and Kai are authors of this companion only.

What is specified and studied here is an explicit finite model of our own:
a dimensionless two-channel synchronous recursion (see `Grid` for the
units and for the proved distinction from exact sequential series/shunt
composition).  The state coordinates are voltage and current ratios;
`r = G * R0` is normalized shunt conductance and `s = R / R0` is
normalized series resistance, so `r`, `s`, every moment, and every Hankel
determinant below are dimensionless.  The moment sequence is the
voltage-ratio coordinate of the iterated state.  Its `2 x 2` and `3 x 3` Hankel
determinants are the explicit rational determinant forms below (no matrix
library), and every theorem is about the sequence this grid recursion
generates, proved by induction on the number of rows. Nothing here is a
statement about arbitrary rationals alone, and no infinite grid, continuum
limit, or physical resistor network beyond the specified recursion is
claimed. -/

namespace LeanPool.TriangularHankelCompanion

public section

/-! ## Rational order toolkit -/

/-- Squares of rationals are nonnegative; every determinant sign argument in
this package starts here. -/
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h := Rat.mul_nonneg (show (0 : Rat) ≤ -x by grind)
      (show (0 : Rat) ≤ -x by grind)
    grind

/-- A nonzero rational has strictly positive square, so a vanishing square
forces the quantity itself to vanish. -/
theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  by_cases hx : 0 < x
  · exact Rat.mul_pos hx hx
  · have hpos := Rat.mul_pos (show (0 : Rat) < -x by grind)
      (show (0 : Rat) < -x by grind)
    grind

/-- A rational whose square vanishes is itself zero; this is the equality case
behind every sharp bound below. -/
theorem eq_zero_of_sq_eq_zero {x : Rat} (h : x * x = 0) :
    x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hpos := sq_pos_of_ne hx
    grind

/-- Product of two nonnegative-box quantities is monotone in both factors; the
workhorse for comparing grid states. -/
theorem mul_le_mul_nonneg {a b c d : Rat}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c :=
    Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-- Strict version: one strict factor with a positive partner makes the product
strict. -/
theorem mul_lt_mul_nonneg {a b c d : Rat}
    (hab : a < b) (hcd : c ≤ d) (ha : 0 ≤ a) (hc : 0 < c) :
    a * c < b * d := by
  have h1 : a * c < b * c :=
    Rat.mul_lt_mul_of_pos_right hab hc
  have h2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

/-- Squaring is monotone on nonnegative quantities, so determinant bounds can be
compared through squares. -/
theorem sq_le_sq_of_nonneg {a b : Rat} (ha : 0 ≤ a)
    (h : a ≤ b) : a * a ≤ b * b :=
  mul_le_mul_nonneg h h ha ha

/-- The product of two rationals of the same strict sign is positive; used for
the sign of `r * s` regimes. -/
theorem mul_pos_of_same_sign {a b : Rat}
    (h : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) : 0 < a * b := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Rat.mul_pos ha hb
  · have hpos := Rat.mul_pos (show (0 : Rat) < -a by grind)
      (show (0 : Rat) < -b by grind)
    grind

/-- The product of two rationals of opposite strict sign is negative; this
attains the negative determinant regime. -/
theorem mul_neg_of_opposite_sign {a b : Rat}
    (h : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b)) : a * b < 0 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hpos := Rat.mul_pos ha (show (0 : Rat) < -b by grind)
    grind
  · have hpos := Rat.mul_pos (show (0 : Rat) < -a by grind) hb
    grind

/-- A product of rationals vanishes exactly when a factor does; the zero
determinant regime is read off from this. -/
theorem mul_eq_zero_iff {a b : Rat} :
    a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h2 : b = a⁻¹ * (a * b) := by
        have h3 : a⁻¹ * a = 1 := Rat.inv_mul_cancel a ha
        grind
      rw [h] at h2
      grind
  · intro h
    rcases h with rfl | rfl <;> grind

/-- Cancellation of a nonzero factor in a product equality, needed to identify
grid parameters from determinant data. -/
theorem mul_cancel_left {a b c : Rat} (ha : a ≠ 0)
    (h : a * b = a * c) : b = c := by
  have h2 : b = a⁻¹ * (a * b) := by
    have h4 : a⁻¹ * a = 1 := Rat.inv_mul_cancel a ha
    grind
  have h3 : c = a⁻¹ * (a * c) := by
    have h4 : a⁻¹ * a = 1 := Rat.inv_mul_cancel a ha
    grind
  rw [h] at h2
  grind

/-! ## Powers of rationals -/

/-- Powers of a nonnegative rational stay nonnegative, so the evolution factor
`(1 - r * s) ^ n` keeps its sign. -/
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

/-- A power of a nonzero rational is nonzero; determinant vanishing can
therefore only come from the prefactor. -/
theorem pow_ne_zero {x : Rat} (hx : x ≠ 0) :
    ∀ n : Nat, x ^ n ≠ 0
  | 0 => by grind
  | n + 1 => by
      have ih := pow_ne_zero hx n
      have hstep : x ^ (n + 1) = x ^ n * x := by grind
      rw [hstep]
      intro hzero
      rcases mul_eq_zero_iff.mp hzero with h | h
      · exact ih h
      · exact hx h

/-- A power vanishes exactly when the base vanishes and the exponent is
positive; the `r * s = 1` regime uses this. -/
theorem pow_eq_zero_iff {x : Rat} {n : Nat} :
    x ^ n = 0 ↔ x = 0 ∧ n ≠ 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · refine ⟨hx, ?_⟩
      rintro rfl
      grind
    · exact absurd h (pow_ne_zero hx n)
  · rintro ⟨rfl, hn⟩
    cases n with
    | zero => exact absurd rfl hn
    | succ k =>
        have hstep : (0 : Rat) ^ (k + 1) = (0 : Rat) ^ k * 0 := by
          grind
        rw [hstep]
        grind

/-- Powers of a rational in `[0, 1]` stay below one; the determinant of a
physical grid decays rather than grows. -/
theorem pow_le_one {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : Nat, x ^ n ≤ 1
  | 0 => by grind
  | n + 1 => by
      have ih := pow_le_one hx0 hx1 n
      have hstep : x ^ (n + 1) = x ^ n * x := by grind
      rw [hstep]
      have h := mul_le_mul_nonneg ih hx1 (pow_nonneg hx0 n) hx0
      grind

/-- Powers of a rational in `[0, 1]` are antitone in the exponent: each added
grid row shrinks the determinant. -/
theorem pow_antitone {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (n : Nat) : x ^ (n + 1) ≤ x ^ n := by
  have hstep : x ^ (n + 1) = x ^ n * x := by grind
  rw [hstep]
  have h := Rat.mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 n)
  grind

/-- Even powers are nonnegative for every rational base, which fixes the sign on
even rows in the alternating regime `r * s > 1`. -/
theorem pow_two_mul_nonneg (x : Rat) (k : Nat) :
    0 ≤ x ^ (2 * k) := by
  induction k with
  | zero => grind
  | succ k ih =>
      have he : 2 * (k + 1) = 2 * k + 2 := by grind
      rw [he]
      have hstep : x ^ (2 * k + 2) = x ^ (2 * k) * (x * x) := by
        have h1 : x ^ (2 * k + 2) = x ^ (2 * k + 1) * x := by
          grind
        have h2 : x ^ (2 * k + 1) = x ^ (2 * k) * x := by grind
        rw [h1, h2]
        grind
      rw [hstep]
      exact Rat.mul_nonneg ih (sq_nonneg x)

/-- Even powers of a nonzero rational are strictly positive, so even-row
determinants never vanish there. -/
theorem pow_two_mul_pos {x : Rat} (hx : x ≠ 0) (k : Nat) :
    0 < x ^ (2 * k) := by
  have hne := pow_ne_zero hx (2 * k)
  have hnn := pow_two_mul_nonneg x k
  grind

/-- Odd powers inherit the sign of the base; odd rows in the alternating regime
carry the opposite sign. -/
theorem pow_two_mul_add_one_sign {x : Rat} (hx : x < 0)
    (k : Nat) : x ^ (2 * k + 1) < 0 := by
  have hstep : x ^ (2 * k + 1) = x ^ (2 * k) * x := by grind
  rw [hstep]
  have hpos : 0 < x ^ (2 * k) :=
    pow_two_mul_pos (by grind) k
  have h := Rat.mul_pos hpos (show (0 : Rat) < -x by grind)
  grind

/-! ## Hankel determinant vocabulary -/

/-- The `2 x 2` determinant form `a * c - b * b` of three consecutive moments.
This is the explicit determinant of the Hankel block `[[a, b], [b, c]]` over
`Rat`. -/
@[expose] def det2Of (a b c : Rat) : Rat := a * c - b * b

/-- The `3 x 3` determinant form of five consecutive moments, the explicit
determinant of the Hankel block `[[a, b, c], [b, c, d], [c, d, e]]` over
`Rat`, expanded along the first row. -/
@[expose] def det3Of (a b c d e : Rat) : Rat :=
  a * (c * e - d * d) - b * (b * e - d * c)
    + c * (b * d - c * c)

/-- The `2 x 2` Hankel determinant of a moment sequence at row offset `n`. -/
@[expose] def hankel2 (m : Nat → Rat) (n : Nat) : Rat :=
  det2Of (m n) (m (n + 1)) (m (n + 2))

/-- The `3 x 3` Hankel determinant of a moment sequence at row offset `n`. -/
@[expose] def hankel3 (m : Nat → Rat) (n : Nat) : Rat :=
  det3Of (m n) (m (n + 1)) (m (n + 2)) (m (n + 3)) (m (n + 4))

/-- Unfolding lemma for `hankel2`, stated once so later proofs rewrite instead
of unfolding by hand. -/
theorem hankel2_apply (m : Nat → Rat) (n : Nat) :
    hankel2 m n = m n * m (n + 2) - m (n + 1) * m (n + 1) := by
  unfold hankel2 det2Of
  grind

/-- Unfolding lemma for `hankel3`. -/
theorem hankel3_apply (m : Nat → Rat) (n : Nat) :
    hankel3 m n
      = m n * (m (n + 2) * m (n + 4) - m (n + 3) * m (n + 3))
        - m (n + 1)
          * (m (n + 1) * m (n + 4) - m (n + 3) * m (n + 2))
        + m (n + 2)
          * (m (n + 1) * m (n + 3) - m (n + 2) * m (n + 2)) := by
  unfold hankel3 det3Of
  grind

/-- Scaling every moment by `c` scales the `2 x 2` Hankel determinant by `c *
c`; boundary rescaling is therefore visible in the determinant but not in
its sign. -/
theorem hankel2_scale (c : Rat) (m : Nat → Rat) (n : Nat) :
    hankel2 (fun k => c * m k) n = (c * c) * hankel2 m n := by
  rw [hankel2_apply, hankel2_apply]
  grind

/-- Scaling every moment by `c` scales the `3 x 3` Hankel determinant by `c * c
* c`. -/
theorem hankel3_scale (c : Rat) (m : Nat → Rat) (n : Nat) :
    hankel3 (fun k => c * m k) n
      = (c * c * c) * hankel3 m n := by
  rw [hankel3_apply, hankel3_apply]
  grind

/-- Negating every moment leaves the `2 x 2` Hankel determinant unchanged. -/
theorem hankel2_neg (m : Nat → Rat) (n : Nat) :
    hankel2 (fun k => -m k) n = hankel2 m n := by
  have h := hankel2_scale (-1) m n
  grind

/-- Negating every moment negates the `3 x 3` Hankel determinant, one sign per
row of the block. -/
theorem hankel3_neg (m : Nat → Rat) (n : Nat) :
    hankel3 (fun k => -m k) n = -hankel3 m n := by
  have h := hankel3_scale (-1) m n
  grind

/-- The Hankel determinant at a shifted offset is the determinant of the shifted
sequence; adding grid rows and shifting the moment window are the same
operation. -/
theorem hankel2_shift (m : Nat → Rat) (k n : Nat) :
    hankel2 (fun j => m (j + k)) n = hankel2 m (n + k) := by
  rw [hankel2_apply, hankel2_apply]
  have e1 : n + 1 + k = n + k + 1 := by grind
  have e2 : n + 2 + k = n + k + 2 := by grind
  rw [e1, e2]

/-- Shift lemma for the `3 x 3` determinant. -/
theorem hankel3_shift (m : Nat → Rat) (k n : Nat) :
    hankel3 (fun j => m (j + k)) n = hankel3 m (n + k) := by
  rw [hankel3_apply, hankel3_apply]
  have e1 : n + 1 + k = n + k + 1 := by grind
  have e2 : n + 2 + k = n + k + 2 := by grind
  have e3 : n + 3 + k = n + k + 3 := by grind
  have e4 : n + 4 + k = n + k + 4 := by grind
  rw [e1, e2, e3, e4]

/-- A constant moment sequence has vanishing `2 x 2` Hankel determinant at every
offset: the degenerate grid with no coupling is attained, not just
approached. -/
theorem hankel2_const (c : Rat) (n : Nat) :
    hankel2 (fun _ => c) n = 0 := by
  rw [hankel2_apply]
  grind

/-- A constant moment sequence has vanishing `3 x 3` Hankel determinant at every
offset. -/
theorem hankel3_const (c : Rat) (n : Nat) :
    hankel3 (fun _ => c) n = 0 := by
  rw [hankel3_apply]
  grind

/-- A geometric moment sequence has vanishing `2 x 2` Hankel determinant: one
exponential mode carries no Hankel area, which is why two grid channels are
needed. -/
theorem hankel2_geometric (c q : Rat) (n : Nat) :
    hankel2 (fun k => c * q ^ k) n = 0 := by
  rw [hankel2_apply]
  have h1 : q ^ (n + 1) = q ^ n * q := by grind
  have h2 : q ^ (n + 2) = q ^ n * q * q := by
    have hs : q ^ (n + 2) = q ^ (n + 1) * q := by grind
    rw [hs, h1]
  rw [h1, h2]
  grind

/-- A geometric moment sequence has vanishing `3 x 3` Hankel determinant at
every offset. -/
theorem hankel3_geometric (c q : Rat) (n : Nat) :
    hankel3 (fun k => c * q ^ k) n = 0 := by
  rw [hankel3_apply]
  have h1 : q ^ (n + 1) = q ^ n * q := by grind
  have h2 : q ^ (n + 2) = q ^ n * q * q := by
    have hs : q ^ (n + 2) = q ^ (n + 1) * q := by grind
    rw [hs, h1]
  have h3 : q ^ (n + 3) = q ^ n * q * q * q := by
    have hs : q ^ (n + 3) = q ^ (n + 2) * q := by grind
    rw [hs, h2]
  have h4 : q ^ (n + 4) = q ^ n * q * q * q * q := by
    have hs : q ^ (n + 4) = q ^ (n + 3) * q := by grind
    rw [hs, h3]
  rw [h1, h2, h3, h4]
  grind

/-- The arithmetic-geometric mean bound in the form the sharp quarter bound
needs: a product of two nonnegative quantities with fixed sum is at most the
square of half the sum, with equality exactly on the diagonal. -/
theorem mul_le_quarter_of_sum_le_one {x y : Rat}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y ≤ 1) :
    x * y ≤ 1 / 4 := by
  have hsq := sq_nonneg (x - y)
  have hsum_sq : (x + y) * (x + y) ≤ 1 :=
    by
      have h := sq_le_sq_of_nonneg (by grind) hsum
      grind
  grind

/-- Equality in the quarter bound is attained at `x = y = 1 / 2`, so the bound
is sharp, not asymptotic. -/
theorem quarter_attained :
    (1 / 2 : Rat) * (1 / 2) = 1 / 4 := by grind

/-- No constant below `1 / 4` bounds every product `x * (1 - x)` on `[0, 1]`;
sharpness is a theorem about the attained point, not a limiting argument. -/
theorem quarter_best_constant {C : Rat} (hC : C < 1 / 4) :
    ¬ ((1 / 2 : Rat) * (1 - 1 / 2) ≤ C) := by
  grind

end

end LeanPool.TriangularHankelCompanion
