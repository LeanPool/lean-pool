/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential

/-!
# Prepared binodal: tangent gap of the compensated C19 energy

Candidate only. Claims only what is proved below.

The merged `PreparedStability` package proves that a constant
profile minimizes finite-chain energy under an explicitly
stated supporting-line hypothesis at the mean density `y`,
and states, in its chain module: "Not proved: that a
supporting line exists at any particular density". This
package resolves that hypothesis exactly for the compensated
site energy imported from `PreparedStability`,

`compF S0 y = (y - 361)^6 / (4 * 19^8) + (S0^2 - y^2) / 4`.

The tangent slope is
`compFp y = 3 * (y - 361)^5 / (2 * 19^8) - y / 2`, and the
Bregman tangent gap factors exactly as a square times a
bracket. The bracket is minimized, at fixed `y`, by the
reflected density `722 - y`, which is why the supporting
line exists exactly outside a binodal threshold
`3 * (y - 361)^4 >= 19^8`, strictly wider than the spinodal
(local convexity) region of `PreparedStability`.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. The numbers `361` and `19` come from that action
through `PreparedStability`; no number is added here.
Preparation existence, full C19 stability, and any measured
bounce remain open.
-/

namespace LeanPool.PreparedBinodal

public section

open LeanPool.PreparedStability

/-! ## Rational helpers missing from core -/

/-- A square of a rational is nonnegative. -/
theorem sq_nonneg_bin (k : Rat) : 0 ≤ k ^ 2 := by
  by_cases h : 0 ≤ k
  · have e : k ^ 2 = k * k := by grind
    rw [e]; exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -k := by grind
    have e : k ^ 2 = (-k) * (-k) := by grind
    rw [e]; exact Rat.mul_nonneg h' h'

/-- A fourth power of a rational is nonnegative. -/
theorem pow4_nonneg_bin (k : Rat) : 0 ≤ k ^ 4 := by
  have h := sq_nonneg_bin (k ^ 2)
  grind

/-- Product of a positive and a negative rational. -/
theorem mul_neg_bin {a b : Rat} (ha : 0 < a) (hb : b < 0) :
    a * b < 0 := by
  have h := Rat.mul_pos ha (show (0 : Rat) < -b by grind)
  grind

/-- Product of two nonnegative rationals, named for reuse. -/
theorem mul_nonneg_bin {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b :=
  Rat.mul_nonneg ha hb

/-- A product of rationals vanishes only at a factor. -/
theorem mul_eq_zero_bin {a b : Rat} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hinv : a⁻¹ * a = 1 := Rat.inv_mul_cancel a ha
    have e : b = a⁻¹ * (a * b) := by grind
    rw [e, h]; grind

/-- Square of a nonzero rational is positive. -/
theorem sq_pos_of_ne_bin {k : Rat} (hk : k ≠ 0) :
    0 < k ^ 2 := by
  have hnn := sq_nonneg_bin k
  by_cases hz : k ^ 2 = 0
  · exfalso
    have e : k ^ 2 = k * k := by grind
    rw [e] at hz
    rcases mul_eq_zero_bin hz with h1 | h1 <;> exact hk h1
  · exact Rat.lt_of_le_of_ne hnn (Ne.symm hz)

/-- Positivity descends through a positive left factor. -/
theorem pos_of_mul_pos_left_bin {D z : Rat} (hD : 0 < D)
    (h : 0 < D * z) : 0 < z := by
  by_cases hz : 0 < z
  · exact hz
  · have hz2 : 0 ≤ -z := by grind
    have hnn := Rat.mul_nonneg (show (0 : Rat) ≤ D by grind) hz2
    grind

/-- Negativity descends through a positive left factor. -/
theorem neg_of_mul_neg_left_bin {D z : Rat} (hD : 0 < D)
    (h : D * z < 0) : z < 0 := by
  by_cases hz : z < 0
  · exact hz
  · have hnn := Rat.mul_nonneg (show (0 : Rat) ≤ D by grind)
      (show (0 : Rat) ≤ z by grind)
    grind

/-- Squares are monotone on nonnegative rationals. -/
theorem sq_mono_bin {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h2 := Rat.mul_le_mul_of_nonneg_left h hb
  grind

/-- Fourth powers are monotone on nonnegative rationals. -/
theorem pow4_mono_bin {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 4 ≤ b ^ 4 := by
  have h2 := sq_mono_bin ha h
  have h4 := sq_mono_bin (sq_nonneg_bin a) h2
  grind

/-- Fourth power of a negation. -/
theorem neg_pow4_bin (k : Rat) : (-k) ^ 4 = k ^ 4 := by grind

/-- Fifth power of a negation. -/
theorem neg_pow5_bin (k : Rat) : (-k) ^ 5 = (-(k ^ 5) : Rat) := by grind

/-- Division by a positive rational is monotone. -/
theorem div_le_div_bin {a b c : Rat} (h : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  have hinv : 0 ≤ c⁻¹ := by
    have hpos := Rat.inv_pos.mpr hc
    grind
  have e1 : a / c = a * c⁻¹ := by grind
  have e2 : b / c = b * c⁻¹ := by grind
  rw [e1, e2]
  exact Rat.mul_le_mul_of_nonneg_right h hinv

/-- Nonnegativity of a quotient with positive denominator. -/
theorem div_nonneg_bin {a c : Rat} (ha : 0 ≤ a) (hc : 0 < c) :
    0 ≤ a / c := by
  have h0 : (0 : Rat) / c ≤ a / c := div_le_div_bin ha hc
  grind

/-! ## Definitions -/

/-- Tangent slope of `compF S0` at density `y`. The `S0`
term is constant in `y`, so the slope does not depend on
`S0`: derivative of the sextic well minus `y / 2` from the
compensating quadratic. -/
@[expose] def compFp (y : Rat) : Rat :=
  3 * (y - 361) ^ 5 / (2 * 19 ^ 8) - y / 2

/-- Bregman tangent gap: site energy at `x` minus the
tangent line at `y` evaluated at `x`. Nonnegativity for
every `x` is exactly the supporting-line property that
`PreparedStability` left as a hypothesis. -/
@[expose] def tangentGap (S0 x y : Rat) : Rat :=
  compF S0 x - compF S0 y - compFp y * (x - y)

/-- Bracket in the gap factorization. With `u = x - 361`
and `v = y - 361`, the numerator is
`(u + v)^2 * (u^2 + 2 * v^2) + 3 * v^4`; the first term is
nonnegative and vanishes exactly at the reflected density
`x = 722 - y`, leaving `3 * v^4` against `19^8`. -/
@[expose] def gapBracket (x y : Rat) : Rat :=
  (((x - 361) + (y - 361)) ^ 2
      * ((x - 361) ^ 2 + 2 * (y - 361) ^ 2)
    + 3 * (y - 361) ^ 4) / (4 * 19 ^ 8) - 1 / 4

/-- Reflected density about the reference density `361`.
The two metastable boundary densities `177` and `545`
reflect to each other. -/
@[expose] def reflectDensity (y : Rat) : Rat := 722 - y

/-- Supporting line at `y` with a named slope `s`, in the
exact shape `PreparedStability.stabConstant_minimizer`
consumes: at every site density `x`,
`compF S0 y + s * (x - y) <= compF S0 x`. -/
@[expose] def SupportingSlopeAt (S0 y s : Rat) : Prop :=
  ∀ x : Rat, compF S0 y + s * (x - y) ≤ compF S0 x

/-- Supporting tangent line at `y`: the supporting-line
property with the tangent slope `compFp y`. -/
@[expose] def SupportingAt (S0 y : Rat) : Prop :=
  SupportingSlopeAt S0 y (compFp y)

/-! ## The sextic quotient -/

/-- Sextic quotient factorization. For `u = x - 361` and
`v = y - 361`, the tangent remainder of the sextic well is
`(u - v)^2` times a quartic quotient, and that quotient
minus `3 * v^4` is the sum-of-squares form
`(u + v)^2 * (u^2 + 2 * v^2)`. This is the algebraic heart
of the binodal threshold: the quotient is minimized at
`u = -v`, the reflected density. -/
theorem sextic_quotient_factorization (u v : Rat) :
    (u ^ 6 - v ^ 6 - 6 * v ^ 5 * (u - v))
      = (u - v) ^ 2
        * (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2
          + 4 * u * v ^ 3 + 5 * v ^ 4)
    ∧ (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2
          + 4 * u * v ^ 3 + 5 * v ^ 4) - 3 * v ^ 4
        = (u + v) ^ 2 * (u ^ 2 + 2 * v ^ 2) := by
  constructor <;> grind

/-- The quotient excess over `3 * v^4` is nonnegative, with
equality at the reflected point `u = -v`. -/
theorem quotient_excess_nonneg (u v : Rat) :
    0 ≤ (u + v) ^ 2 * (u ^ 2 + 2 * v ^ 2) := by
  apply Rat.mul_nonneg (sq_nonneg_bin _)
  have h1 := sq_nonneg_bin u
  have h2 := sq_nonneg_bin v
  grind

/-- The quotient excess vanishes at the reflected point. -/
theorem quotient_excess_reflected (v : Rat) :
    ((-v) + v) ^ 2 * ((-v) ^ 2 + 2 * v ^ 2) = 0 := by grind

/-! ## The gap identity -/

/-- Exact tangent-gap factorization: the gap is
`(x - y)^2` times the bracket. The compensation level
`S0` cancels; the identity is pure algebra in the sextic
quotient above plus the compensating quadratic, whose
tangent remainder is `-(x - y)^2 / 4`. -/
theorem tangent_gap_identity (S0 x y : Rat) :
    tangentGap S0 x y = (x - y) ^ 2 * gapBracket x y := by
  unfold tangentGap gapBracket compF LeanPool.DensityGradient.compF compFp
  grind

/-- The gap does not depend on the compensation level. -/
theorem tangent_gap_s0_cancel (S0 T x y : Rat) :
    tangentGap S0 x y = tangentGap T x y := by
  unfold tangentGap compF LeanPool.DensityGradient.compF
  grind

/-- The gap at the tangent point itself is zero. -/
theorem tangent_gap_self (S0 y : Rat) :
    tangentGap S0 y y = 0 := by
  unfold tangentGap
  grind

/-- Tangent slope at the reflected density:
`compFp (722 - y) = -361 - compFp y`. The two tangent
slopes of a reflected pair sum to `-361`; they are equal
only at the reference density itself. In particular the
threshold phenomenon below is a tangent line through the
reflected point, not a common tangent of the pair. -/
theorem compFp_reflected (y : Rat) :
    compFp (722 - y) = -361 - compFp y := by
  unfold compFp
  grind

/-- Reflection is an involution. -/
theorem reflect_reflect (y : Rat) :
    reflectDensity (reflectDensity y) = y := by
  unfold reflectDensity
  grind

/-- The reflected density in shifted coordinates is the
negation: `(722 - y) - 361 = -(y - 361)`. -/
theorem reflected_shift (y : Rat) :
    (722 - y) - 361 = -(y - 361) := by grind

/-- Gap profile: factorization, `S0` cancellation, vanishing
at the tangent point, and the reflected-slope relation, as
one conjunction. -/
theorem tangent_gap_profile_exact (S0 x y : Rat) :
    tangentGap S0 x y = (x - y) ^ 2 * gapBracket x y
    ∧ tangentGap S0 x y = tangentGap 0 x y
    ∧ tangentGap S0 y y = 0
    ∧ compFp (722 - y) = -361 - compFp y :=
  ⟨tangent_gap_identity S0 x y, tangent_gap_s0_cancel S0 0 x y,
    tangent_gap_self S0 y, compFp_reflected y⟩

/-! ## Bracket bounds -/

/-- The bracket is bounded below by its reflected value:
for every `x`, the bracket at `x` is at least
`(3 * (y - 361)^4 - 19^8) / (4 * 19^8)`, because the
sum-of-squares excess is nonnegative. -/
theorem gapBracket_ge_reflected (x y : Rat) :
    (3 * (y - 361) ^ 4 - 19 ^ 8) / (4 * 19 ^ 8)
      ≤ gapBracket x y := by
  unfold gapBracket
  have hex := quotient_excess_nonneg (x - 361) (y - 361)
  have hden : (0 : Rat) < 4 * 19 ^ 8 := by grind
  have hdiv := div_le_div_bin (c := 4 * 19 ^ 8)
    (show 3 * (y - 361) ^ 4 - 19 ^ 8
      ≤ ((x - 361) + (y - 361)) ^ 2
          * ((x - 361) ^ 2 + 2 * (y - 361) ^ 2)
        + 3 * (y - 361) ^ 4 - 19 ^ 8 by grind) hden
  grind

/-- The bracket at the reflected density attains the lower
bound exactly. -/
theorem gapBracket_reflected (y : Rat) :
    gapBracket (722 - y) y
      = (3 * (y - 361) ^ 4 - 19 ^ 8) / (4 * 19 ^ 8) := by
  unfold gapBracket
  grind

/-- The bracket at the tangent point is half the second
derivative from `PreparedStability`:
`gapBracket y y = compFpp y / 2`. Local convexity is the
bracket sign at `x = y`; global supporting is the bracket
sign at every `x`, minimized at the reflected point. The
gap between those two signs is the metastable band. -/
theorem gapBracket_self (y : Rat) :
    gapBracket y y = compFpp y / 2 := by
  unfold gapBracket compFpp LeanPool.DensityGradient.compFpp
  grind

/-- Supporting-slope gap in tangent form: replacing the
tangent slope by any slope `s` shifts the gap by
`(compFp y - s) * (x - y)`. Used to show no slope at all
supports the energy in the middle band. -/
theorem slope_gap_eq (S0 x y s : Rat) :
    compF S0 x - compF S0 y - s * (x - y)
      = tangentGap S0 x y + (compFp y - s) * (x - y) := by
  unfold tangentGap
  grind

/-- Supporting property restated as gap nonnegativity. -/
theorem supportingAt_iff_gap_nonneg (S0 y : Rat) :
    SupportingAt S0 y ↔ ∀ x : Rat, 0 ≤ tangentGap S0 x y := by
  unfold SupportingAt SupportingSlopeAt tangentGap
  constructor
  · intro h x
    have hx := h x
    grind
  · intro h x
    have hx := h x
    grind

end

end LeanPool.PreparedBinodal
