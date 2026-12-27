/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedBinodal.Basic

/-!
# Prepared binodal: the supporting line exists exactly
outside the binodal threshold

Candidate only. Claims only what is proved below.

Main content: the tangent gap at the reflected density
`722 - y` is exact, the supporting tangent line at `y`
exists for every rational site density `x` if and only if
`19^8 <= 3 * (y - 361)^4`, the gap is strict off the
tangent point strictly outside the threshold, and equality
in the gap is characterized exactly. The secant slope of a
reflected pair is the constant `-361 / 2`, and the tangent
slope equals it exactly at the threshold (or at the
reference density): the threshold is where the tangent
line passes through the reflected point.

This discharges, and delimits, the supporting-line
hypothesis that merged `PreparedStability` stated without
resolving. No claim is made that a rational density attains
`3 * (y - 361)^4 = 19^8`; equality cases are stated as
that bracket condition, not as unattainability.
-/

namespace LeanPool.PreparedBinodal

public section

open LeanPool.PreparedStability

/-! ## Reflected gap, exact -/

/-- Tangent gap at the reflected density, exact:
`(722 - 2y)^2 * (3 * (y - 361)^4 - 19^8) / (4 * 19^8)`.
Its sign is the sign of `3 * (y - 361)^4 - 19^8` whenever
`y` is not the reference density `361`, where the reflected
density coincides with `y` and the gap vanishes trivially. -/
theorem reflected_gap_exact (S0 y : Rat) :
    tangentGap S0 (722 - y) y
      = (722 - 2 * y) ^ 2 * (3 * (y - 361) ^ 4 - 19 ^ 8)
        / (4 * 19 ^ 8) := by
  rw [tangent_gap_identity, gapBracket_reflected]
  grind

/-- Reflected gap is negative strictly inside the binodal
threshold, away from the reference density. This is the
witness that refutes any supporting-line claim there. -/
theorem reflected_gap_neg (S0 y : Rat) (hy : y ≠ 361)
    (h : 3 * (y - 361) ^ 4 < 19 ^ 8) :
    tangentGap S0 (722 - y) y < 0 := by
  rw [reflected_gap_exact]
  have hsq : (0 : Rat) < (722 - 2 * y) ^ 2 :=
    by have h := sq_pos' (d := 722 - 2 * y) (by grind); grind
  have hnum : (722 - 2 * y) ^ 2 * (3 * (y - 361) ^ 4 - 19 ^ 8)
      < 0 :=
    mul_neg_bin hsq (by grind)
  have hden : (0 : Rat) < 4 * 19 ^ 8 := by grind
  rw [Rat.div_lt_iff hden]
  grind

/-- Reflected gap is positive strictly outside the binodal
threshold, away from the reference density. -/
theorem reflected_gap_pos (S0 y : Rat) (hy : y ≠ 361)
    (h : 19 ^ 8 < 3 * (y - 361) ^ 4) :
    0 < tangentGap S0 (722 - y) y := by
  rw [reflected_gap_exact]
  have hsq : (0 : Rat) < (722 - 2 * y) ^ 2 :=
    by have h := sq_pos' (d := 722 - 2 * y) (by grind); grind
  have hnum : 0 < (722 - 2 * y) ^ 2
      * (3 * (y - 361) ^ 4 - 19 ^ 8) :=
    Rat.mul_pos hsq (by grind)
  have hden : (0 : Rat) < 4 * 19 ^ 8 := by grind
  rw [Rat.lt_div_iff hden]
  grind

/-- At the reference density the reflected witness
degenerates, and the neighboring density `362` is the
witness instead: the gap there is negative. The supporting
line fails at `361` as well; only the witness changes. -/
theorem gap_neg_at_reference (S0 : Rat) :
    tangentGap S0 362 361 < 0 := by
  unfold tangentGap compF LeanPool.DensityGradient.compF compFp
  grind

/-! ## Supporting line: sufficiency -/

/-- Outside the binodal threshold the tangent line supports
the compensated energy at every rational site density:
the bracket is bounded below by a nonnegative reflected
value, and the gap is a square times the bracket. -/
theorem supporting_of_threshold (S0 y : Rat)
    (h : 19 ^ 8 ≤ 3 * (y - 361) ^ 4) :
    SupportingAt S0 y := by
  rw [supportingAt_iff_gap_nonneg]
  intro x
  rw [tangent_gap_identity]
  apply Rat.mul_nonneg (by have h := sq_nonneg' (x - y); grind)
  have hge := gapBracket_ge_reflected x y
  have hnn : (0 : Rat)
      ≤ (3 * (y - 361) ^ 4 - 19 ^ 8) / (4 * 19 ^ 8) := by
    have hden : (0 : Rat) < 4 * 19 ^ 8 := by grind
    exact (show 0 ≤ (3 * (y - 361) ^ 4 - 19 ^ 8) / (4 * 19 ^ 8) by
      have hdiv := div_le_div_bin (a := 0)
        (b := 3 * (y - 361) ^ 4 - 19 ^ 8) (by grind) hden
      have hz : (0 : Rat) / (4 * 19 ^ 8) = 0 := by grind
      rw [hz] at hdiv
      exact hdiv)
  grind

/-- Gap nonnegativity outside the threshold, pointwise. -/
theorem gap_nonneg_of_threshold (S0 x y : Rat)
    (h : 19 ^ 8 ≤ 3 * (y - 361) ^ 4) :
    0 ≤ tangentGap S0 x y := by
  have hsupp := supporting_of_threshold S0 y h
  rw [supportingAt_iff_gap_nonneg] at hsupp
  exact hsupp x

/-- Restricted supporting line on nonnegative densities
follows from the all-density statement; stated because
physical site densities are nonnegative, while the exact
threshold theorem needs no such restriction. -/
theorem supporting_nonneg_of_threshold (S0 y : Rat)
    (h : 19 ^ 8 ≤ 3 * (y - 361) ^ 4) :
    ∀ x : Rat, 0 ≤ x →
      compF S0 y + compFp y * (x - y) ≤ compF S0 x := by
  intro x _
  have hsupp := supporting_of_threshold S0 y h
  exact hsupp x

/-! ## Supporting line: necessity and the exact iff -/

/-- Inside the binodal threshold the tangent line does not
support the energy: the reflected density beats it, except
at the reference density where `362` beats it. -/
theorem not_supporting_of_below (S0 y : Rat)
    (h : 3 * (y - 361) ^ 4 < 19 ^ 8) :
    ¬ SupportingAt S0 y := by
  intro hsupp
  rw [supportingAt_iff_gap_nonneg] at hsupp
  by_cases hy : y = 361
  · subst hy
    have hneg := gap_neg_at_reference S0
    have hnn := hsupp 362
    grind
  · have hneg := reflected_gap_neg S0 y hy h
    have hnn := hsupp (722 - y)
    grind

/-- Exact characterization: the supporting tangent line at
`y` exists (for all rational site densities) if and only
if `19^8 <= 3 * (y - 361)^4`. This is the hypothesis
`PreparedStability` left open, resolved with both
directions: sufficiency by the bracket bound, necessity by
the reflected witness. -/
theorem supporting_iff_threshold (S0 y : Rat) :
    SupportingAt S0 y ↔ 19 ^ 8 ≤ 3 * (y - 361) ^ 4 := by
  constructor
  · intro hsupp
    by_cases h : 19 ^ 8 ≤ 3 * (y - 361) ^ 4
    · exact h
    · exfalso
      exact not_supporting_of_below S0 y (by grind) hsupp
  · intro h
    exact supporting_of_threshold S0 y h

/-! ## Strictness and equality -/

/-- Strictly outside the threshold, the gap is strictly
positive at every site density different from `y`: the
bracket is bounded below by a positive reflected value.
This is what makes the constant profile the unique
minimizer in the integer stable region downstream. -/
theorem gap_strict_of_far (S0 x y : Rat)
    (h : 19 ^ 8 < 3 * (y - 361) ^ 4) (hx : x ≠ y) :
    0 < tangentGap S0 x y := by
  rw [tangent_gap_identity]
  have hsq : (0 : Rat) < (x - y) ^ 2 :=
    by have h := sq_pos' (d := x - y) (by grind); grind
  have hge := gapBracket_ge_reflected x y
  have hpos : (0 : Rat)
      < (3 * (y - 361) ^ 4 - 19 ^ 8) / (4 * 19 ^ 8) := by
    have hden : (0 : Rat) < 4 * 19 ^ 8 := by grind
    rw [Rat.lt_div_iff hden]
    grind
  exact Rat.mul_pos hsq (by grind)

/-- Equality characterization: the tangent gap vanishes
exactly at the tangent point or where the bracket
vanishes, and the bracket vanishes exactly when the
sum-of-squares excess plus `3 * (y - 361)^4` equals
`19^8`. At the reflected density the excess is zero, so
bracket equality there is the threshold equality
`3 * (y - 361)^4 = 19^8`, stated as a condition; whether a
rational density attains it is not claimed either way. -/
theorem equality_characterization (S0 x y : Rat) :
    (tangentGap S0 x y = 0 ↔ x = y ∨ gapBracket x y = 0)
    ∧ (gapBracket x y = 0
        ↔ ((x - 361) + (y - 361)) ^ 2
            * ((x - 361) ^ 2 + 2 * (y - 361) ^ 2)
          + 3 * (y - 361) ^ 4 = 19 ^ 8) := by
  constructor
  · rw [tangent_gap_identity]
    constructor
    · intro h
      rcases mul_eq_zero_bin h with h1 | h1
      · left
        have e : (x - y) ^ 2 = (x - y) * (x - y) := by grind
        rw [e] at h1
        rcases mul_eq_zero_bin h1 with h2 | h2 <;> grind
      · right; exact h1
    · intro h
      rcases h with h1 | h1
      · subst h1; grind
      · rw [h1]; grind
  · unfold gapBracket
    constructor
    · intro h; grind
    · intro h; grind

/-- In the strict region, gap equality forces `x = y`. -/
theorem gap_eq_zero_iff_of_far (S0 x y : Rat)
    (h : 19 ^ 8 < 3 * (y - 361) ^ 4) :
    tangentGap S0 x y = 0 ↔ x = y := by
  constructor
  · intro hz
    by_cases hx : x = y
    · exact hx
    · have hpos := gap_strict_of_far S0 x y h hx
      grind
  · intro hx
    subst hx
    exact tangent_gap_self S0 x

/-! ## Reflected secant slope -/

/-- Secant slope of a reflected pair is the constant
`-361 / 2`, independent of `y` and `S0`: the sextic well
is even about `361`, so only the compensating quadratic
contributes. Stated multiplied out to avoid division. -/
theorem reflected_secant_slope (S0 y : Rat) :
    compF S0 (722 - y) - compF S0 y
      = (-361 / 2) * ((722 - y) - y) := by
  unfold compF LeanPool.DensityGradient.compF
  grind

/-- The tangent slope equals the reflected secant slope
exactly at the threshold, or at the reference density:
`compFp y = -361 / 2` iff `y = 361` or
`3 * (y - 361)^4 = 19^8`. Equivalently the tangent line at
`y` passes through the reflected point exactly then. This
is a tangent-through-reflected-point statement, not a
common tangent: the reflected tangent slope is
`-361 - compFp y`, different unless `y = 361`. -/
theorem tangent_eq_secant_iff (y : Rat) :
    compFp y = -361 / 2
      ↔ y = 361 ∨ 3 * (y - 361) ^ 4 = 19 ^ 8 := by
  unfold compFp
  constructor
  · intro h
    by_cases hy : y = 361
    · exact Or.inl hy
    · right
      have hv : (y - 361) ≠ 0 := by grind
      have hfact : (y - 361)
          * (3 * (y - 361) ^ 4 - 19 ^ 8) = 0 := by grind
      rcases mul_eq_zero_bin hfact with h1 | h1
      · exact absurd h1 hv
      · grind
  · intro h
    rcases h with h1 | h1
    · subst h1; grind
    · grind

/-- Reflected point on the tangent line, exact condition,
away from the reference density. -/
theorem reflected_on_tangent_iff (S0 y : Rat) (hy : y ≠ 361) :
    compF S0 (722 - y)
        = compF S0 y + compFp y * ((722 - y) - y)
      ↔ 3 * (y - 361) ^ 4 = 19 ^ 8 := by
  have hgap := reflected_gap_exact S0 y
  constructor
  · intro h
    have hz : tangentGap S0 (722 - y) y = 0 := by
      unfold tangentGap; grind
    rw [hgap] at hz
    have hne : (722 - 2 * y) ^ 2 ≠ 0 := by
      intro hz2
      have e : (722 - 2 * y) ^ 2
          = (722 - 2 * y) * (722 - 2 * y) := by grind
      rw [e] at hz2
      rcases mul_eq_zero_bin hz2 with h1 | h1 <;> grind
    have hnum : (722 - 2 * y) ^ 2
        * (3 * (y - 361) ^ 4 - 19 ^ 8) = 0 := by grind
    rcases mul_eq_zero_bin hnum with h1 | h1
    · exact absurd h1 hne
    · grind
  · intro h
    have hz : tangentGap S0 (722 - y) y = 0 := by
      rw [hgap, h]; grind
    unfold tangentGap at hz
    grind

end

end LeanPool.PreparedBinodal
