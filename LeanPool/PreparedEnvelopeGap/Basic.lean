/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential

/-!
# Prepared lower-bound gap: tilted profile and rational line

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

The compensated C19 site energy imported from the merged
`PreparedStability` package is

`compF S0 y = (y - 361)^6 / (4 * 19^8) + (S0^2 - y^2) / 4`.

Tilting by the coexistence slope `-361 / 2` collapses it to
a constant plus a cubic profile in the squared displacement
`t = (y - 361)^2`. The rational line of that slope through
the derived integer `75241` lies strictly under the energy
at every rational density, with an exact sum-of-squares
deficit. This line is a strict lower bound only: it is not
the envelope and no optimal bound is claimed. It can be
raised by `61202 / (4 * 19^8)` and still lie strictly below
the energy, as proved below. The arithmetic module proves
the threshold itself has no rational point.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. The numbers `361` and `19` come from that action
through `PreparedStability`; `75241` is a derived integer
bound. Preparation existence, full C19 stability, and any
measured bounce remain open.
-/

namespace LeanPool.PreparedEnvelopeGap

public section

open LeanPool.PreparedStability

/-! ## Definitions -/

/-- Tilted profile in squared displacement `t`: tilting the
site energy by the coexistence slope leaves this cubic. -/
@[expose] def tiltProfile (t : Rat) : Rat :=
  t ^ 3 / (4 * 19 ^ 8) - t / 4

/-- Rational strict lower-bound line of slope `-361 / 2`, intercept
from the derived integer `75241`, the upper end of the
squared-displacement window `75240 < t < 75241` around the
coexistence threshold `3 * t^2 = 19^8`. -/
@[expose] def lowerBoundLine (S0 y : Rat) : Rat :=
  -361 * y / 2 + (S0 ^ 2 + 361 ^ 2) / 4
    - 75241 ^ 3 / (2 * 19 ^ 8)

/-- Exact deficit numerator profile: the gap between site
energy and the lower-bound line is this over `4 * 19^8`. -/
@[expose] def deficitProfile (t : Rat) : Rat :=
  ((t - 75241) ^ 2 * (t + 150482) + 61202 * t)
    / (4 * 19 ^ 8)

/-! ## Rational helpers missing from core -/

/-- A square of a rational is nonnegative. -/
theorem sq_nonneg_gap (k : Rat) : 0 ≤ k ^ 2 := by
  by_cases h : 0 ≤ k
  · have e : k ^ 2 = k * k := by grind
    rw [e]; exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -k := by grind
    have e : k ^ 2 = (-k) * (-k) := by grind
    rw [e]; exact Rat.mul_nonneg h' h'

/-- A product of nonnegative rationals is nonnegative. -/
theorem mul_nonneg_gap {a b : Rat} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

/-- Division by a positive rational preserves positivity. -/
theorem div_pos_gap {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  have e : a / b = a * b⁻¹ := by grind
  rw [e]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

/-! ## Main results -/

/-- Tilted profile identity: tilting by the coexistence
slope collapses the site energy to a constant plus the
cubic profile of the squared displacement, and the `S0`
dependence is the constant shift `S0^2 / 4` only. -/
theorem tilted_profile_identity (S0 y : Rat) :
    compF S0 y + 361 * y / 2
      = (S0 ^ 2 + 361 ^ 2) / 4
        + tiltProfile ((y - 361) ^ 2)
    ∧ compF S0 y = compF 0 y + S0 ^ 2 / 4 := by
  constructor <;> simp [compF, LeanPool.DensityGradient.compF, tiltProfile] <;> grind

/-- Lower-bound line deficit identity: the gap between site
energy and the rational strict lower-bound line is exactly the
deficit profile of the squared displacement, a squared
deviation term plus the exact excess
`61202 = 3 * 75241^2 - 19^8` times the displacement. -/
theorem lower_bound_line_deficit (S0 y : Rat) :
    compF S0 y - lowerBoundLine S0 y
      = deficitProfile ((y - 361) ^ 2)
    ∧ 61202 = 3 * 75241 ^ 2 - 19 ^ 8 := by
  constructor
  · simp [compF, LeanPool.DensityGradient.compF, lowerBoundLine, deficitProfile] <;> grind
  · grind

/-- The stated line is a strict lower bound, not the
envelope and not an optimal bound: the deficit exceeds
`61202 / (4 * 19^8)` at every rational density, so the line
raised by that amount still lies strictly under the site
energy. In the deficit numerator
`(t - 75241)^2 * (t + 150482) + 61202 * t` with `t ≥ 0`,
for `t > 1` the second term exceeds `61202`, and for
`0 ≤ t ≤ 1` the first term is at least
`75240^2 * 150482`. No optimal bound or attainment
behavior for an optimal bound is claimed. -/
theorem lower_bound_line_strict (S0 y : Rat) :
    lowerBoundLine S0 y < compF S0 y
    ∧ 61202 / (4 * 19 ^ 8)
        < deficitProfile ((y - 361) ^ 2)
    ∧ lowerBoundLine S0 y + 61202 / (4 * 19 ^ 8)
        < compF S0 y
    ∧ ∃ raise : Rat, 0 < raise
        ∧ lowerBoundLine S0 y + raise < compF S0 y := by
  have hdef := (lower_bound_line_deficit S0 y).1
  have ht : 0 ≤ (y - 361) ^ 2 := sq_nonneg_gap _
  have hnum : 61202 < ((y - 361) ^ 2 - 75241) ^ 2
        * ((y - 361) ^ 2 + 150482)
      + 61202 * (y - 361) ^ 2 := by
    by_cases h1 : (1 : Rat) < (y - 361) ^ 2
    · have hfirst : 0 ≤ ((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482) :=
        mul_nonneg_gap (sq_nonneg_gap _) (by grind)
      have hsecond : (61202 : Rat)
          < 61202 * (y - 361) ^ 2 := by
        have := Rat.mul_pos (show (0 : Rat) < 61202 by grind)
          (show (0 : Rat) < (y - 361) ^ 2 - 1 by grind)
        grind
      grind
    · have hsq : (75240 : Rat) ^ 2
          ≤ ((y - 361) ^ 2 - 75241) ^ 2 := by
        have hfact : ((y - 361) ^ 2 - 75241) ^ 2
              - 75240 ^ 2
            = (1 - (y - 361) ^ 2)
              * (150481 - (y - 361) ^ 2) := by grind
        have hprod : 0 ≤ (1 - (y - 361) ^ 2)
            * (150481 - (y - 361) ^ 2) :=
          mul_nonneg_gap (by grind) (by grind)
        grind
      have hfirst : (75240 : Rat) ^ 2 * 150482
          ≤ ((y - 361) ^ 2 - 75241) ^ 2
            * ((y - 361) ^ 2 + 150482) := by
        have ha := Rat.mul_le_mul_of_nonneg_right hsq
          (show (0 : Rat) ≤ 150482 by grind)
        have hb := Rat.mul_le_mul_of_nonneg_left
          (show (150482 : Rat)
            ≤ (y - 361) ^ 2 + 150482 by grind)
          (sq_nonneg_gap ((y - 361) ^ 2 - 75241))
        grind
      have hsecond : 0 ≤ 61202 * (y - 361) ^ 2 :=
        mul_nonneg_gap (by grind) ht
      grind
  have hgap : 61202 / (4 * 19 ^ 8)
      < deficitProfile ((y - 361) ^ 2) := by
    unfold deficitProfile
    have hinv : (0 : Rat) < ((4 : Rat) * 19 ^ 8)⁻¹ :=
      Rat.inv_pos.mpr (by grind)
    have hmul := Rat.mul_lt_mul_of_pos_right hnum hinv
    have e1 : (61202 : Rat) * ((4 : Rat) * 19 ^ 8)⁻¹
        = 61202 / (4 * 19 ^ 8) := by grind
    have e2 : (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2)
        * ((4 : Rat) * 19 ^ 8)⁻¹
      = (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8) := by
      grind
    grind
  have hraise : (0 : Rat) < 61202 / (4 * 19 ^ 8) :=
    div_pos_gap (by grind) (by grind)
  refine ⟨by grind, hgap, by grind,
    61202 / (4 * 19 ^ 8), hraise, by grind⟩

/-- Profile difference factorization: the tilted profile
difference factors through the symmetric quadratic form,
so the profile decreases exactly while
`t1^2 + t1 * t2 + t2^2 < 19^8` and increases exactly
while the form exceeds `19^8`. The threshold
`3 * t^2 = 19^8` is where the two regimes meet. -/
theorem profile_difference_factorization (t1 t2 : Rat) :
    tiltProfile t2 - tiltProfile t1
      = (t2 - t1)
        * ((t2 ^ 2 + t2 * t1 + t1 ^ 2) / (4 * 19 ^ 8)
          - 1 / 4)
    ∧ (t1 < t2 → 0 ≤ t1 →
        t2 ^ 2 + t2 * t1 + t1 ^ 2 < 19 ^ 8 →
        tiltProfile t2 < tiltProfile t1)
    ∧ (t1 < t2 → 0 ≤ t1 →
        19 ^ 8 < t2 ^ 2 + t2 * t1 + t1 ^ 2 →
        tiltProfile t1 < tiltProfile t2) := by
  have hid : tiltProfile t2 - tiltProfile t1
      = (t2 - t1)
        * ((t2 ^ 2 + t2 * t1 + t1 ^ 2) / (4 * 19 ^ 8)
          - 1 / 4) := by
    simp [tiltProfile] <;> grind
  refine ⟨hid, ?_, ?_⟩ <;> intro hlt ht1 hform
  · have hneg : (t2 ^ 2 + t2 * t1 + t1 ^ 2)
        / (4 * 19 ^ 8) - 1 / 4 < 0 := by
      have hdiv : (t2 ^ 2 + t2 * t1 + t1 ^ 2)
          / (4 * 19 ^ 8) < 1 / 4 := by
        rw [show (1 : Rat) / 4
          = (19 : Rat) ^ 8 / (4 * 19 ^ 8) by grind]
        have hinv : (0 : Rat) < (4 * (19 : Rat) ^ 8)⁻¹ :=
          Rat.inv_pos.mpr (by grind)
        have e1 : (t2 ^ 2 + t2 * t1 + t1 ^ 2)
            / (4 * 19 ^ 8)
            = (t2 ^ 2 + t2 * t1 + t1 ^ 2)
              * (4 * (19 : Rat) ^ 8)⁻¹ := by grind
        have e2 : (19 : Rat) ^ 8 / (4 * 19 ^ 8)
            = (19 : Rat) ^ 8 * (4 * (19 : Rat) ^ 8)⁻¹ := by grind
        rw [e1, e2]
        exact Rat.mul_lt_mul_of_pos_right hform hinv
      grind
    have hprod : (t2 - t1)
        * ((t2 ^ 2 + t2 * t1 + t1 ^ 2) / (4 * 19 ^ 8)
          - 1 / 4) < 0 := by
      have := Rat.mul_pos (show (0 : Rat) < t2 - t1 by grind)
        (show (0 : Rat) < -((t2 ^ 2 + t2 * t1 + t1 ^ 2)
          / (4 * 19 ^ 8) - 1 / 4) by grind)
      grind
    grind
  · have hpos : (0 : Rat) < (t2 ^ 2 + t2 * t1 + t1 ^ 2)
        / (4 * 19 ^ 8) - 1 / 4 := by
      have hdiv : (1 : Rat) / 4
          < (t2 ^ 2 + t2 * t1 + t1 ^ 2) / (4 * 19 ^ 8) := by
        rw [show (1 : Rat) / 4
          = (19 : Rat) ^ 8 / (4 * 19 ^ 8) by grind]
        have hinv : (0 : Rat) < (4 * (19 : Rat) ^ 8)⁻¹ :=
          Rat.inv_pos.mpr (by grind)
        have e1 : (t2 ^ 2 + t2 * t1 + t1 ^ 2)
            / (4 * 19 ^ 8)
            = (t2 ^ 2 + t2 * t1 + t1 ^ 2)
              * (4 * (19 : Rat) ^ 8)⁻¹ := by grind
        have e2 : (19 : Rat) ^ 8 / (4 * 19 ^ 8)
            = (19 : Rat) ^ 8 * (4 * (19 : Rat) ^ 8)⁻¹ := by grind
        rw [e1, e2]
        exact Rat.mul_lt_mul_of_pos_right hform hinv
      grind
    have hprod : (0 : Rat) < (t2 - t1)
        * ((t2 ^ 2 + t2 * t1 + t1 ^ 2) / (4 * 19 ^ 8)
          - 1 / 4) :=
      Rat.mul_pos (by grind) hpos
    grind
