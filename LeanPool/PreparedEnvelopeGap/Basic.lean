/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential

/-!
# Prepared envelope gap: tilted profile and rational line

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
deficit. Strictness everywhere is the first sign that the
envelope is not attained rationally; the arithmetic module
proves the threshold itself has no rational point.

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

/-- Rational envelope line of slope `-361 / 2`, intercept
from the derived integer `75241`, the upper end of the
squared-displacement window `75240 < t < 75241` around the
coexistence threshold `3 * t^2 = 19^8`. -/
@[expose] def envelopeLine (S0 y : Rat) : Rat :=
  -361 * y / 2 + (S0 ^ 2 + 361 ^ 2) / 4
    - 75241 ^ 3 / (2 * 19 ^ 8)

/-- Exact deficit numerator profile: the gap between site
energy and envelope line is this over `4 * 19^8`. -/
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
  constructor <;> simp [compF, tiltProfile] <;> grind

/-- Envelope line deficit identity: the gap between site
energy and the rational envelope line is exactly the
deficit profile of the squared displacement, a squared
deviation term plus the exact excess
`61202 = 3 * 75241^2 - 19^8` times the displacement. -/
theorem envelope_line_deficit (S0 y : Rat) :
    compF S0 y - envelopeLine S0 y
      = deficitProfile ((y - 361) ^ 2)
    ∧ 61202 = 3 * 75241 ^ 2 - 19 ^ 8 := by
  constructor
  · simp [compF, envelopeLine, deficitProfile] <;> grind
  · grind

/-- The envelope line lies strictly under the site energy
at every rational density: the deficit is positive
everywhere, with no rational contact point. At zero
displacement the squared-deviation term is positive; at
positive displacement the excess term is positive. -/
theorem envelope_line_strict (S0 y : Rat) :
    envelopeLine S0 y < compF S0 y
    ∧ 0 < deficitProfile ((y - 361) ^ 2) := by
  have hdef := (envelope_line_deficit S0 y).1
  have ht : 0 ≤ (y - 361) ^ 2 := sq_nonneg_gap _
  have hnum : 0 < ((y - 361) ^ 2 - 75241) ^ 2
        * ((y - 361) ^ 2 + 150482)
      + 61202 * (y - 361) ^ 2 := by
    by_cases h0 : (y - 361) ^ 2 = 0
    · rw [h0]; grind
    · have hpos : 0 < (y - 361) ^ 2 := by
        generalize (y - 361) ^ 2 = t at ht h0 ⊢
        grind
      have h1 : 0 ≤ ((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482) :=
        mul_nonneg_gap (sq_nonneg_gap _) (by grind)
      have h2 : 0 < 61202 * (y - 361) ^ 2 :=
        Rat.mul_pos (by grind) hpos
      grind
  have hdiv : 0 < deficitProfile ((y - 361) ^ 2) := by
    unfold deficitProfile
    exact div_pos_gap hnum (by grind)
  exact ⟨by grind, hdiv⟩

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
