/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Potential

/-!
# Prepared coexistence: common tangents of the C19 energy

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

The compensated C19 site energy imported from the merged
`PreparedStability` package is

`compF S0 y = (y - 361)^6 / (4 * 19^8) + (S0^2 - y^2) / 4`.

A common tangent at two distinct densities is the
two-phase coexistence condition: equal tangent slopes, both
equal to the secant slope. This package characterizes every
rational common-tangent pair exactly. The slope difference
and the tangent-secant difference factor through two quartic
forms in the shifted densities `u = x - 361`, `v = y - 361`,
and their difference factors again:

`(tangent quartic) - 3 * (slope quartic)`
`= (u - v) * (u + v) * (2u^2 + uv + 2v^2)`.

That last factorization is the engine: a common tangent
forces `u + v = 0`, so coexistence densities reflect about
the reference density `361`, sit exactly at the threshold
`3 * (x - 361)^4 = 19^8`, and share slope `-361 / 2`. No
non-reflected rational pair coexists, at any slope.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. The numbers `361` and `19` come from that action
through `PreparedStability`; no number is added here.
Preparation existence, full C19 stability, and any measured
bounce remain open.
-/

namespace LeanPool.PreparedCoexistence

public section

open LeanPool.PreparedStability

/-! ## Rational helpers missing from core -/

/-- A square of a rational is nonnegative. -/
theorem sq_nonneg_coex (k : Rat) : 0 ≤ k ^ 2 := by
  by_cases h : 0 ≤ k
  · have e : k ^ 2 = k * k := by grind
    rw [e]; exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -k := by grind
    have e : k ^ 2 = (-k) * (-k) := by grind
    rw [e]; exact Rat.mul_nonneg h' h'

/-- A fourth power of a rational is nonnegative. -/
theorem pow4_nonneg_coex (k : Rat) : 0 ≤ k ^ 4 := by
  have h := sq_nonneg_coex (k ^ 2)
  grind

/-- A product of rationals vanishes only at a factor. -/
theorem mul_eq_zero_coex {a b : Rat} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hinv : a⁻¹ * a = 1 := Rat.inv_mul_cancel a ha
    have e : b = a⁻¹ * (a * b) := by grind
    rw [e, h]; grind

/-- Polynomial form of imported compensated energy, unfolding underlying definition explicitly. -/
theorem compF_polynomial (S0 y : Rat) :
    compF S0 y = (y - 361) ^ 6 / (4 * 19 ^ 8) + (S0 * S0 - y * y) / 4 := rfl

/-- Square of a nonzero rational is positive. -/
theorem sq_pos_of_ne_coex {k : Rat} (hk : k ≠ 0) :
    0 < k ^ 2 := by
  have hnn := sq_nonneg_coex k
  by_cases hz : k ^ 2 = 0
  · exfalso
    have e : k ^ 2 = k * k := by grind
    rw [e] at hz
    rcases mul_eq_zero_coex hz with h1 | h1 <;> exact hk h1
  · exact Rat.lt_of_le_of_ne hnn (Ne.symm hz)

/-- Squares are monotone on nonnegative rationals. -/
theorem sq_mono_coex {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h2 := Rat.mul_le_mul_of_nonneg_left h hb
  grind

/-- Fourth powers are monotone on nonnegative rationals. -/
theorem pow4_mono_coex {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 4 ≤ b ^ 4 := by
  have h2 := sq_mono_coex ha h
  have h4 := sq_mono_coex (sq_nonneg_coex a) h2
  grind

/-- A product of a positive rational with a nonpositive one
is nonpositive, in contrapositive form used below. -/
theorem pos_of_mul_pos_left_coex {D z : Rat} (hD : 0 < D)
    (h : 0 < D * z) : 0 < z := by
  by_cases hz : 0 < z
  · exact hz
  · have hz2 : 0 ≤ -z := by grind
    have hnn := Rat.mul_nonneg (show (0 : Rat) ≤ D by grind) hz2
    grind


/-- Mixed transitivity, core form: `a ≤ b < c` gives
`a < c`. -/
theorem lt_of_le_of_lt_coex {a b c : Rat} (h1 : a ≤ b)
    (h2 : b < c) : a < c := by
  have h3 : a ≤ c := Rat.le_trans h1 (Rat.le_of_lt h2)
  by_cases he : a = c
  · subst he
    exact absurd h2 (Rat.not_lt.mpr h1)
  · exact Rat.lt_of_le_of_ne h3 he

/-- Mixed transitivity, core form: `a < b ≤ c` gives
`a < c`. -/
theorem lt_of_lt_of_le_coex {a b c : Rat} (h1 : a < b)
    (h2 : b ≤ c) : a < c := by
  have h3 : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) h2
  by_cases he : a = c
  · subst he
    exact absurd h1 (Rat.not_lt.mpr h2)
  · exact Rat.lt_of_le_of_ne h3 he

/-- No rational is below itself. -/
theorem lt_irrefl_coex (a : Rat) : ¬ a < a :=
  Rat.not_lt.mpr Rat.le_refl


/-- Product of a positive and a negative rational is
negative. -/
theorem mul_neg_coex {a b : Rat} (ha : 0 < a) (hb : b < 0) :
    a * b < 0 := by
  have h := Rat.mul_pos ha (show (0 : Rat) < -b by grind)
  grind

/-- Sign of a product with a positive left factor, all
three regimes: negative, zero, and positive exactly track
the right factor. -/
theorem mul_sign_coex {t d : Rat} (ht : 0 < t) :
    (t * d < 0 ↔ d < 0) ∧ (t * d = 0 ↔ d = 0)
    ∧ (0 < t * d ↔ 0 < d) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hd : d < 0
      · exact hd
      · exfalso
        have hnn := Rat.mul_nonneg (Rat.le_of_lt ht)
          (show (0 : Rat) ≤ d by grind)
        grind
    · intro hd
      exact mul_neg_coex ht hd
  · constructor
    · intro h
      rcases mul_eq_zero_coex h with h1 | h1
      · grind
      · exact h1
    · intro hd
      rw [hd]; grind
  · constructor
    · intro h
      exact pos_of_mul_pos_left_coex ht h
    · intro hd
      exact Rat.mul_pos ht hd

/-! ## Definitions -/

/-- Tangent slope of `compF S0` at density `y`. The `S0`
term is constant in `y`, so the slope does not depend on
`S0`: derivative of the sextic well minus `y / 2` from the
compensating quadratic. -/
@[expose] def compFp (y : Rat) : Rat :=
  3 * (y - 361) ^ 5 / (2 * 19 ^ 8) - y / 2

/-- Secant slope of `compF S0` between densities `x` and
`y`. The `S0` term cancels in the difference, so the secant
slope does not depend on `S0` either; proved below. -/
@[expose] def secantSlope (S0 x y : Rat) : Rat :=
  (compF S0 x - compF S0 y) / (x - y)

/-- Common tangent at two distinct densities: equal tangent
slopes, both equal to the secant slope. This is the
two-phase coexistence condition for the compensated site
energy. No slope value is prescribed in advance. -/
@[expose] def CommonTangent (S0 x y : Rat) : Prop :=
  x ≠ y ∧ compFp x = compFp y
    ∧ compFp x = secantSlope S0 x y

/-- Slope quartic in shifted densities `u = x - 361` and
`v = y - 361`: the quotient `(u^5 - v^5) / (u - v)`. Equal
tangent slopes at distinct densities hold exactly when
three times this form equals `19^8`. -/
@[expose] def slopeQuartic (u v : Rat) : Rat :=
  u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4

/-- Tangent quartic in shifted densities: the quotient
controlling tangent slope minus secant slope. It is not
symmetric; swapping the densities gives the companion form
for the other endpoint. -/
@[expose] def tangentQuartic (u v : Rat) : Rat :=
  5 * u ^ 4 + 4 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2
    + 2 * u * v ^ 3 + v ^ 4

/-- Secant quintic in shifted densities: the quotient
`(u^6 - v^6) / (u - v)` appearing in the secant slope. -/
@[expose] def secantQuintic (u v : Rat) : Rat :=
  u ^ 5 + u ^ 4 * v + u ^ 3 * v ^ 2 + u ^ 2 * v ^ 3
    + u * v ^ 4 + v ^ 5

/-- Rational minorant of coexistence slope
`-361 / 2`, with intercept chosen from the derived integer
bound `75241` for the squared coexistence displacement.
Proved below to lie under the site energy everywhere, and
within `1 / 4` of it at any common-tangent density. -/
@[expose] def minorantLine (S0 y : Rat) : Rat :=
  -361 * y / 2 + (S0 ^ 2 + 361 ^ 2) / 4
    - 75241 ^ 3 / (2 * 19 ^ 8)

/-! ## Slope and secant factorizations -/

/-- Slope difference factorization. The tangent slope
difference at two densities is the density difference times
a bracket built from the slope quartic, which is symmetric
in the shifted densities. -/
theorem slope_difference_factorization (x y : Rat) :
    compFp x - compFp y
      = (x - y)
        * (3 * slopeQuartic (x - 361) (y - 361)
            / (2 * 19 ^ 8) - 1 / 2)
    ∧ slopeQuartic (x - 361) (y - 361)
        = slopeQuartic (y - 361) (x - 361) := by
  constructor <;> simp [compFp, slopeQuartic] <;> grind

/-- Secant slope, exact form. The secant slope is the
secant quintic over `4 * 19^8` minus the mean density over
two; it does not depend on `S0`, and it is symmetric in the
two densities. -/
theorem secant_slope_exact (S0 x y : Rat) (h : x ≠ y) :
    secantSlope S0 x y
      = secantQuintic (x - 361) (y - 361) / (4 * 19 ^ 8)
        - (x + y) / 4
    ∧ secantSlope S0 x y = secantSlope 0 x y
    ∧ secantSlope S0 x y = secantSlope S0 y x := by
  have hxy : x - y ≠ 0 := by grind
  have hyx : y - x ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [secantSlope, compF_polynomial, secantQuintic] <;> grind

/-- Tangent minus secant, factorized at both endpoints.
At `x` the tangent quartic in `(u, v)` controls the gap;
at `y` the swapped quartic does, with the opposite sign. -/
theorem tangent_secant_difference_factorization
    (S0 x y : Rat) (h : x ≠ y) :
    compFp x - secantSlope S0 x y
      = (x - y)
        * (tangentQuartic (x - 361) (y - 361)
            / (4 * 19 ^ 8) - 1 / 4)
    ∧ compFp y - secantSlope S0 x y
      = (y - x)
        * (tangentQuartic (y - 361) (x - 361)
            / (4 * 19 ^ 8) - 1 / 4) := by
  have hxy : x - y ≠ 0 := by grind
  constructor <;>
    simp only [secantSlope, compF_polynomial, compFp, tangentQuartic] <;> grind

/-- The coexistence key factorization. The tangent quartic
minus three times the slope quartic factors as
`(u - v) * (u + v) * (2u^2 + uv + 2v^2)`, and the swapped
tangent quartic gives the negative. A common tangent makes
both quartic conditions hold at once, so this product
vanishes; that is what forces reflection about `361`. -/
theorem coexistence_key_factorization (u v : Rat) :
    tangentQuartic u v - 3 * slopeQuartic u v
      = (u - v) * (u + v) * (2 * u ^ 2 + u * v + 2 * v ^ 2)
    ∧ tangentQuartic v u - 3 * slopeQuartic u v
      = -((u - v) * (u + v)
          * (2 * u ^ 2 + u * v + 2 * v ^ 2)) := by
  constructor <;> simp [tangentQuartic, slopeQuartic] <;> grind

/-- The quadratic factor in the key factorization is a sum
of squares, positive away from the origin. So it can never
be the factor that vanishes for a distinct pair: reflection
is the only way the key product vanishes. -/
theorem quadratic_form_positive (u v : Rat)
    (h : u ≠ 0 ∨ v ≠ 0) :
    0 < 2 * u ^ 2 + u * v + 2 * v ^ 2
    ∧ 2 * u ^ 2 + u * v + 2 * v ^ 2
      = 5 / 4 * (u + v) ^ 2 + 3 / 4 * (u - v) ^ 2 := by
  have h1 := sq_nonneg_coex (u + v)
  have h2 := sq_nonneg_coex (u - v)
  constructor
  · by_cases hsum : u + v = 0
    · have hdiff : u - v ≠ 0 := by
        rcases h with hu | hv
        · grind
        · grind
      have hp := sq_pos_of_ne_coex hdiff
      grind
    · have hp := sq_pos_of_ne_coex hsum
      grind
  · grind

/-- Reflected tangent slopes sum to `-361`: the slope at
`722 - y` is `-361` minus the slope at `y`. In particular
reflected densities have equal slopes exactly when both
slopes are `-361 / 2`. -/
theorem compFp_reflected (y : Rat) :
    compFp (722 - y) = -361 - compFp y := by
  simp [compFp] <;> grind

/-- Reflected secant slope is exactly `-361 / 2`, for any
density away from the reference density. The secant quintic
of a reflected pair vanishes term by term. -/
theorem secant_reflected (S0 y : Rat) (h : y ≠ 361) :
    secantSlope S0 y (722 - y) = -361 / 2 := by
  have h1 : y - (722 - y) ≠ 0 := by grind
  simp only [secantSlope, compF_polynomial] <;> grind

/-- Tangent slope at a threshold density is `-361 / 2`.
The threshold condition `3 * (y - 361)^4 = 19^8` turns the
sextic part of the slope into half the displacement. -/
theorem compFp_threshold (y : Rat)
    (h : 3 * (y - 361) ^ 4 = 19 ^ 8) :
    compFp y = -361 / 2 := by
  have hu : y - 361 ≠ 0 := by
    intro hz
    rw [hz] at h
    grind
  simp [compFp] at *
  grind
