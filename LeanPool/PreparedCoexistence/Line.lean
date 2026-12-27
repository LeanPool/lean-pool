/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Windows

/-!
# Prepared coexistence: the coexistence slope line

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Coexistence happens at slope `-361 / 2` only. Tilting the
site energy by that slope collapses it to a one-variable
profile in the squared displacement `t = (y - 361)^2`:
`compF S0 y + 361 * y / 2` equals a constant plus
`t^3 / (4 * 19^8) - t / 4`. That cubic in `t` has an exact
sum-of-squares deficit identity around the derived integer
`75241`, the upper end of the squared-displacement window,
so the rational line `minorantLine` of slope `-361 / 2` lies
under the site energy at every density. At a common-tangent
density the gap is positive but below `1 / 4`: the rational
line is near-sharp exactly where coexistence sits, with the
gap controlled by the squared-displacement window
`75240 < t < 75241`. The equal mixture of a coexistence
pair beats the uniform reference profile by exactly
`(x - 361)^2 / 6`.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. Preparation existence, full C19 stability, and
any measured bounce remain open.
-/

namespace LeanPool.PreparedCoexistence

public section

open LeanPool.PreparedStability

/-! ## Tilted profile -/

/-- Slope-line identity. Tilting by the coexistence slope
collapses the site energy to a constant plus a cubic in the
squared displacement. The `S0` dependence is the constant
shift `S0^2 / 4` only. -/
theorem minorant_identity (S0 y : Rat) :
    compF S0 y + 361 * y / 2
      = (S0 ^ 2 + 361 ^ 2) / 4
        + (y - 361) ^ 6 / (4 * 19 ^ 8) - (y - 361) ^ 2 / 4
    ∧ compF S0 y = compF 0 y + S0 ^ 2 / 4 := by
  constructor <;> simp only [compF_polynomial] <;> grind

/-- Deficit identity for the rational minorant. The
gap between site energy and `minorantLine` is a sum of
nonnegative terms over `4 * 19^8`: a squared deviation of
the squared displacement from `75241`, plus the exact
excess `61202 = 3 * 75241^2 - 19^8` times the squared
displacement. -/
theorem minorant_line_deficit (S0 y : Rat) :
    compF S0 y - minorantLine S0 y
      = (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8) := by
  simp only [compF_polynomial]; simp [minorantLine] <;> grind

/-! ## Global lower bound -/

/-- Global lower bound: the rational line of coexistence
slope `-361 / 2` lies under the site energy at every
density, with the exact deficit identity above. This is a
minorant for the whole energy, not only at a
coexistence point. -/
theorem minorant_global_lower_bound (S0 y : Rat) :
    minorantLine S0 y ≤ compF S0 y
    ∧ compF S0 y - minorantLine S0 y
      = (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8) := by
  have hdef := minorant_line_deficit S0 y
  refine ⟨?_, hdef⟩
  have ht : 0 ≤ (y - 361) ^ 2 := sq_nonneg_coex _
  have hsq := sq_nonneg_coex ((y - 361) ^ 2 - 75241)
  have hprod := Rat.mul_nonneg hsq
    (show (0 : Rat) ≤ (y - 361) ^ 2 + 150482 by grind)
  have hterm : 0 ≤ 61202 * (y - 361) ^ 2 :=
    Rat.mul_nonneg (by grind) ht
  have hnum : 0 ≤ ((y - 361) ^ 2 - 75241) ^ 2
      * ((y - 361) ^ 2 + 150482)
      + 61202 * (y - 361) ^ 2 := by grind
  have hdiv : 0 ≤ (((y - 361) ^ 2 - 75241) ^ 2
        * ((y - 361) ^ 2 + 150482)
      + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8) := by
    have hinv : 0 ≤ (4 * (19 : Rat) ^ 8)⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
    have e : (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8)
        = (((y - 361) ^ 2 - 75241) ^ 2
            * ((y - 361) ^ 2 + 150482)
          + 61202 * (y - 361) ^ 2)
          * (4 * (19 : Rat) ^ 8)⁻¹ := by grind
    rw [e]
    exact Rat.mul_nonneg hnum hinv
  grind

/-- Gap at a threshold density, exact form: the deficit of
the rational line is `75241^3 / (2 * 19^8)` minus one sixth
of the squared displacement. -/
theorem minorant_line_gap_threshold (S0 y : Rat)
    (h : 3 * (y - 361) ^ 4 = 19 ^ 8) :
    compF S0 y - minorantLine S0 y
      = 75241 ^ 3 / (2 * 19 ^ 8) - (y - 361) ^ 2 / 6 := by
  have hid := (minorant_identity S0 y).1
  simp [minorantLine] at *
  grind

/-! ## Near-sharp at coexistence -/

/-- Near-sharp at coexistence. At both densities of a
common-tangent pair, the rational minorant is
strictly below the site energy but within `1 / 4` of it.
The gap is controlled exactly by the squared-displacement
window `75240 < t < 75241`. -/
theorem minorant_near_sharp_at_coexistence (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    0 < compF S0 x - minorantLine S0 x
    ∧ compF S0 x - minorantLine S0 x < 1 / 4
    ∧ 0 < compF S0 y - minorantLine S0 y
    ∧ compF S0 y - minorantLine S0 y < 1 / 4 := by
  have hth := common_tangent_threshold S0 x y h
  have hsq := coexistence_square_bounds S0 x y h
  have hgapx := minorant_line_gap_threshold S0 x hth.1
  have hgapy := minorant_line_gap_threshold S0 y hth.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## Mixture beats uniform -/

/-- Reflected-pair average, general form: the mean site
energy of a reflected pair is the uniform reference energy
plus the tilted cubic profile in the squared displacement. -/
theorem reflected_average_exact (S0 x : Rat) :
    (compF S0 x + compF S0 (722 - x)) / 2
      = compF S0 361
        + (x - 361) ^ 6 / (4 * 19 ^ 8) - (x - 361) ^ 2 / 4 := by
  simp only [compF_polynomial] <;> grind

/-- Mixture beats uniform, exact amount. The equal mixture
of a coexistence pair has mean site energy below the
uniform reference profile by exactly `(x - 361)^2 / 6`,
which the squared-displacement window pins between
`75240 / 6` and `75241 / 6`. Phase separation at the
reference mean is not marginal; it wins by a pinned
amount. -/
theorem mixture_beats_uniform_exact (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    (compF S0 x + compF S0 y) / 2
      = compF S0 361 - (x - 361) ^ 2 / 6
    ∧ (compF S0 x + compF S0 y) / 2 < compF S0 361
    ∧ 75240 / 6
        < compF S0 361 - (compF S0 x + compF S0 y) / 2
    ∧ compF S0 361 - (compF S0 x + compF S0 y) / 2
        < 75241 / 6 := by
  have hsum := (common_tangent_reflected S0 x y h).1
  have hth := (common_tangent_threshold S0 x y h).1
  have hsq := coexistence_square_bounds S0 x y h
  have hy : y = 722 - x := by grind
  have havg := reflected_average_exact S0 x
  have havg_eq : (compF S0 x + compF S0 (722 - x)) / 2
      = compF S0 361 - (x - 361) ^ 2 / 6 := by grind
  have hlow : 75240 / 6 < (x - 361) ^ 2 / 6 := by
    have := hsq.1
    grind
  have hhigh : (x - 361) ^ 2 / 6 < 75241 / 6 := by
    have := hsq.2.1
    grind
  rw [hy]
  refine ⟨havg_eq, ?_, ?_, ?_⟩ <;> grind

/-! ## Intercept and mixture segment -/

/-- Tilted value at coexistence: both densities have the
same tilted energy `(S0^2 + 361^2) / 4 - (x - 361)^2 / 6`,
pinned between the window bounds. The common tangent line
is therefore `y ↦ -361 * y / 2 + intercept` with that
intercept, whether or not a rational pair attains it. -/
theorem coexist_intercept_bounds (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    compF S0 x + 361 * x / 2
      = (S0 ^ 2 + 361 ^ 2) / 4 - (x - 361) ^ 2 / 6
    ∧ compF S0 y + 361 * y / 2
      = (S0 ^ 2 + 361 ^ 2) / 4 - (x - 361) ^ 2 / 6
    ∧ (S0 ^ 2 + 361 ^ 2) / 4 - 75241 / 6
        < compF S0 x + 361 * x / 2
    ∧ compF S0 x + 361 * x / 2
        < (S0 ^ 2 + 361 ^ 2) / 4 - 75240 / 6 := by
  have hth := common_tangent_threshold S0 x y h
  have hsq := coexistence_square_bounds S0 x y h
  have hidx := (minorant_identity S0 x).1
  have hidy := (minorant_identity S0 y).1
  have htsq : (y - 361) ^ 2 = (x - 361) ^ 2 := by
    have hsum := (common_tangent_reflected S0 x y h).1
    grind
  have heqx : compF S0 x + 361 * x / 2
      = (S0 ^ 2 + 361 ^ 2) / 4 - (x - 361) ^ 2 / 6 := by grind
  have heqy : compF S0 y + 361 * y / 2
      = (S0 ^ 2 + 361 ^ 2) / 4 - (x - 361) ^ 2 / 6 := by grind
  have hlow : 75240 / 6 < (x - 361) ^ 2 / 6 := by
    have := hsq.1
    grind
  have hhigh : (x - 361) ^ 2 / 6 < 75241 / 6 := by
    have := hsq.2.1
    grind
  refine ⟨heqx, heqy, ?_, ?_⟩ <;> grind

/-- Mixture segment: every convex combination of a
coexistence pair has mean site energy exactly on the
common tangent line at the combined mean density. This is
the flat segment of the convex envelope between the two
coexistence densities, stated without assuming the
combination weights are attained by a finite chain. -/
theorem mixture_line_segment (S0 x y a b : Rat)
    (h : CommonTangent S0 x y) (hab : a + b = 1) :
    a * compF S0 x + b * compF S0 y
      = -361 * (a * x + b * y) / 2
        + (S0 ^ 2 + 361 ^ 2) / 4 - (x - 361) ^ 2 / 6 := by
  have hbound := coexist_intercept_bounds S0 x y h
  grind

/-- The rational minorant sits strictly below the
exact coexistence intercept, by less than `1 / 4`: the
intercept gap is the same near-sharp gap as at the
densities themselves. -/
theorem minorant_line_intercept_gap (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    0 < ((S0 ^ 2 + 361 ^ 2) / 4 - (x - 361) ^ 2 / 6)
        - ((S0 ^ 2 + 361 ^ 2) / 4
            - 75241 ^ 3 / (2 * 19 ^ 8))
    ∧ ((S0 ^ 2 + 361 ^ 2) / 4 - (x - 361) ^ 2 / 6)
        - ((S0 ^ 2 + 361 ^ 2) / 4
            - 75241 ^ 3 / (2 * 19 ^ 8)) < 1 / 4 := by
  have hsq := coexistence_square_bounds S0 x y h
  constructor <;> grind

/-- Strict affine minorant: gap is positive everywhere, so
minorant touches nowhere and is not supporting line or envelope. -/
theorem minorant_strict_gap (S0 y : Rat) :
    0 < compF S0 y - minorantLine S0 y
    ∧ compF S0 y - minorantLine S0 y
      = (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8) := by
  have hdef := minorant_line_deficit S0 y
  refine ⟨?_, hdef⟩
  rw [hdef]
  by_cases hy : y = 361
  · rw [hy]; grind
  · have ht : 0 < (y - 361) ^ 2 :=
      sq_pos_of_ne_coex (by grind)
    have hsq := sq_nonneg_coex ((y - 361) ^ 2 - 75241)
    have hprod := Rat.mul_nonneg hsq
      (show (0 : Rat) ≤ (y - 361) ^ 2 + 150482 by grind)
    have hterm : 0 < 61202 * (y - 361) ^ 2 :=
      Rat.mul_pos (by grind) ht
    have hnum : 0 < ((y - 361) ^ 2 - 75241) ^ 2
        * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2 := by grind
    have hinv : 0 < (4 * (19 : Rat) ^ 8)⁻¹ :=
      Rat.inv_pos.mpr (by grind)
    have e : (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8)
        = (((y - 361) ^ 2 - 75241) ^ 2
            * ((y - 361) ^ 2 + 150482)
          + 61202 * (y - 361) ^ 2)
          * (4 * (19 : Rat) ^ 8)⁻¹ := by grind
    rw [e]
    exact Rat.mul_pos hnum hinv

theorem minorant_global_strict (S0 y : Rat) :
    minorantLine S0 y < compF S0 y
    ∧ compF S0 y - minorantLine S0 y
      = (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8) := by
  have h := minorant_strict_gap S0 y
  exact ⟨by grind, h.2⟩

/-- Minorant gap at integer pair 87, 635 is positive below 1/4. -/
theorem minorant_gap_integer_pair (S0 : Rat) :
    0 < compF S0 87 - minorantLine S0 87
    ∧ compF S0 87 - minorantLine S0 87 < 1 / 4
    ∧ 0 < compF S0 635 - minorantLine S0 635
    ∧ compF S0 635 - minorantLine S0 635 < 1 / 4 := by
  have h87 := (minorant_strict_gap S0 87).2
  have h635 := (minorant_strict_gap S0 635).2
  refine ⟨(minorant_strict_gap S0 87).1, ?_,
    (minorant_strict_gap S0 635).1, ?_⟩ <;> grind
