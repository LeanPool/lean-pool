/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Basic

/-!
# Prepared coexistence: characterization of common tangents

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Equal tangent slopes at distinct densities and tangent
slope equal to secant slope are each one quartic condition
in the shifted densities. A common tangent imposes both.
Subtracting three times the slope condition from the tangent
condition gives the key product
`(u - v) * (u + v) * (2u^2 + uv + 2v^2) = 0`. The first
factor is nonzero by distinctness and the quadratic factor
is positive away from the origin, so `u + v = 0`: the pair
reflects about `361`. Reflection collapses both quartic
conditions to the single threshold
`3 * (x - 361)^4 = 19^8`, and the common slope is forced to
`-361 / 2`. The converse identifies exactly the equation a
common tangent would require. The rational obstruction in
`Windows` shows that equation has no solution over `Rat`.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. Preparation existence, full C19 stability, and
any measured bounce remain open.
-/

namespace LeanPool.PreparedCoexistence

public section

open LeanPool.PreparedStability

/-! ## The two quartic conditions -/

/-- Equal tangent slopes at distinct densities hold exactly
when three times the slope quartic equals `19^8`. -/
theorem equal_slopes_iff (x y : Rat) (h : x ≠ y) :
    compFp x = compFp y
      ↔ 3 * slopeQuartic (x - 361) (y - 361) = 19 ^ 8 := by
  have hfact := (slope_difference_factorization x y).1
  constructor
  · intro hslope
    have hprod : (x - y)
        * (3 * slopeQuartic (x - 361) (y - 361)
            / (2 * 19 ^ 8) - 1 / 2) = 0 := by
      rw [← hfact]; grind
    rcases mul_eq_zero_coex hprod with h1 | h1
    · exact absurd (by grind : x = y) h
    · grind
  · intro hquartic
    have hbracket : 3 * slopeQuartic (x - 361) (y - 361)
        / (2 * 19 ^ 8) - 1 / 2 = 0 := by grind
    rw [hbracket] at hfact
    grind

/-- Tangent slope at `x` equals the secant slope exactly
when the tangent quartic in the shifted densities equals
`19^8`. -/
theorem tangent_eq_secant_iff (S0 x y : Rat) (h : x ≠ y) :
    compFp x = secantSlope S0 x y
      ↔ tangentQuartic (x - 361) (y - 361) = 19 ^ 8 := by
  have hfact :=
    (tangent_secant_difference_factorization S0 x y h).1
  constructor
  · intro htangent
    have hprod : (x - y)
        * (tangentQuartic (x - 361) (y - 361)
            / (4 * 19 ^ 8) - 1 / 4) = 0 := by
      rw [← hfact]; grind
    rcases mul_eq_zero_coex hprod with h1 | h1
    · exact absurd (by grind : x = y) h
    · grind
  · intro hquartic
    have hbracket : tangentQuartic (x - 361) (y - 361)
        / (4 * 19 ^ 8) - 1 / 4 = 0 := by grind
    rw [hbracket] at hfact
    grind

/-! ## Reflection is forced -/

/-- A common tangent pair reflects about the reference
density: `x + y = 722`. This is the headline obstruction:
no non-reflected rational pair of densities has a common
tangent, whatever slope is proposed. -/
theorem common_tangent_reflected (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    x + y = 722 ∧ (x - 361) + (y - 361) = 0 := by
  obtain ⟨hxy, hslopes, htangent⟩ := h
  have hslope := (equal_slopes_iff x y hxy).mp hslopes
  have htang := (tangent_eq_secant_iff S0 x y hxy).mp htangent
  have hkey := (coexistence_key_factorization
    (x - 361) (y - 361)).1
  have hprod : ((x - 361) - (y - 361))
      * ((x - 361) + (y - 361))
      * (2 * (x - 361) ^ 2 + (x - 361) * (y - 361)
          + 2 * (y - 361) ^ 2) = 0 := by
    rw [← hkey]; grind
  rcases mul_eq_zero_coex hprod with h1 | hquad
  · rcases mul_eq_zero_coex h1 with hdiff | hsum
    · exact absurd (by grind : x = y) hxy
    · constructor <;> grind
  · exfalso
    have hne : (x - 361) ≠ 0 ∨ (y - 361) ≠ 0 := by
      by_cases hx : x - 361 = 0
      · right; grind
      · left; exact hx
    have hpos := (quadratic_form_positive
      (x - 361) (y - 361) hne).1
    grind

/-- A common tangent pair sits exactly at the coexistence
threshold at both densities:
`3 * (x - 361)^4 = 19^8` and the same for `y`. Reflection
collapses the slope quartic to a single fourth power. -/
theorem common_tangent_threshold (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    3 * (x - 361) ^ 4 = 19 ^ 8
    ∧ 3 * (y - 361) ^ 4 = 19 ^ 8 := by
  have hcommon := h
  obtain ⟨hxy, hslopes, -⟩ := h
  have hsum := (common_tangent_reflected S0 x y hcommon).2
  have hslope := (equal_slopes_iff x y hxy).mp hslopes
  have hquartic : slopeQuartic (x - 361) (y - 361)
      = (x - 361) ^ 4 := by
    simp [slopeQuartic]; grind
  constructor
  · rw [hquartic] at hslope; exact hslope
  · have hquartic' : slopeQuartic (x - 361) (y - 361)
        = (y - 361) ^ 4 := by
      simp [slopeQuartic]; grind
    rw [hquartic'] at hslope; exact hslope

/-- The common slope value is forced: both tangent slopes
and the secant slope equal `-361 / 2`. Coexistence in this
energy happens at one slope only. -/
theorem common_tangent_slope_value (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    compFp x = -361 / 2 ∧ compFp y = -361 / 2
    ∧ secantSlope S0 x y = -361 / 2 := by
  have hcommon := h
  obtain ⟨-, hslopes, htangent⟩ := h
  have hth := (common_tangent_threshold S0 x y hcommon).1
  have hx := compFp_threshold x hth
  refine ⟨hx, ?_, ?_⟩ <;> grind

/-! ## Converse and full characterization -/

/-- Converse: a reflected pair at threshold is a common
tangent. The reflected secant slope is `-361 / 2`, the
threshold tangent slope is `-361 / 2`, and reflected slopes
sum to `-361`, so all three slopes agree. -/
theorem reflected_threshold_is_common (S0 x : Rat)
    (hx : x ≠ 361)
    (hth : 3 * (x - 361) ^ 4 = 19 ^ 8) :
    CommonTangent S0 x (722 - x) := by
  have hslope := compFp_threshold x hth
  have hrefl := compFp_reflected x
  have hsec := secant_reflected S0 x hx
  refine ⟨by grind, by grind, by grind⟩

/-- Full characterization of rational common tangents at
distinct densities: common tangent if and only if the pair
reflects about `361` and sits at the threshold
`3 * (x - 361)^4 = 19^8`. Rational attainment of the
threshold itself is not claimed either way; the
characterization is exact whether or not a rational pair
attains it, and the density windows proved next confine
any attaining pair strictly between consecutive integers. -/
theorem common_tangent_iff (S0 x y : Rat) (h : x ≠ y) :
    CommonTangent S0 x y
      ↔ x + y = 722 ∧ 3 * (x - 361) ^ 4 = 19 ^ 8 := by
  constructor
  · intro hcommon
    exact ⟨(common_tangent_reflected S0 x y hcommon).1,
      (common_tangent_threshold S0 x y hcommon).1⟩
  · intro ⟨hsum, hth⟩
    have hx : x ≠ 361 := by grind
    have hy : y = 722 - x := by grind
    rw [hy]
    exact reflected_threshold_is_common S0 x hx hth

/-- No common tangent touches the reference density: a
pair with one density equal to `361` never coexists. The
threshold at `361` would read `0 = 19^8`. -/
theorem no_common_tangent_at_reference (S0 y : Rat) :
    ¬ CommonTangent S0 361 y
    ∧ ¬ CommonTangent S0 y 361 := by
  constructor
  · intro h
    have hth := (common_tangent_threshold S0 361 y h).1
    grind
  · intro h
    have hth := (common_tangent_threshold S0 y 361 h).2
    grind

/-- A common tangent pair is determined by either member:
the partner is the reflection, and swapping the pair is
again a common tangent. -/
theorem common_tangent_partner_unique (S0 x y z : Rat)
    (h1 : CommonTangent S0 x y)
    (h2 : CommonTangent S0 x z) :
    y = z ∧ CommonTangent S0 y x := by
  have hsum1 := (common_tangent_reflected S0 x y h1).1
  have hsum2 := (common_tangent_reflected S0 x z h2).1
  obtain ⟨hxy, hslopes, htangent⟩ := h1
  have hsec := (secant_slope_exact S0 x y hxy).2.2
  refine ⟨by grind, by grind, by grind, by grind⟩
