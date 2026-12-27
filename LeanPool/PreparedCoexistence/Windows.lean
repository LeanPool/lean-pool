/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Characterization

import Mathlib.Data.Nat.Factorization.Defs

/-!
# Prepared coexistence: density windows

The threshold comparisons use exact rational arithmetic.

The threshold equation `3 * (x - 361)^4 = 19^8` implies
`274 < |x - 361| < 275` and `75240 < (x - 361)^2 < 75241`.
These bounds describe what a hypothetical solution would
satisfy. The exponent of 3 in the prime factorization excludes every rational
solution, so the window sign changes give a nonattainment result.

These are derived integer bounds, proved by exact rational
arithmetic. No number is added: `361` and `19` come from
Greg D. Partin's published C19 action through
`PreparedStability`, credited distinctly; he is not a
coauthor and no C19Core theorem is imported. Preparation
existence, full C19 stability, and any measured bounce
remain open.
-/

namespace LeanPool.PreparedCoexistence

public section

open LeanPool.PreparedStability

/-! ## Integer sandwiches -/

/-- Integer sandwich for the threshold displacement:
`3 * 274^4 < 19^8 < 3 * 275^4`, exact arithmetic. -/
theorem threshold_integer_sandwich :
    3 * (274 : Rat) ^ 4 < 19 ^ 8
    ∧ 19 ^ 8 < 3 * (275 : Rat) ^ 4 := by
  constructor <;> grind

/-- Integer sandwich for the squared displacement:
`3 * 75240^2 < 19^8 < 3 * 75241^2`, exact arithmetic. The
upper integer `75241` is the one used in the rational
minorant `minorantLine`. -/
theorem square_integer_sandwich :
    3 * (75240 : Rat) ^ 2 < 19 ^ 8
    ∧ 19 ^ 8 < 3 * (75241 : Rat) ^ 2 := by
  constructor <;> grind

/-- Threshold displacement exceeds `274` in absolute value,
stated by sign cases: the displacement is above `274` or
below `-274`. -/
theorem threshold_displacement_gt (x : Rat)
    (h : 3 * (x - 361) ^ 4 = 19 ^ 8) :
    274 < x - 361 ∨ x - 361 < -274 := by
  by_cases hsign : 0 ≤ x - 361
  · left
    by_cases hle : x - 361 ≤ 274
    · exfalso
      have hmono := pow4_mono_coex hsign hle
      have hsand := threshold_integer_sandwich.1
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 3 * (x - 361) ^ 4 < 19 ^ 8 := by
        have hchain := lt_of_le_of_lt_coex h3 hsand
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind
  · right
    by_cases hle : -274 ≤ x - 361
    · exfalso
      have hmono := pow4_mono_coex
        (show (0 : Rat) ≤ -(x - 361) by grind)
        (show -(x - 361) ≤ 274 by grind)
      have hsand := threshold_integer_sandwich.1
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 3 * (x - 361) ^ 4 < 19 ^ 8 := by
        have hchain := lt_of_le_of_lt_coex h3 hsand
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind

/-- Threshold displacement is below `275` in absolute
value, stated by sign cases. -/
theorem threshold_displacement_lt (x : Rat)
    (h : 3 * (x - 361) ^ 4 = 19 ^ 8) :
    x - 361 < 275 ∧ -275 < x - 361 := by
  constructor
  · by_cases hle : 275 ≤ x - 361
    · exfalso
      have hmono := pow4_mono_coex
        (show (0 : Rat) ≤ 275 by grind) hle
      have hsand := threshold_integer_sandwich.2
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 19 ^ 8 < 3 * (x - 361) ^ 4 := by
        have hchain := lt_of_lt_of_le_coex hsand h3
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind
  · by_cases hle : x - 361 ≤ -275
    · exfalso
      have hmono := pow4_mono_coex
        (show (0 : Rat) ≤ 275 by grind)
        (show (275 : Rat) ≤ -(x - 361) by grind)
      have hsand := threshold_integer_sandwich.2
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 19 ^ 8 < 3 * (x - 361) ^ 4 := by
        have hchain := lt_of_lt_of_le_coex hsand h3
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind

/-! ## Density windows -/

/-- Coexistence density windows. Any rational common-tangent
pair has one density strictly between `86` and `87` and the
other strictly between `635` and `636`. In particular no
integer density, no middle density, and no far-tail density
participates in a common tangent. -/
theorem coexistence_density_windows (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    ((86 < x ∧ x < 87) ∧ (635 < y ∧ y < 636))
    ∨ ((635 < x ∧ x < 636) ∧ (86 < y ∧ y < 87)) := by
  have hsum := (common_tangent_reflected S0 x y h).1
  have hth := (common_tangent_threshold S0 x y h).1
  have hgt := threshold_displacement_gt x hth
  have hlt := threshold_displacement_lt x hth
  rcases hgt with hgt | hgt
  · right
    constructor <;> constructor <;> grind
  · left
    constructor <;> constructor <;> grind

/-- Squared displacement bounds at threshold:
`75240 < (x - 361)^2 < 75241`. The squared displacement is
bounded by consecutive integers. The upper integer is used
in the strict affine minorant's intercept. -/
theorem threshold_square_bounds (x : Rat)
    (h : 3 * (x - 361) ^ 4 = 19 ^ 8) :
    75240 < (x - 361) ^ 2 ∧ (x - 361) ^ 2 < 75241 := by
  have ht : 0 ≤ (x - 361) ^ 2 := sq_nonneg_coex _
  have hsq : ((x - 361) ^ 2) ^ 2 = (x - 361) ^ 4 := by grind
  constructor
  · by_cases hle : (x - 361) ^ 2 ≤ 75240
    · exfalso
      have hmono := sq_mono_coex ht hle
      have hsand := square_integer_sandwich.1
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 3 * (x - 361) ^ 4 < 19 ^ 8 := by
        have hchain := lt_of_le_of_lt_coex h3 hsand
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind
  · by_cases hle : 75241 ≤ (x - 361) ^ 2
    · exfalso
      have hmono := sq_mono_coex
        (show (0 : Rat) ≤ 75241 by grind) hle
      have hsand := square_integer_sandwich.2
      have h3 := Rat.mul_le_mul_of_nonneg_left hmono
        (show (0 : Rat) ≤ 3 by grind)
      have hcontra : 19 ^ 8 < 3 * (x - 361) ^ 4 := by
        have hchain := lt_of_lt_of_le_coex hsand h3
        grind
      rw [h] at hcontra
      exact lt_irrefl_coex _ hcontra
    · grind

/-- Squared displacement bounds for both members of a
common-tangent pair. -/
theorem coexistence_square_bounds (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    75240 < (x - 361) ^ 2 ∧ (x - 361) ^ 2 < 75241
    ∧ 75240 < (y - 361) ^ 2 ∧ (y - 361) ^ 2 < 75241 := by
  have hth := common_tangent_threshold S0 x y h
  have hx := threshold_square_bounds x hth.1
  have hy := threshold_square_bounds y hth.2
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

/-- No density at or below `86`, in the closed middle
`87` to `635`, or at or above `636` participates in a
common tangent, on either side of the pair. The windows
are the whole coexistence locus at integer resolution. -/
theorem no_coexistence_outside_windows (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    ¬ (x ≤ 86) ∧ ¬ (87 ≤ x ∧ x ≤ 635) ∧ ¬ (636 ≤ x)
    ∧ ¬ (y ≤ 86) ∧ ¬ (87 ≤ y ∧ y ≤ 635) ∧ ¬ (636 ≤ y) := by
  have hwin := coexistence_density_windows S0 x y h
  rcases hwin with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-! ## Rational nonattainment -/

/-- Fourth powers mod sixteen are zero or one: the
classical residues in the modular descent on this equation. -/
theorem fourth_power_mod_sixteen (a : Nat) :
    (a ^ 4 % 16 = 0 ∨ a ^ 4 % 16 = 1)
    ∧ (19 : Nat) ^ 8 % 16 = 1 := by
  constructor
  · have h : a % 16 = 0 ∨ a % 16 = 1 ∨ a % 16 = 2
        ∨ a % 16 = 3 ∨ a % 16 = 4 ∨ a % 16 = 5
        ∨ a % 16 = 6 ∨ a % 16 = 7 ∨ a % 16 = 8
        ∨ a % 16 = 9 ∨ a % 16 = 10 ∨ a % 16 = 11
        ∨ a % 16 = 12 ∨ a % 16 = 13 ∨ a % 16 = 14
        ∨ a % 16 = 15 := by
      have hlt := Nat.mod_lt a (by decide : 0 < 16)
      omega
    have e : a ^ 4 % 16 = (a % 16) ^ 4 % 16 := by
      rw [Nat.pow_mod]
    rw [e]
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      rw [h] <;> decide
  · decide

private theorem factorization_obstruction (a b c : Nat) (hb : b ≠ 0)
    (hc : c ≠ 0) (hc3 : c.factorization 3 = 0) (equality : 3 * a ^ 4 = c * b ^ 4) :
    False := by
  have three : (3 : Nat).Prime := by decide
  have rightNonzero : c * b ^ 4 ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hb)
  have ha : a ≠ 0 := by
    intro zero
    apply rightNonzero
    simpa [zero] using equality.symm
  have threeFactors : (3 : Nat).factorization 3 = 1 := by
    rw [three.factorization, Finsupp.single_eq_same]
  have leftFactors : (3 * a ^ 4).factorization 3 = 1 + 4 * a.factorization 3 := by
    rw [Nat.factorization_mul three.ne_zero (pow_ne_zero _ ha), Finsupp.add_apply,
      threeFactors, Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul]
  have rightFactors : (c * b ^ 4).factorization 3 = 4 * b.factorization 3 := by
    rw [Nat.factorization_mul hc (pow_ne_zero _ hb), Finsupp.add_apply,
      hc3, Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul, zero_add]
  have factors := leftFactors.symm.trans
    ((congrArg (fun n : Nat => n.factorization 3) equality).trans rightFactors)
  omega

/-- No integer threshold solution with nonzero denominator: the exponent of 3
on the left is one more than a multiple of four, and on the right it is a
multiple of four. -/
theorem no_integer_threshold :
    ∀ b a : Nat, b ≠ 0 → 3 * a ^ 4 ≠ 19 ^ 8 * b ^ 4 := by
  intro b a hb equality
  have nineteen : (19 : Nat).Prime := by decide
  have factors : (19 ^ 8 : Nat).factorization 3 = 0 := by
    rw [nineteen.factorization_pow, Finsupp.single_eq_of_ne (by decide : 3 ≠ 19)]
  exact factorization_obstruction a b _ hb (pow_ne_zero _ nineteen.ne_zero) factors equality

/-- A threshold solution in integers forces both entries even. In fact both
entries vanish, since the exponent of 3 excludes any nonzero denominator. -/
theorem threshold_solution_even (a b : Nat)
    (h : 3 * a ^ 4 = 19 ^ 8 * b ^ 4) :
    a % 2 = 0 ∧ b % 2 = 0 := by
  have hb : b = 0 := by
    by_contra nonzero
    exact no_integer_threshold b a nonzero h
  subst b
  have ha : a = 0 := by simpa using h
  simp [ha]

/-- Cast conversion: a rational threshold equation for
numerator and denominator gives the integer equation. -/
theorem threshold_int_of_rat (u : Rat)
    (hint : 3 * (u.num : Rat) ^ 4
      = (19 : Rat) ^ 8 * (u.den : Rat) ^ 4) :
    3 * u.num.natAbs ^ 4 = 19 ^ 8 * u.den ^ 4 := by
  have hInt : 3 * u.num ^ 4
      = 19 ^ 8 * (u.den : Int) ^ 4 := by
    have hcast : ((3 * u.num ^ 4 : Int) : Rat)
        = ((19 ^ 8 * (u.den : Int) ^ 4 : Int) : Rat) := by
      simp only [Rat.intCast_mul, Rat.intCast_pow,
        Rat.intCast_ofNat]
      exact hint
    exact Rat.intCast_inj.mp hcast
  have habs := congrArg Int.natAbs hInt
  simp only [Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast] at habs
  have h19 : Int.natAbs 19 = 19 := rfl
  rw [h19] at habs
  exact habs

/-- No rational density sits exactly at the coexistence
threshold `3 * (y - 361)^4 = 19^8`: writing the
displacement in lowest terms would give an integer
solution, which the exponent of 3 excludes. The coexistence
densities are irrational; rational attainment fails. -/
theorem no_rational_displacement (u : Rat) :
  3 * u ^ 4 ≠ (19 : Rat) ^ 8 := by
  intro hu
  have hrep : u = (u.num : Rat) / (u.den : Rat) := by
    have h := Rat.num_divInt_den u
    rw [Rat.divInt_eq_div] at h
    exact h.symm
  have hden : (u.den : Rat) ≠ 0 := by
    have hd := u.den_pos
    grind
  have hint : 3 * (u.num : Rat) ^ 4
      = (19 : Rat) ^ 8 * (u.den : Rat) ^ 4 := by
    rw [hrep] at hu
    have e : ((u.num : Rat) / (u.den : Rat)) ^ 4
        = (u.num : Rat) ^ 4 / (u.den : Rat) ^ 4 := by
      grind
    rw [e] at hu
    have hmul := congrArg
      (fun z : Rat => z * (u.den : Rat) ^ 4) hu
    have e2 : 3 * ((u.num : Rat) ^ 4 / (u.den : Rat) ^ 4)
          * (u.den : Rat) ^ 4
        = 3 * (u.num : Rat) ^ 4 := by grind
    grind
  have hnat := threshold_int_of_rat u hint
  exact no_integer_threshold u.den u.num.natAbs
    (Nat.pos_iff_ne_zero.mp u.den_pos) hnat
/-- No rational density sits exactly at threshold. -/
theorem no_rational_threshold (y : Rat) :
    3 * (y - 361) ^ 4 ≠ 19 ^ 8
    ∧ ∀ u : Rat, 3 * u ^ 4 ≠ 19 ^ 8 :=
  ⟨no_rational_displacement (y - 361),
    no_rational_displacement⟩


/-- No rational common tangent exists: a common tangent would
force threshold, which prime factorization excludes. Conditional
characterization above is therefore an obstruction over Rat,
and gives rational nonattainment. -/
theorem no_rational_common_tangent (S0 x y : Rat) :
    ¬ CommonTangent S0 x y := by
  intro h
  exact (no_rational_threshold x).1
    (common_tangent_threshold S0 x y h).1

/-- Window sign change without rational contact. -/
theorem window_sign_change_no_contact :
    3 * (87 - 361 : Rat) ^ 4 < 19 ^ 8
    ∧ (19 : Rat) ^ 8 < 3 * (86 - 361 : Rat) ^ 4
    ∧ (∀ y : Rat, 86 < y → y < 87 →
        3 * (y - 361) ^ 4 ≠ 19 ^ 8)
    ∧ 3 * (635 - 361 : Rat) ^ 4 < 19 ^ 8
    ∧ (19 : Rat) ^ 8 < 3 * (636 - 361 : Rat) ^ 4 := by
  refine ⟨by grind, by grind, ?_, by grind, by grind⟩
  intro y _ _
  exact (no_rational_threshold y).1

end

end LeanPool.PreparedCoexistence
