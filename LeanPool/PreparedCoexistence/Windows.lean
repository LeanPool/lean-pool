/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Characterization

/-!
# Prepared coexistence: density windows

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

The coexistence threshold `3 * (x - 361)^4 = 19^8` pins the
displacement from the reference density between consecutive
integers: `274 < |x - 361| < 275`, from the exact integer
sandwich `3 * 274^4 < 19^8 < 3 * 275^4`. So any rational
common-tangent pair has one density strictly between `86`
and `87` and the other strictly between `635` and `636`.
No integer density coexists, and no density in the wide
middle region or the far tails coexists either. The squared
displacement is likewise pinned between consecutive
integers, `75240 < (x - 361)^2 < 75241`, which is what makes
the rational minorant of the next module near-sharp
with an explicit small gap.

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
pinned between consecutive integers, with the upper integer
feeding the supporting-line intercept. -/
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
arithmetic engine of the non-attainment proof. -/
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

/-- A threshold solution in integers forces both entries
even: mod sixteen, `3 * a^4` is `0` or `3` while
`19^8 * b^4` is `0` or `1`, so equality forces both
fourth powers to vanish mod sixteen, which happens
exactly for even bases. -/
theorem threshold_solution_even (a b : Nat)
    (h : 3 * a ^ 4 = 19 ^ 8 * b ^ 4) :
    a % 2 = 0 ∧ b % 2 = 0 := by
  have ha := (fourth_power_mod_sixteen a).1
  have hb := (fourth_power_mod_sixteen b).1
  have hmod : (3 * a ^ 4) % 16 = (19 ^ 8 * b ^ 4) % 16 := by
    rw [h]
  rw [Nat.mul_mod, Nat.mul_mod (19 ^ 8) (b ^ 4) 16] at hmod
  have h19 : (19 : Nat) ^ 8 % 16 = 1 :=
    (fourth_power_mod_sixteen 0).2
  rw [h19] at hmod
  have ha0 : a ^ 4 % 16 = 0 := by
    rcases ha with ha | ha
    · exact ha
    · rcases hb with hb | hb <;> rw [ha, hb] at hmod <;>
        exfalso <;> revert hmod <;> decide
  have hb0 : b ^ 4 % 16 = 0 := by
    rcases hb with hb | hb
    · exact hb
    · rw [ha0, hb] at hmod
      exfalso
      revert hmod
      decide
  constructor
  · by_cases hodd : a % 2 = 0
    · exact hodd
    · exfalso
      have h1 : a % 2 = 1 := by clear h ha hb hmod ha0 hb0; omega
      have h16 : a % 16 = 1 ∨ a % 16 = 3 ∨ a % 16 = 5
          ∨ a % 16 = 7 ∨ a % 16 = 9 ∨ a % 16 = 11
          ∨ a % 16 = 13 ∨ a % 16 = 15 := by
        have hlt := Nat.mod_lt a (by decide : 0 < 16)
        clear h ha hb hmod hb0
        omega
      have e : a ^ 4 % 16 = (a % 16) ^ 4 % 16 := by
        rw [Nat.pow_mod]
      rw [e] at ha0
      rcases h16 with h16|h16|h16|h16|h16|h16|h16|h16 <;>
        rw [h16] at ha0 <;> exfalso <;> revert ha0 <;> decide
  · by_cases hodd : b % 2 = 0
    · exact hodd
    · exfalso
      have h1 : b % 2 = 1 := by clear h ha hb hmod ha0 hb0; omega
      have h16 : b % 16 = 1 ∨ b % 16 = 3 ∨ b % 16 = 5
          ∨ b % 16 = 7 ∨ b % 16 = 9 ∨ b % 16 = 11
          ∨ b % 16 = 13 ∨ b % 16 = 15 := by
        have hlt := Nat.mod_lt b (by decide : 0 < 16)
        clear h ha hb hmod ha0
        omega
      have e : b ^ 4 % 16 = (b % 16) ^ 4 % 16 := by
        rw [Nat.pow_mod]
      rw [e] at hb0
      rcases h16 with h16|h16|h16|h16|h16|h16|h16|h16 <;>
        rw [h16] at hb0 <;> exfalso <;> revert hb0 <;> decide

/-- No integer threshold solution with nonzero denominator:
infinite descent. Both entries of a solution are even,
halving gives a smaller solution, and strong induction on
the denominator excludes every case. -/
theorem no_integer_threshold :
    ∀ b a : Nat, b ≠ 0 → 3 * a ^ 4 ≠ 19 ^ 8 * b ^ 4 := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb h
    have heven := threshold_solution_even a b h
    obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' :=
      ⟨a / 2, by have h2 := heven.1; clear h heven; omega⟩
    obtain ⟨b', hb'⟩ : ∃ b', b = 2 * b' :=
      ⟨b / 2, by have h2 := heven.2; clear h heven; omega⟩
    have hb'0 : b' ≠ 0 := by
      intro h0
      apply hb
      rw [hb', h0]
    have hlt : b' < b := by clear h heven; omega
    have hsmall : 3 * a' ^ 4 = 19 ^ 8 * b' ^ 4 := by
      have e1 : (2 * a') ^ 4 = 16 * a' ^ 4 := by
        rw [Nat.mul_pow]
      have e2 : (2 * b') ^ 4 = 16 * b' ^ 4 := by
        rw [Nat.mul_pow]
      rw [ha', hb'] at h
      have h16 : 16 * (3 * a' ^ 4)
          = 16 * (19 ^ 8 * b' ^ 4) :=
        calc 16 * (3 * a' ^ 4) = 3 * (16 * a' ^ 4) := by
              rw [Nat.mul_left_comm]
          _ = 3 * (2 * a') ^ 4 := by rw [e1]
          _ = 19 ^ 8 * (2 * b') ^ 4 := h
          _ = 19 ^ 8 * (16 * b' ^ 4) := by rw [e2]
          _ = 16 * (19 ^ 8 * b' ^ 4) := by
              rw [Nat.mul_left_comm]
      exact Nat.eq_of_mul_eq_mul_left (by decide) h16
    exact ih b' hlt a' hb'0 hsmall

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
solution, which descent excludes. The coexistence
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
force threshold, which descent excludes. Conditional
characterization above is therefore an obstruction over Rat,
not an attained coexistence pair. -/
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
