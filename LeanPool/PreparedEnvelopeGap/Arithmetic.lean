/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedEnvelopeGap.Basic

/-!
# Prepared lower-bound gap: no rational threshold point

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

The coexistence threshold of the compensated C19 energy is
`3 * (y - 361)^4 = 19^8`. This module proves it has no
rational solution at all. Fourth powers mod `16` are `0`
or `1`, and `19^8` is `1` mod `16`, so an integer solution
of `3 * a^4 = 19^8 * b^4` forces both `a` and `b` even;
infinite descent then excludes every solution with
`b ≠ 0`. Hence no rational density sits exactly at
threshold, and the residual in the quartic threshold
equation at any rational point is quantitatively
positive: a nonzero integer difference is at least `1`.
That residual bound is not an energy gap.

This resolves the rational-attainment question left open
by the coexistence characterization: the common-tangent
densities are not rational. The stated affine line in
`Basic` is a strict lower bound only, not the envelope,
and no optimal bound is claimed.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. Preparation existence, full C19 stability, and
any measured bounce remain open.
-/

namespace LeanPool.PreparedEnvelopeGap

public section

open LeanPool.PreparedStability

/-! ## Main results -/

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

/-- Integer threshold gap: the threshold equation misses
by at least one at the integer level. For every pair of
integers with nonzero denominator, `3 * a^4 - 19^8 * b^4`
is a nonzero integer, so its absolute value is at least
`1`. This is the quantitative form of non-attainment. -/
theorem integer_threshold_gap (a b : Nat) (hb : b ≠ 0) :
    3 * a ^ 4 ≠ 19 ^ 8 * b ^ 4
    ∧ 1 ≤ Int.natAbs
        ((3 * a ^ 4 : Int) - (19 ^ 8 * b ^ 4 : Int)) := by
  have hne := no_integer_threshold b a hb
  refine ⟨hne, ?_⟩
  by_cases hlt : 1 ≤ Int.natAbs
      ((3 * a ^ 4 : Int) - (19 ^ 8 * b ^ 4 : Int))
  · exact hlt
  · exfalso
    have h0 : Int.natAbs
        ((3 * a ^ 4 : Int) - (19 ^ 8 * b ^ 4 : Int)) = 0 := by
      generalize Int.natAbs
        ((3 * a ^ 4 : Int) - (19 ^ 8 * b ^ 4 : Int)) = Z
        at hlt ⊢
      omega
    have hdiff : (3 * a ^ 4 : Int)
        - (19 ^ 8 * b ^ 4 : Int) = 0 :=
      Int.natAbs_eq_zero.mp h0
    apply hne
    have h1 : ((3 * a ^ 4 : Nat) : Int)
        = ((19 ^ 8 * b ^ 4 : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow]
      generalize (a : Int) ^ 4 = X at hdiff ⊢
      generalize (b : Int) ^ 4 = Y at hdiff ⊢
      generalize (19 : Int) ^ 8 = N at hdiff ⊢
      omega
    exact Int.ofNat.inj h1
