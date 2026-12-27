/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedEnvelopeGap.Chain

/-!
# Prepared envelope gap: falsification and capstone

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Kill criteria, stated exactly. A rational density at the
threshold `3 * (y - 361)^4 = 19^8` would kill the
non-attainment claim; none exists, by descent. Inside the
density window `(86, 87)` rational points lie on both
sides of the threshold equation and never on it, so the
window contains the irrational coexistence density but
no rational contact point. Denominator-bounded
approximation is limited exactly by `1 / b^4`. A finite
rational chain at mean `361` attaining the envelope line
would kill the strictness claim; site deficits are
positive everywhere, so none does.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. Preparation existence, full C19 stability, and
any measured bounce remain open.
-/

namespace LeanPool.PreparedEnvelopeGap

public section

open LeanPool.PreparedStability

/-! ## Main results -/

/-- Window sign change without rational contact: inside
`(86, 87)` the threshold expression takes both signs at
rational points (`87` below, `86` above in displacement
terms) and vanishes at none. The coexistence density in
the window is irrational. -/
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

/-- Denominator approximation limit: if a rational
displacement with denominator `b` approximates the
threshold equation to within `eps`, then `1 / b^4 ≤ eps`
and in particular `b^4 ≥ 1 / eps` whenever `eps` is
positive. Better approximation forces larger denominator,
with the exact rate. -/
theorem denominator_approximation_limit (a : Int)
    (b : Nat) (hb : b ≠ 0) (eps : Rat)
    (happrox : ratAbs
        (3 * ((a : Rat) / (b : Rat)) ^ 4 - 19 ^ 8)
      ≤ eps) :
    1 / (b : Rat) ^ 4 ≤ eps
    ∧ (0 < eps → 1 / eps ≤ (b : Rat) ^ 4) := by
  have hgap := (rational_threshold_gap a b hb).1
  constructor
  · grind
  · intro heps
    have hbpos : (0 : Rat) < b := by
      have h : 0 < b := by omega
      exact_mod_cast h
    have hpos4 : (0 : Rat) < (b : Rat) ^ 4 := by
      have h2 : (0 : Rat) < (b : Rat) * (b : Rat) :=
        Rat.mul_pos hbpos hbpos
      have e : (b : Rat) ^ 4
          = ((b : Rat) * (b : Rat))
            * ((b : Rat) * (b : Rat)) := by grind
      rw [e]
      exact Rat.mul_pos h2 h2
    have h1 : (1 : Rat) / (b : Rat) ^ 4 ≤ eps := by
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_right h1
      (Rat.le_of_lt hpos4)
    have e1 : 1 / (b : Rat) ^ 4 * (b : Rat) ^ 4 = 1 := by
      grind
    have h2 : (1 : Rat) ≤ eps * (b : Rat) ^ 4 := by
      grind
    have hinv : (0 : Rat) < eps⁻¹ :=
      Rat.inv_pos.mpr heps
    have h3 := Rat.mul_le_mul_of_nonneg_right h2
      (Rat.le_of_lt hinv)
    have e2 : (1 : Rat) * eps⁻¹ = 1 / eps := by grind
    have e3 : eps * (b : Rat) ^ 4 * eps⁻¹
        = (b : Rat) ^ 4 := by grind
    grind

/-- Capstone: the envelope of the compensated C19 site
energy is not attained rationally, quantitatively. No
rational threshold density exists; rational displacement
with denominator `b` misses by at least `1 / b^4`; the
integer optimum is displacement `274` with pair deficit
below `1 / 6` per site; every finite rational chain at
mean `361` and nonnegative coupling lies strictly above
the envelope line; the integer pair beats uniformity
exactly below coupling `11347157265 / 67934252164`. -/
theorem capstone_prepared_envelope_gap (S0 : Rat) :
    (∀ y : Rat, 3 * (y - 361) ^ 4 ≠ 19 ^ 8)
    ∧ (∀ a : Int, ∀ b : Nat, b ≠ 0 →
        1 / (b : Rat) ^ 4
          ≤ ratAbs
            (3 * ((a : Rat) / (b : Rat)) ^ 4 - 19 ^ 8))
    ∧ (∀ d : Int,
        tiltProfile (274 ^ 2)
          ≤ tiltProfile ((d : Rat) ^ 2))
    ∧ compF S0 87 - envelopeLine S0 87 < 1 / 6
    ∧ (∀ xs : List Rat, xs ≠ [] →
        stabDevSum 361 xs = 0 →
        ∀ kappa : Rat, 0 ≤ kappa →
          (xs.length : Rat) * envelopeLine S0 361
            < stabChainEnergy S0 kappa xs)
    ∧ (∀ kappa : Rat,
        stabChainEnergy S0 kappa [87, 635]
          < stabChainEnergy S0 kappa [361, 361]
          ↔ kappa < 11347157265 / 67934252164) := by
  refine ⟨fun y => (no_rational_threshold y).1,
    fun a b hb => (rational_threshold_gap a b hb).1,
    fun d => (integer_displacement_optimum d).1,
    (integer_pair_deficit S0).2.2.1,
    fun xs hne hmean kappa hkappa =>
      (chain_strict_above_envelope S0 kappa xs hne
        hmean hkappa).1,
    fun kappa =>
      (integer_pair_chain_threshold S0 kappa).2.1⟩
