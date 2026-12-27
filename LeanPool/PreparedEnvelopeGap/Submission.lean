/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedEnvelopeGap.Falsification

namespace LeanPool.PreparedEnvelopeGap

public section

open LeanPool.PreparedStability

/-! Submission statements are generated restatements of the main
results, marked non-evidence. They differ from the paired
Challenge only in proof terms. -/

public theorem tilted_profile_identity_submission (S0 y : Rat) :
    compF S0 y + 361 * y / 2
      = (S0 ^ 2 + 361 ^ 2) / 4
        + tiltProfile ((y - 361) ^ 2)
    ∧ compF S0 y = compF 0 y + S0 ^ 2 / 4 :=
  tilted_profile_identity S0 y

public theorem envelope_line_deficit_submission (S0 y : Rat) :
    compF S0 y - envelopeLine S0 y
      = deficitProfile ((y - 361) ^ 2)
    ∧ 61202 = 3 * 75241 ^ 2 - 19 ^ 8 :=
  envelope_line_deficit S0 y

public theorem envelope_line_strict_submission (S0 y : Rat) :
    envelopeLine S0 y < compF S0 y
    ∧ 0 < deficitProfile ((y - 361) ^ 2) :=
  envelope_line_strict S0 y

public theorem profile_difference_factorization_submission (t1 t2 : Rat) :
    tiltProfile t2 - tiltProfile t1
      = (t2 - t1)
        * ((t2 ^ 2 + t2 * t1 + t1 ^ 2) / (4 * 19 ^ 8)
          - 1 / 4)
    ∧ (t1 < t2 → 0 ≤ t1 →
        t2 ^ 2 + t2 * t1 + t1 ^ 2 < 19 ^ 8 →
        tiltProfile t2 < tiltProfile t1)
    ∧ (t1 < t2 → 0 ≤ t1 →
        19 ^ 8 < t2 ^ 2 + t2 * t1 + t1 ^ 2 →
        tiltProfile t1 < tiltProfile t2) :=
  profile_difference_factorization t1 t2

public theorem fourth_power_mod_sixteen_submission (a : Nat) :
    (a ^ 4 % 16 = 0 ∨ a ^ 4 % 16 = 1)
    ∧ (19 : Nat) ^ 8 % 16 = 1 :=
  fourth_power_mod_sixteen a

public theorem threshold_solution_even_submission (a b : Nat)
    (h : 3 * a ^ 4 = 19 ^ 8 * b ^ 4) :
    a % 2 = 0 ∧ b % 2 = 0 :=
  threshold_solution_even a b h

public theorem no_integer_threshold_submission :
    ∀ b a : Nat, b ≠ 0 → 3 * a ^ 4 ≠ 19 ^ 8 * b ^ 4 :=
  no_integer_threshold

public theorem no_rational_threshold_submission (y : Rat) :
    3 * (y - 361) ^ 4 ≠ 19 ^ 8
    ∧ ∀ u : Rat, 3 * u ^ 4 ≠ 19 ^ 8 :=
  no_rational_threshold y

public theorem integer_threshold_gap_submission (a b : Nat) (hb : b ≠ 0) :
    3 * a ^ 4 ≠ 19 ^ 8 * b ^ 4
    ∧ 1 ≤ Int.natAbs
        ((3 * a ^ 4 : Int) - (19 ^ 8 * b ^ 4 : Int)) :=
  integer_threshold_gap a b hb

public theorem rational_threshold_gap_submission (a : Int) (b : Nat)
    (hb : b ≠ 0) :
    1 / (b : Rat) ^ 4
      ≤ ratAbs (3 * ((a : Rat) / (b : Rat)) ^ 4 - 19 ^ 8)
    ∧ 3 * ((a : Rat) / (b : Rat)) ^ 4 ≠ 19 ^ 8 :=
  rational_threshold_gap a b hb

public theorem integer_displacement_optimum_submission (d : Int) :
    tiltProfile (274 ^ 2) ≤ tiltProfile ((d : Rat) ^ 2)
    ∧ (d ≠ 274 → d ≠ -274 →
        tiltProfile (274 ^ 2)
          < tiltProfile ((d : Rat) ^ 2)) :=
  integer_displacement_optimum d

public theorem integer_pair_deficit_submission (S0 : Rat) :
    compF S0 87 - envelopeLine S0 87
      = 5367808951 / 33967126082
    ∧ compF S0 635 - envelopeLine S0 635
      = 5367808951 / 33967126082
    ∧ compF S0 87 - envelopeLine S0 87 < 1 / 6
    ∧ (compF S0 87 - envelopeLine S0 87)
        + (compF S0 635 - envelopeLine S0 635) < 1 / 3 :=
  integer_pair_deficit S0

public theorem integer_pair_profile_submission (S0 : Rat) :
    (compF S0 87 + compF S0 635) / 2
      = compF S0 361 + tiltProfile (274 ^ 2)
    ∧ (compF S0 87 + compF S0 635) / 2
      = compF S0 361
        - 212974794706785 / 16983563041
    ∧ (compF S0 87 + compF S0 635) / 2
        < compF S0 361 :=
  integer_pair_profile S0

public theorem chain_energy_decomposition_submission (S0 kappa : Rat)
    (xs : List Rat) (hmean : stabDevSum 361 xs = 0) :
    stabChainEnergy S0 kappa xs
      = (xs.length : Rat) * envelopeLine S0 361
        + deficitSum S0 xs
        + stabCoupling kappa xs
    ∧ stabLocal S0 xs
      = (xs.length : Rat) * envelopeLine S0 361
        + deficitSum S0 xs :=
  chain_energy_decomposition S0 kappa xs hmean

public theorem chain_strict_above_envelope_submission (S0 kappa : Rat)
    (xs : List Rat) (hne : xs ≠ [])
    (hmean : stabDevSum 361 xs = 0)
    (hkappa : 0 ≤ kappa) :
    (xs.length : Rat) * envelopeLine S0 361
      < stabChainEnergy S0 kappa xs
    ∧ 0 < deficitSum S0 xs
    ∧ 0 ≤ stabCoupling kappa xs :=
  chain_strict_above_envelope S0 kappa xs hne hmean hkappa

public theorem integer_pair_chain_threshold_submission (S0 kappa : Rat) :
    stabChainEnergy S0 kappa [87, 635]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * tiltProfile (274 ^ 2) + 150152 * kappa
    ∧ (stabChainEnergy S0 kappa [87, 635]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 11347157265 / 67934252164)
    ∧ (stabChainEnergy S0 kappa [87, 635]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 11347157265 / 67934252164) :=
  integer_pair_chain_threshold S0 kappa

public theorem uniform_pair_gap_submission (S0 : Rat) :
    stabChainEnergy S0 0 [361, 361]
        - 2 * envelopeLine S0 361
      = 2 * (425954957222521 / 33967126082)
    ∧ deficitSum S0 [87, 635] < 1 / 3
    ∧ 0 < deficitSum S0 [87, 635]
    ∧ deficitSum S0 [87, 635]
        < stabChainEnergy S0 0 [361, 361]
          - 2 * envelopeLine S0 361 :=
  uniform_pair_gap S0

public theorem window_sign_change_no_contact_submission :
    3 * (87 - 361 : Rat) ^ 4 < 19 ^ 8
    ∧ (19 : Rat) ^ 8 < 3 * (86 - 361 : Rat) ^ 4
    ∧ (∀ y : Rat, 86 < y → y < 87 →
        3 * (y - 361) ^ 4 ≠ 19 ^ 8)
    ∧ 3 * (635 - 361 : Rat) ^ 4 < 19 ^ 8
    ∧ (19 : Rat) ^ 8 < 3 * (636 - 361 : Rat) ^ 4 :=
  window_sign_change_no_contact

public theorem denominator_approximation_limit_submission (a : Int)
    (b : Nat) (hb : b ≠ 0) (eps : Rat)
    (happrox : ratAbs
        (3 * ((a : Rat) / (b : Rat)) ^ 4 - 19 ^ 8)
      ≤ eps) :
    1 / (b : Rat) ^ 4 ≤ eps
    ∧ (0 < eps → 1 / eps ≤ (b : Rat) ^ 4) :=
  denominator_approximation_limit a b hb eps happrox

public theorem capstone_prepared_envelope_gap_submission (S0 : Rat) :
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
          ↔ kappa < 11347157265 / 67934252164) :=
  capstone_prepared_envelope_gap S0

