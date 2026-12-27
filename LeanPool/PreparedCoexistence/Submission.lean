/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.PreparedCoexistence.Falsification

open LeanPool.PreparedCoexistence
open LeanPool.PreparedStability

challenge_pair

/-! Exercises for the compensated C19 energy and its rational common tangents. -/

public theorem slope_difference_factorization_challenge : ∀ (x y : Rat),
    compFp x - compFp y
      = (x - y)
        * (3 * slopeQuartic (x - 361) (y - 361)
            / (2 * 19 ^ 8) - 1 / 2)
    ∧ slopeQuartic (x - 361) (y - 361)
        = slopeQuartic (y - 361) (x - 361) :=
  slope_difference_factorization

public theorem secant_slope_exact_challenge : ∀ (S0 x y : Rat) (_h : x ≠ y),
    secantSlope S0 x y
      = secantQuintic (x - 361) (y - 361) / (4 * 19 ^ 8)
        - (x + y) / 4
    ∧ secantSlope S0 x y = secantSlope 0 x y
    ∧ secantSlope S0 x y = secantSlope S0 y x :=
  secant_slope_exact

public theorem tangent_secant_difference_factorization_challenge : ∀ (S0 x y : Rat) (_h : x ≠ y),
    compFp x - secantSlope S0 x y
      = (x - y)
        * (tangentQuartic (x - 361) (y - 361)
            / (4 * 19 ^ 8) - 1 / 4)
    ∧ compFp y - secantSlope S0 x y
      = (y - x)
        * (tangentQuartic (y - 361) (x - 361)
            / (4 * 19 ^ 8) - 1 / 4) :=
  tangent_secant_difference_factorization

public theorem coexistence_key_factorization_challenge : ∀ (u v : Rat),
    tangentQuartic u v - 3 * slopeQuartic u v
      = (u - v) * (u + v) * (2 * u ^ 2 + u * v + 2 * v ^ 2)
    ∧ tangentQuartic v u - 3 * slopeQuartic u v
      = -((u - v) * (u + v)
          * (2 * u ^ 2 + u * v + 2 * v ^ 2)) :=
  coexistence_key_factorization

public theorem quadratic_form_positive_challenge : ∀ (u v : Rat) (_h : u ≠ 0 ∨ v ≠ 0),
    0 < 2 * u ^ 2 + u * v + 2 * v ^ 2
    ∧ 2 * u ^ 2 + u * v + 2 * v ^ 2
      = 5 / 4 * (u + v) ^ 2 + 3 / 4 * (u - v) ^ 2 :=
  quadratic_form_positive

public theorem equal_slopes_iff_challenge : ∀ (x y : Rat) (_h : x ≠ y),
    compFp x = compFp y
      ↔ 3 * slopeQuartic (x - 361) (y - 361) = 19 ^ 8 :=
  equal_slopes_iff

public theorem tangent_eq_secant_iff_challenge : ∀ (S0 x y : Rat) (_h : x ≠ y),
    compFp x = secantSlope S0 x y
      ↔ tangentQuartic (x - 361) (y - 361) = 19 ^ 8 :=
  tangent_eq_secant_iff

public theorem common_tangent_reflected_challenge : ∀ (S0 x y : Rat) (_h : CommonTangent S0 x y),
    x + y = 722 ∧ (x - 361) + (y - 361) = 0 :=
  common_tangent_reflected

public theorem no_rational_common_tangent_challenge : ∀ (S0 x y : Rat),
    ¬ CommonTangent S0 x y :=
  no_rational_common_tangent

public theorem no_rational_threshold_challenge : ∀ (y : Rat),
    3 * (y - 361) ^ 4 ≠ 19 ^ 8
    ∧ ∀ u : Rat, 3 * u ^ 4 ≠ 19 ^ 8 :=
  no_rational_threshold

public theorem window_sign_change_no_contact_challenge :
    3 * (87 - 361 : Rat) ^ 4 < 19 ^ 8
    ∧ (19 : Rat) ^ 8 < 3 * (86 - 361 : Rat) ^ 4
    ∧ (∀ y : Rat, 86 < y → y < 87 →
        3 * (y - 361) ^ 4 ≠ 19 ^ 8)
    ∧ 3 * (635 - 361 : Rat) ^ 4 < 19 ^ 8
    ∧ (19 : Rat) ^ 8 < 3 * (636 - 361 : Rat) ^ 4 :=
  window_sign_change_no_contact

public theorem square_integer_sandwich_challenge :
    3 * (75240 : Rat) ^ 2 < 19 ^ 8
    ∧ 19 ^ 8 < 3 * (75241 : Rat) ^ 2 :=
  square_integer_sandwich

public theorem minorant_strict_gap_challenge : ∀ (S0 y : Rat),
    0 < compF S0 y - minorantLine S0 y
    ∧ compF S0 y - minorantLine S0 y
      = (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8) :=
  minorant_strict_gap

public theorem minorant_gap_integer_pair_challenge : ∀ (S0 : Rat),
    0 < compF S0 87 - minorantLine S0 87
    ∧ compF S0 87 - minorantLine S0 87 < 1 / 4
    ∧ 0 < compF S0 635 - minorantLine S0 635
    ∧ compF S0 635 - minorantLine S0 635 < 1 / 4 :=
  minorant_gap_integer_pair

public theorem minorant_identity_challenge : ∀ (S0 y : Rat),
    compF S0 y + 361 * y / 2
      = (S0 ^ 2 + 361 ^ 2) / 4
        + (y - 361) ^ 6 / (4 * 19 ^ 8) - (y - 361) ^ 2 / 4
    ∧ compF S0 y = compF 0 y + S0 ^ 2 / 4 :=
  minorant_identity

public theorem minorant_global_strict_challenge : ∀ (S0 y : Rat),
    minorantLine S0 y < compF S0 y
    ∧ compF S0 y - minorantLine S0 y
      = (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8) :=
  minorant_global_strict

public theorem reflected_average_exact_challenge : ∀ (S0 x : Rat),
    (compF S0 x + compF S0 (722 - x)) / 2
      = compF S0 361
        + (x - 361) ^ 6 / (4 * 19 ^ 8) - (x - 361) ^ 2 / 4 :=
  reflected_average_exact

public theorem two_site_reflected_threshold_general_challenge : ∀ (S0 kappa x : Rat) (_hx : x ≠ 361),
    stabChainEnergy S0 kappa [x, 722 - x]
        - stabChainEnergy S0 kappa [361, 361]
      = coupledDelta kappa S0 361 (x - 361)
    ∧ stabChainEnergy S0 kappa [x, 722 - x]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * (x - 361) ^ 2
        * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
    ∧ (stabChainEnergy S0 kappa [x, 722 - x]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8))
    ∧ (stabChainEnergy S0 kappa [x, 722 - x]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)) :=
  two_site_reflected_threshold_general

public theorem integer_pair_coupling_threshold_challenge : ∀ (S0 kappa : Rat),
    stabChainEnergy S0 kappa [87, 635]
        - stabChainEnergy S0 kappa [361, 361]
      = coupledDelta kappa S0 361 274
    ∧ (stabChainEnergy S0 kappa [87, 635]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 11347157265 / 67934252164)
    ∧ (stabChainEnergy S0 kappa [87, 635]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 11347157265 / 67934252164) :=
  integer_pair_coupling_threshold

public theorem capstone_prepared_coexistence_challenge : ∀ (S0 kappa x : Rat),
    (∀ a b : Rat, ¬ CommonTangent S0 a b)
    ∧ (∀ y : Rat, minorantLine S0 y < compF S0 y)
    ∧ (x ≠ 361 →
        (stabChainEnergy S0 kappa [x, 722 - x]
            < stabChainEnergy S0 kappa [361, 361]
          ↔ kappa < 1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
    ∧ (stabChainEnergy S0 kappa [87, 635]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 11347157265 / 67934252164) :=
  capstone_prepared_coexistence
