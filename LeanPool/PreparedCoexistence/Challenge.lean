/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.PreparedCoexistence.Falsification

challenge_pair PreparedCoexistence

namespace LeanPool.PreparedCoexistence

public section

open LeanPool.PreparedStability

/-! Challenge statements are generated restatements of the main
results, marked non-evidence. They differ from the paired
Submission only in proof terms. -/

public theorem slope_difference_factorization_challenge (x y : Rat) :
    compFp x - compFp y
      = (x - y)
        * (3 * slopeQuartic (x - 361) (y - 361)
            / (2 * 19 ^ 8) - 1 / 2)
    ∧ slopeQuartic (x - 361) (y - 361)
        = slopeQuartic (y - 361) (x - 361) :=
  by
  sorry

public theorem secant_slope_exact_challenge (S0 x y : Rat) (h : x ≠ y) :
    secantSlope S0 x y
      = secantQuintic (x - 361) (y - 361) / (4 * 19 ^ 8)
        - (x + y) / 4
    ∧ secantSlope S0 x y = secantSlope 0 x y
    ∧ secantSlope S0 x y = secantSlope S0 y x :=
  by
  sorry

public theorem tangent_secant_difference_factorization_challenge
    (S0 x y : Rat) (h : x ≠ y) :
    compFp x - secantSlope S0 x y
      = (x - y)
        * (tangentQuartic (x - 361) (y - 361)
            / (4 * 19 ^ 8) - 1 / 4)
    ∧ compFp y - secantSlope S0 x y
      = (y - x)
        * (tangentQuartic (y - 361) (x - 361)
            / (4 * 19 ^ 8) - 1 / 4) :=
  by
  sorry

public theorem coexistence_key_factorization_challenge (u v : Rat) :
    tangentQuartic u v - 3 * slopeQuartic u v
      = (u - v) * (u + v) * (2 * u ^ 2 + u * v + 2 * v ^ 2)
    ∧ tangentQuartic v u - 3 * slopeQuartic u v
      = -((u - v) * (u + v)
          * (2 * u ^ 2 + u * v + 2 * v ^ 2)) :=
  by
  sorry

public theorem quadratic_form_positive_challenge (u v : Rat)
    (h : u ≠ 0 ∨ v ≠ 0) :
    0 < 2 * u ^ 2 + u * v + 2 * v ^ 2
    ∧ 2 * u ^ 2 + u * v + 2 * v ^ 2
      = 5 / 4 * (u + v) ^ 2 + 3 / 4 * (u - v) ^ 2 :=
  by
  sorry

public theorem equal_slopes_iff_challenge (x y : Rat) (h : x ≠ y) :
    compFp x = compFp y
      ↔ 3 * slopeQuartic (x - 361) (y - 361) = 19 ^ 8 :=
  by
  sorry

public theorem tangent_eq_secant_iff_challenge (S0 x y : Rat) (h : x ≠ y) :
    compFp x = secantSlope S0 x y
      ↔ tangentQuartic (x - 361) (y - 361) = 19 ^ 8 :=
  by
  sorry

public theorem common_tangent_reflected_challenge (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    x + y = 722 ∧ (x - 361) + (y - 361) = 0 :=
  by
  sorry

public theorem common_tangent_threshold_challenge (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    3 * (x - 361) ^ 4 = 19 ^ 8
    ∧ 3 * (y - 361) ^ 4 = 19 ^ 8 :=
  by
  sorry

public theorem common_tangent_slope_value_challenge (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    compFp x = -361 / 2 ∧ compFp y = -361 / 2
    ∧ secantSlope S0 x y = -361 / 2 :=
  by
  sorry

public theorem reflected_threshold_is_common_challenge (S0 x : Rat)
    (hx : x ≠ 361)
    (hth : 3 * (x - 361) ^ 4 = 19 ^ 8) :
    CommonTangent S0 x (722 - x) :=
  by
  sorry

public theorem common_tangent_iff_challenge (S0 x y : Rat) (h : x ≠ y) :
    CommonTangent S0 x y
      ↔ x + y = 722 ∧ 3 * (x - 361) ^ 4 = 19 ^ 8 :=
  by
  sorry

public theorem coexistence_density_windows_challenge (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    ((86 < x ∧ x < 87) ∧ (635 < y ∧ y < 636))
    ∨ ((635 < x ∧ x < 636) ∧ (86 < y ∧ y < 87)) :=
  by
  sorry

public theorem coexistence_square_bounds_challenge (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    75240 < (x - 361) ^ 2 ∧ (x - 361) ^ 2 < 75241
    ∧ 75240 < (y - 361) ^ 2 ∧ (y - 361) ^ 2 < 75241 :=
  by
  sorry

public theorem slope_line_identity_challenge (S0 y : Rat) :
    compF S0 y + 361 * y / 2
      = (S0 ^ 2 + 361 ^ 2) / 4
        + (y - 361) ^ 6 / (4 * 19 ^ 8) - (y - 361) ^ 2 / 4
    ∧ compF S0 y = compF 0 y + S0 ^ 2 / 4 :=
  by
  sorry

public theorem slope_line_global_lower_bound_challenge (S0 y : Rat) :
    coexistLine S0 y ≤ compF S0 y
    ∧ compF S0 y - coexistLine S0 y
      = (((y - 361) ^ 2 - 75241) ^ 2
          * ((y - 361) ^ 2 + 150482)
        + 61202 * (y - 361) ^ 2) / (4 * 19 ^ 8) :=
  by
  sorry

public theorem slope_line_near_sharp_at_coexistence_challenge (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    0 < compF S0 x - coexistLine S0 x
    ∧ compF S0 x - coexistLine S0 x < 1 / 4
    ∧ 0 < compF S0 y - coexistLine S0 y
    ∧ compF S0 y - coexistLine S0 y < 1 / 4 :=
  by
  sorry

public theorem mixture_beats_uniform_exact_challenge (S0 x y : Rat)
    (h : CommonTangent S0 x y) :
    (compF S0 x + compF S0 y) / 2
      = compF S0 361 - (x - 361) ^ 2 / 6
    ∧ (compF S0 x + compF S0 y) / 2 < compF S0 361
    ∧ 75240 / 6
        < compF S0 361 - (compF S0 x + compF S0 y) / 2
    ∧ compF S0 361 - (compF S0 x + compF S0 y) / 2
        < 75241 / 6 :=
  by
  sorry

public theorem two_site_coupling_threshold_challenge (S0 kappa x y : Rat)
    (h : CommonTangent S0 x y) :
    stabChainEnergy S0 kappa [x, y]
        - stabChainEnergy S0 kappa [361, 361]
      = (x - 361) ^ 2 * (2 * kappa - 1 / 3)
    ∧ (stabChainEnergy S0 kappa [x, y]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 1 / 6)
    ∧ (stabChainEnergy S0 kappa [x, y]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 1 / 6)
    ∧ (stabChainEnergy S0 kappa [361, 361]
        < stabChainEnergy S0 kappa [x, y]
        ↔ 1 / 6 < kappa) :=
  by
  sorry

public theorem capstone_prepared_coexistence_challenge (S0 kappa x y : Rat)
    (h : CommonTangent S0 x y) :
    x + y = 722
    ∧ 3 * (x - 361) ^ 4 = 19 ^ 8
    ∧ ((86 < x ∧ x < 87) ∧ (635 < y ∧ y < 636)
        ∨ (635 < x ∧ x < 636) ∧ (86 < y ∧ y < 87))
    ∧ compFp x = -361 / 2 ∧ compFp y = -361 / 2
    ∧ secantSlope S0 x y = -361 / 2
    ∧ 0 < compF S0 x - coexistLine S0 x
    ∧ compF S0 x - coexistLine S0 x < 1 / 4
    ∧ (compF S0 x + compF S0 y) / 2
        = compF S0 361 - (x - 361) ^ 2 / 6
    ∧ (stabChainEnergy S0 kappa [x, y]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 1 / 6) :=
  by
  sorry

