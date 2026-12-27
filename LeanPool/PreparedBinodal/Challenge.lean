/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.PreparedBinodal.Falsification

challenge_pair PreparedBinodal

namespace LeanPool.PreparedBinodal

public section

open LeanPool.PreparedStability

/-! Challenge statements are generated restatements of the main
results, marked non-evidence. They differ from the paired
Submission only in proof terms. -/

public theorem sextic_quotient_factorization_challenge (u v : Rat) :
    (u ^ 6 - v ^ 6 - 6 * v ^ 5 * (u - v))
      = (u - v) ^ 2
        * (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2
          + 4 * u * v ^ 3 + 5 * v ^ 4)
    ∧ (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2
          + 4 * u * v ^ 3 + 5 * v ^ 4) - 3 * v ^ 4
        = (u + v) ^ 2 * (u ^ 2 + 2 * v ^ 2) :=
  by
  sorry

public theorem tangent_gap_profile_exact_challenge (S0 x y : Rat) :
    tangentGap S0 x y = (x - y) ^ 2 * gapBracket x y
    ∧ tangentGap S0 x y = tangentGap 0 x y
    ∧ tangentGap S0 y y = 0
    ∧ compFp (722 - y) = -361 - compFp y :=
  by
  sorry

public theorem reflected_gap_exact_challenge (S0 y : Rat) :
    tangentGap S0 (722 - y) y
      = (722 - 2 * y) ^ 2 * (3 * (y - 361) ^ 4 - 19 ^ 8)
        / (4 * 19 ^ 8) :=
  by
  sorry

public theorem supporting_iff_threshold_challenge (S0 y : Rat) :
    SupportingAt S0 y ↔ 19 ^ 8 ≤ 3 * (y - 361) ^ 4 :=
  by
  sorry

public theorem gap_strict_of_far_challenge (S0 x y : Rat)
    (h : 19 ^ 8 < 3 * (y - 361) ^ 4) (hx : x ≠ y) :
    0 < tangentGap S0 x y :=
  by
  sorry

public theorem equality_characterization_challenge (S0 x y : Rat) :
    (tangentGap S0 x y = 0 ↔ x = y ∨ gapBracket x y = 0)
    ∧ (gapBracket x y = 0
        ↔ ((x - 361) + (y - 361)) ^ 2
            * ((x - 361) ^ 2 + 2 * (y - 361) ^ 2)
          + 3 * (y - 361) ^ 4 = 19 ^ 8) :=
  by
  sorry

public theorem tangent_eq_secant_iff_challenge (y : Rat) :
    compFp y = -361 / 2
      ↔ y = 361 ∨ 3 * (y - 361) ^ 4 = 19 ^ 8 :=
  by
  sorry

public theorem reflected_on_tangent_iff_challenge (S0 y : Rat) (hy : y ≠ 361) :
    compF S0 (722 - y)
        = compF S0 y + compFp y * ((722 - y) - y)
      ↔ 3 * (y - 361) ^ 4 = 19 ^ 8 :=
  by
  sorry

public theorem integer_thresholds_challenge :
    (3 * (274 : Rat) ^ 4 < 19 ^ 8
      ∧ (19 : Rat) ^ 8 < 3 * 275 ^ 4)
    ∧ (∀ S0 y : Rat, y ≤ 86 ∨ 636 ≤ y → SupportingAt S0 y)
    ∧ (∀ S0 y : Rat, 87 ≤ y → y ≤ 635 → ¬ SupportingAt S0 y) :=
  by
  sorry

public theorem spinodal_binodal_separation_challenge (S0 y : Rat)
    (h : (87 ≤ y ∧ y ≤ 177) ∨ (545 ≤ y ∧ y ≤ 635)) :
    0 < compFpp y ∧ ¬ SupportingAt S0 y :=
  by
  sorry

public theorem metastable_examples_challenge (S0 : Rat) :
    0 < compFpp 177 ∧ 0 < compFpp 545
    ∧ tangentGap S0 545 177
        = -458575350058048 / 16983563041
    ∧ tangentGap S0 177 545
        = -458575350058048 / 16983563041
    ∧ ¬ SupportingAt S0 177 ∧ ¬ SupportingAt S0 545 :=
  by
  sorry

public theorem no_supporting_slope_middle_challenge (S0 y s : Rat)
    (h1 : 87 ≤ y) (h2 : y ≤ 635) :
    ¬ SupportingSlopeAt S0 y s :=
  by
  sorry

public theorem exists_supporting_slope_iff_challenge (S0 y : Rat) :
    (∃ s : Rat, SupportingSlopeAt S0 y s)
      ↔ 19 ^ 8 ≤ 3 * (y - 361) ^ 4 :=
  by
  sorry

public theorem chain_supporting_bound_challenge (S0 y : Rat) (xs : List Rat)
    (h : y ≤ 86 ∨ 636 ≤ y) :
    (xs.length : Rat) * compF S0 y
        + compFp y * stabDevSum y xs
      ≤ stabLocal S0 xs :=
  by
  sorry

public theorem constant_minimizer_binodal_challenge (S0 kappa y : Rat)
    (xs : List Rat) (hk : 0 ≤ kappa)
    (h : y ≤ 86 ∨ 636 ≤ y) (hmean : stabDevSum y xs = 0) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      ≤ stabChainEnergy S0 kappa xs :=
  by
  sorry

public theorem strict_minimizer_binodal_challenge (S0 kappa y : Rat)
    (xs : List Rat) (hk : 0 ≤ kappa)
    (h : y ≤ 86 ∨ 636 ≤ y) (hmean : stabDevSum y xs = 0)
    (hne : ∃ x ∈ xs, x ≠ y) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      < stabChainEnergy S0 kappa xs :=
  by
  sorry

public theorem uniqueness_binodal_challenge (S0 kappa y : Rat) (xs : List Rat)
    (hk : 0 ≤ kappa) (h : y ≤ 86 ∨ 636 ≤ y)
    (hmean : stabDevSum y xs = 0)
    (htie : stabChainEnergy S0 kappa xs
      ≤ stabChainEnergy S0 kappa
          (List.replicate xs.length y)) :
    ∀ x ∈ xs, x = y :=
  by
  sorry

public theorem reflected_pair_beats_uniform_challenge (S0 y : Rat)
    (h1 : 0 < y) (h2 : y < 722) (hy : y ≠ 361) :
    compF S0 y + compF S0 (722 - y) < 2 * compF S0 361 :=
  by
  sorry

public theorem falsification_profile_exact_challenge (S0 : Rat) :
    (∀ y : Rat, 87 ≤ y → y ≤ 635 →
      ∃ x : Rat, compF S0 x
        < compF S0 y + compFp y * (x - y))
    ∧ (∀ y s : Rat, 87 ≤ y → y ≤ 635 →
        ¬ SupportingSlopeAt S0 y s)
    ∧ (∀ y : Rat, 87 ≤ y → y ≤ 177 →
        0 < compFpp y ∧ ¬ SupportingAt S0 y)
    ∧ (∀ y : Rat, 545 ≤ y → y ≤ 635 →
        0 < compFpp y ∧ ¬ SupportingAt S0 y)
    ∧ tangentGap S0 545 177
        = -458575350058048 / 16983563041 :=
  by
  sorry

public theorem capstone_prepared_binodal_challenge (S0 : Rat) :
    (∀ y : Rat, SupportingAt S0 y
      ↔ 19 ^ 8 ≤ 3 * (y - 361) ^ 4)
    ∧ (∀ y : Rat, y ≤ 86 ∨ 636 ≤ y → SupportingAt S0 y)
    ∧ (∀ y s : Rat, 87 ≤ y → y ≤ 635 →
        ¬ SupportingSlopeAt S0 y s)
    ∧ (∀ y : Rat, (87 ≤ y ∧ y ≤ 177) ∨ (545 ≤ y ∧ y ≤ 635) →
        0 < compFpp y ∧ ¬ SupportingAt S0 y)
    ∧ (∀ kappa y : Rat, ∀ xs : List Rat, 0 ≤ kappa →
        y ≤ 86 ∨ 636 ≤ y → stabDevSum y xs = 0 →
        stabChainEnergy S0 kappa (List.replicate xs.length y)
          ≤ stabChainEnergy S0 kappa xs)
    ∧ (∀ kappa y : Rat, ∀ xs : List Rat, 0 ≤ kappa →
        y ≤ 86 ∨ 636 ≤ y → stabDevSum y xs = 0 →
        stabChainEnergy S0 kappa xs
          ≤ stabChainEnergy S0 kappa
              (List.replicate xs.length y) →
        ∀ x ∈ xs, x = y)
    ∧ tangentGap S0 545 177
        = -458575350058048 / 16983563041 :=
  by
  sorry

end

end LeanPool.PreparedBinodal
