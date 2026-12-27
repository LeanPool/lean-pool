/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedBinodal.Falsification

namespace LeanPool.PreparedBinodal

public section

open LeanPool.PreparedStability

/-! Submission statements are generated restatements of the main
results, marked non-evidence. They differ from the paired
Challenge only in proof terms. -/

public theorem sextic_quotient_factorization_submission (u v : Rat) :
    (u ^ 6 - v ^ 6 - 6 * v ^ 5 * (u - v))
      = (u - v) ^ 2
        * (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2
          + 4 * u * v ^ 3 + 5 * v ^ 4)
    ∧ (u ^ 4 + 2 * u ^ 3 * v + 3 * u ^ 2 * v ^ 2
          + 4 * u * v ^ 3 + 5 * v ^ 4) - 3 * v ^ 4
        = (u + v) ^ 2 * (u ^ 2 + 2 * v ^ 2) :=
  sextic_quotient_factorization u v

public theorem tangent_gap_profile_exact_submission (S0 x y : Rat) :
    tangentGap S0 x y = (x - y) ^ 2 * gapBracket x y
    ∧ tangentGap S0 x y = tangentGap 0 x y
    ∧ tangentGap S0 y y = 0
    ∧ compFp (722 - y) = -361 - compFp y :=
  tangent_gap_profile_exact S0 x y

public theorem reflected_gap_exact_submission (S0 y : Rat) :
    tangentGap S0 (722 - y) y
      = (722 - 2 * y) ^ 2 * (3 * (y - 361) ^ 4 - 19 ^ 8)
        / (4 * 19 ^ 8) :=
  reflected_gap_exact S0 y

public theorem supporting_iff_threshold_submission (S0 y : Rat) :
    SupportingAt S0 y ↔ 19 ^ 8 ≤ 3 * (y - 361) ^ 4 :=
  supporting_iff_threshold S0 y

public theorem gap_strict_of_far_submission (S0 x y : Rat)
    (h : 19 ^ 8 < 3 * (y - 361) ^ 4) (hx : x ≠ y) :
    0 < tangentGap S0 x y :=
  gap_strict_of_far S0 x y h hx

public theorem equality_characterization_submission (S0 x y : Rat) :
    (tangentGap S0 x y = 0 ↔ x = y ∨ gapBracket x y = 0)
    ∧ (gapBracket x y = 0
        ↔ ((x - 361) + (y - 361)) ^ 2
            * ((x - 361) ^ 2 + 2 * (y - 361) ^ 2)
          + 3 * (y - 361) ^ 4 = 19 ^ 8) :=
  equality_characterization S0 x y

public theorem tangent_eq_secant_iff_submission (y : Rat) :
    compFp y = -361 / 2
      ↔ y = 361 ∨ 3 * (y - 361) ^ 4 = 19 ^ 8 :=
  tangent_eq_secant_iff y

public theorem reflected_on_tangent_iff_submission (S0 y : Rat) (hy : y ≠ 361) :
    compF S0 (722 - y)
        = compF S0 y + compFp y * ((722 - y) - y)
      ↔ 3 * (y - 361) ^ 4 = 19 ^ 8 :=
  reflected_on_tangent_iff S0 y hy

public theorem integer_thresholds_submission :
    (3 * (274 : Rat) ^ 4 < 19 ^ 8
      ∧ (19 : Rat) ^ 8 < 3 * 275 ^ 4)
    ∧ (∀ S0 y : Rat, y ≤ 86 ∨ 636 ≤ y → SupportingAt S0 y)
    ∧ (∀ S0 y : Rat, 87 ≤ y → y ≤ 635 → ¬ SupportingAt S0 y) :=
  integer_thresholds

public theorem spinodal_binodal_separation_submission (S0 y : Rat)
    (h : (87 ≤ y ∧ y ≤ 177) ∨ (545 ≤ y ∧ y ≤ 635)) :
    0 < compFpp y ∧ ¬ SupportingAt S0 y :=
  spinodal_binodal_separation S0 y h

public theorem metastable_examples_submission (S0 : Rat) :
    0 < compFpp 177 ∧ 0 < compFpp 545
    ∧ tangentGap S0 545 177
        = -458575350058048 / 16983563041
    ∧ tangentGap S0 177 545
        = -458575350058048 / 16983563041
    ∧ ¬ SupportingAt S0 177 ∧ ¬ SupportingAt S0 545 :=
  metastable_examples S0

public theorem no_supporting_slope_middle_submission (S0 y s : Rat)
    (h1 : 87 ≤ y) (h2 : y ≤ 635) :
    ¬ SupportingSlopeAt S0 y s :=
  no_supporting_slope_middle S0 y s h1 h2

public theorem exists_supporting_slope_iff_submission (S0 y : Rat) :
    (∃ s : Rat, SupportingSlopeAt S0 y s)
      ↔ 19 ^ 8 ≤ 3 * (y - 361) ^ 4 :=
  exists_supporting_slope_iff S0 y

public theorem chain_supporting_bound_submission (S0 y : Rat) (xs : List Rat)
    (h : y ≤ 86 ∨ 636 ≤ y) :
    (xs.length : Rat) * compF S0 y
        + compFp y * stabDevSum y xs
      ≤ stabLocal S0 xs :=
  chain_supporting_bound S0 y xs h

public theorem constant_minimizer_binodal_submission (S0 kappa y : Rat)
    (xs : List Rat) (hk : 0 ≤ kappa)
    (h : y ≤ 86 ∨ 636 ≤ y) (hmean : stabDevSum y xs = 0) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      ≤ stabChainEnergy S0 kappa xs :=
  constant_minimizer_binodal S0 kappa y xs hk h hmean

public theorem strict_minimizer_binodal_submission (S0 kappa y : Rat)
    (xs : List Rat) (hk : 0 ≤ kappa)
    (h : y ≤ 86 ∨ 636 ≤ y) (hmean : stabDevSum y xs = 0)
    (hne : ∃ x ∈ xs, x ≠ y) :
    stabChainEnergy S0 kappa (List.replicate xs.length y)
      < stabChainEnergy S0 kappa xs :=
  strict_minimizer_binodal S0 kappa y xs hk h hmean hne

public theorem uniqueness_binodal_submission (S0 kappa y : Rat) (xs : List Rat)
    (hk : 0 ≤ kappa) (h : y ≤ 86 ∨ 636 ≤ y)
    (hmean : stabDevSum y xs = 0)
    (htie : stabChainEnergy S0 kappa xs
      ≤ stabChainEnergy S0 kappa
          (List.replicate xs.length y)) :
    ∀ x ∈ xs, x = y :=
  uniqueness_binodal S0 kappa y xs hk h hmean htie

public theorem reflected_pair_beats_uniform_submission (S0 y : Rat)
    (h1 : 0 < y) (h2 : y < 722) (hy : y ≠ 361) :
    compF S0 y + compF S0 (722 - y) < 2 * compF S0 361 :=
  reflected_pair_beats_uniform S0 y h1 h2 hy

public theorem falsification_profile_exact_submission (S0 : Rat) :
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
  falsification_profile_exact S0

public theorem capstone_prepared_binodal_submission (S0 : Rat) :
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
  capstone_prepared_binodal S0

end

end LeanPool.PreparedBinodal
