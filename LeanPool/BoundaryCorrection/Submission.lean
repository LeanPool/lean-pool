/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/


module

meta import LeanPoolLinters.Challenge

public import LeanPool.BoundaryCorrection.Basic
public import LeanPool.BoundaryCorrection.Characterization
public import LeanPool.BoundaryCorrection.Falsification
public import LeanPool.BoundaryCorrection.Regimes
public import LeanPool.BoundaryCorrection.ReportedRoutes

namespace LeanPool.BoundaryCorrection

challenge_pair

theorem coeff_two_routes_challenge :
    coeffOf (1 / 2) 6 361 = 3 / 361
      ∧ xiCoeff (6 / 19) = 3 / 361
      ∧ factor (3 / 361) = 358 / 361
      ∧ 99 / 100 < factor (3 / 361)
      ∧ factor (3 / 361) < 1
      ∧ 0 < (3 : Rat) / 361
      ∧ (3 : Rat) / 361 < 1 / 100 := by
  apply coeff_two_routes <;> assumption

theorem corrected_miss_eq_challenge (s0 w c : Rat) :
    miss (corrected s0 w c) = miss s0 - c * w := by
  apply corrected_miss_eq <;> assumption

theorem correction_sign_challenge {w c : Rat}
    (hw : 0 < w) (hc : 0 < c) :
    correctionTerm w c < 0
      ∧ 0 < correctionTerm w (-c)
      ∧ 0 < correctionTerm (-w) c
      ∧ correctionTerm (-w) (-c) < 0 := by
  apply correction_sign <;> assumption

theorem correction_vanishes_iff_challenge (w c : Rat) :
    correctionTerm w c = 0 ↔ c = 0 ∨ w = 0 := by
  apply correction_vanishes_iff <;> assumption

theorem corrected_image_exact_challenge
    {s0 w clo chi y : Rat} (hw : 0 < w)
    (hlo : s0 - chi * w ≤ y)
    (hhi : y ≤ s0 - clo * w) :
    ∃ c : Rat, clo ≤ c ∧ c ≤ chi
      ∧ corrected s0 w c = y := by
  apply corrected_image_exact <;> assumption

theorem crossing_unique_challenge {s0 w c : Rat} (hw : w ≠ 0) :
    corrected s0 w c = balanceTarget
      ↔ c = crossingCoeff s0 w := by
  apply crossing_unique <;> assumption

theorem fractional_regimes_challenge {s0 w t : Rat}
    (hw : w ≠ 0) (hm : 0 < miss s0) :
    (0 ≤ t → t < 1 →
        0 < miss (corrected s0 w
          (t * crossingCoeff s0 w))
        ∧ miss (corrected s0 w
            (t * crossingCoeff s0 w)) ≤ miss s0)
      ∧ (t = 1 →
          miss (corrected s0 w
            (t * crossingCoeff s0 w)) = 0)
      ∧ (1 < t → t < 2 →
          miss (corrected s0 w
              (t * crossingCoeff s0 w)) < 0
          ∧ -miss s0 < miss (corrected s0 w
              (t * crossingCoeff s0 w)))
      ∧ (t = 2 →
          miss (corrected s0 w
            (t * crossingCoeff s0 w)) = -miss s0)
      ∧ (2 < t →
          miss (corrected s0 w
              (t * crossingCoeff s0 w)) < -miss s0) := by
  apply fractional_regimes <;> assumption

theorem dominance_threshold_challenge {s0 w c : Rat}
    (hw : 0 < w) :
    (miss (corrected s0 w c) < -miss s0
        ↔ 2 * crossingCoeff s0 w < c)
      ∧ (miss (corrected s0 w c) = -miss s0
        ↔ c = 2 * crossingCoeff s0 w) := by
  apply dominance_threshold <;> assumption

theorem breakup_vs_global_challenge (s0 w c : Rat) :
    corrected s0 w c - globalCorrected s0 c
      = c * (s0 - w)
      ∧ (corrected s0 w c = globalCorrected s0 c
        ↔ c = 0 ∨ w = s0) := by
  apply breakup_vs_global <;> assumption

theorem reported_ordering_challenge :
    gravityReported < combinedReported
      ∧ combinedReported < boundaryReported
      ∧ boundaryReported < balanceTarget
      ∧ balanceTarget < angleReported
      ∧ angleReported < twistReported
      ∧ balanceTarget - boundaryReported < 1 / 1000
      ∧ angleReported - balanceTarget < 5 / 1000
      ∧ 333 / 1000 < twistReported - balanceTarget := by
  apply reported_ordering <;> assumption

theorem reported_boundary_closest_challenge :
    -miss boundaryReported < 1 / 1000
      ∧ 6 * (-miss boundaryReported)
        < miss angleReported
      ∧ 400 * (-miss boundaryReported)
        < miss twistReported
      ∧ 40000 * (-miss boundaryReported)
        < -miss gravityReported
      ∧ 400 * (-miss boundaryReported)
        < -miss combinedReported := by
  apply reported_boundary_closest <;> assumption

theorem interaction_small_challenge :
    0 < combinedReported - boundaryReported
        - angleReported + twistReported
      ∧ combinedReported - boundaryReported
          - angleReported + twistReported < 1 / 1000
      ∧ combinedReported - twistReported
        = (boundaryReported - twistReported)
          + (angleReported - twistReported)
          + (combinedReported - boundaryReported
            - angleReported + twistReported)
      ∧ miss combinedReported < -328 / 1000 := by
  apply interaction_small <;> assumption

theorem no_route_exact_challenge :
    gravityReported ≠ balanceTarget
      ∧ twistReported ≠ balanceTarget
      ∧ boundaryReported ≠ balanceTarget
      ∧ angleReported ≠ balanceTarget
      ∧ combinedReported ≠ balanceTarget
      ∧ miss gravityReported < 0
      ∧ 0 < miss twistReported
      ∧ miss boundaryReported < 0
      ∧ 0 < miss angleReported
      ∧ miss combinedReported < 0 := by
  apply no_route_exact <;> assumption

theorem fitting_always_possible_challenge {s0 w : Rat}
    (hw : w ≠ 0) :
    ∃ c : Rat, corrected s0 w c = balanceTarget := by
  apply fitting_always_possible <;> assumption

theorem tolerance_interval_iff_challenge {s0 w c eps : Rat}
    (hw : 0 < w) :
    (-eps ≤ miss (corrected s0 w c)
        ∧ miss (corrected s0 w c) ≤ eps)
      ↔ (miss s0 - eps) / w ≤ c
        ∧ c ≤ (miss s0 + eps) / w := by
  apply tolerance_interval_iff <;> assumption

theorem capstone_boundary_correction_challenge :
    coeffOf (1 / 2) 6 361 = 3 / 361
      ∧ factor (3 / 361) = 358 / 361
      ∧ (∀ w c : Rat, correctionTerm w c = 0
          ↔ c = 0 ∨ w = 0)
      ∧ (∀ s0 w : Rat, w ≠ 0 →
          ∃ c : Rat,
            corrected s0 w c = balanceTarget)
      ∧ gravityReported < combinedReported
      ∧ combinedReported < boundaryReported
      ∧ boundaryReported < balanceTarget
      ∧ balanceTarget < angleReported
      ∧ angleReported < twistReported
      ∧ -miss boundaryReported < 1 / 1000
      ∧ 6 * (-miss boundaryReported)
        < miss angleReported
      ∧ boundaryReported ≠ balanceTarget
      ∧ 0 < combinedReported - boundaryReported
          - angleReported + twistReported
      ∧ combinedReported - boundaryReported
          - angleReported + twistReported
        < 1 / 1000 := by
  apply capstone_boundary_correction <;> assumption

end LeanPool.BoundaryCorrection
