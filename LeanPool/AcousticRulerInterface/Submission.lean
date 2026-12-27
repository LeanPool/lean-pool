/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.AcousticRulerInterface.Attainment
public import LeanPool.AcousticRulerInterface.Basic
public import LeanPool.AcousticRulerInterface.Calibration
public import LeanPool.AcousticRulerInterface.Evolution
public import LeanPool.AcousticRulerInterface.Falsification
public import LeanPool.AcousticRulerInterface.Interval
public import LeanPool.AcousticRulerInterface.Regimes

/-! Exercises for acoustic ruler observations and relaxation. -/

open LeanPool.AcousticRulerInterface

challenge_pair

public theorem ruler_shift_challenge :
    ∀ {r sigma d : Rat} (_hr : 0 < r) (_hs : 0 < sigma) (_hd : 0 < d),
    r < effRuler r sigma ∧ sharpAngle r d < angle r sigma d ∧ angle r sigma d - sharpAngle r d =
      sigma / d ∧ (angle r sigma d - sharpAngle r d) / sharpAngle r d = sigma / r ∧ 0 < angle r
      sigma d :=
  ruler_shift

public theorem angle_ordering_challenge :
    ∀ {r r2 s1 s2 d d2 : Rat} (_hd : 0 < d),
    (0 < r → 0 ≤ s1 → d < d2 → angle r s1 d2 < angle r s1 d) ∧
      (s1 < s2 → angle r s1 d < angle r s2 d) ∧
      (r < r2 → angle r s1 d < angle r2 s1 d) ∧
      (angle r s1 d = angle r s2 d ↔ s1 = s2) ∧
      (0 < r → 0 ≤ s1 → 0 < d2 → (angle r s1 d = angle r s1 d2 ↔ d = d2)) :=
  angle_ordering

public theorem two_distance_ratio_challenge :
    ∀ {r sigma d1 d2 : Rat} (_hr : 0 < r) (_hs : 0 ≤ sigma) (_h1 : 0 < d1) (_h2 :
      0 < d2),
    angle r sigma d1 / angle r sigma d2 = d2 / d1 ∧ angle r sigma d1 * d1 = angle r sigma d2 * d2 ∧
      angle r sigma d1 * d1 = r + sigma :=
  two_distance_ratio

public theorem three_distance_closure_challenge :
    ∀ {r sigma d1 d2 d3 : Rat} (_hr : 0 < r) (_hs : 0 ≤ sigma) (_h1 : 0 < d1)
      (_h2 : 0 < d2) (_h3 : 0 < d3),
    (angle r sigma d1 / angle r sigma d2) * (angle r sigma d2 / angle r sigma d3) * (angle r sigma
      d3 / angle r sigma d1) = 1 ∧ angle r sigma d1 / angle r sigma d3 = d3 / d1 :=
  three_distance_closure

public theorem width_identification_challenge :
    ∀ {r sigma d theta : Rat} (_hr : 0 < r) (_hs : 0 ≤ sigma) (_hd : 0 < d),
    recoveredWidth r d (angle r sigma d) = sigma ∧ angle r (recoveredWidth r d theta) d = theta ∧
      recoveredDist r sigma (angle r sigma d) = d ∧ recoveredRuler sigma d (angle r sigma d) = r ∧
      (∀ s : Rat, angle r s d = angle r sigma d → s = sigma) :=
  width_identification

public theorem distance_bias_challenge :
    ∀ {r sigma d : Rat} (_hr : 0 < r) (_hs : 0 < sigma) (_hd : 0 < d),
    inferredDist r sigma d < d ∧ inferredDist r sigma d / d = r / (r + sigma) ∧ 1 - inferredDist r
      sigma d / d = biasFrac r sigma ∧ 0 < biasFrac r sigma ∧ biasFrac r sigma < 1 :=
  distance_bias

public theorem interval_bounds_sharp_challenge :
    ∀ {r d lo hi theta : Rat} (_hd : 0 < d) (_hlo : lo ≤ theta) (_hhi : theta
      ≤ hi),
    lo * d - r ≤ recoveredWidth r d theta ∧ recoveredWidth r d theta ≤ hi * d - r ∧ angle r (lo * d
      - r) d = lo ∧ angle r (hi * d - r) d = hi ∧ (hi * d - r) - (lo * d - r) = (hi - lo) * d :=
  interval_bounds_sharp

public theorem interval_two_distance_feasibility_challenge :
    ∀ {r d1 d2 lo1 hi1 lo2 hi2 : Rat} (_h1 : 0 < d1) (_h2 : 0 <
      d2) (_hlo1 : lo1 ≤ hi1) (_hlo2 : lo2 ≤ hi2),
    (∃ sigma : Rat, lo1 ≤ angle r sigma d1 ∧ angle r sigma d1 ≤ hi1 ∧ lo2 ≤ angle r sigma d2 ∧
      angle r sigma d2 ≤ hi2) ↔ lo1 * d1 - r ≤ hi2 * d2 - r ∧ lo2 * d2 - r ≤ hi1 * d1 - r :=
  interval_two_distance_feasibility

public theorem interval_third_distance_prediction_challenge :
    ∀ {r sigma d1 d3 lo hi : Rat} (_h1 : 0 < d1) (_h3 : 0 < d3)
      (_hlo : lo ≤ angle r sigma d1) (_hhi : angle r sigma d1 ≤ hi),
    lo * d1 / d3 ≤ angle r sigma d3 ∧ angle r sigma d3 ≤ hi * d1 / d3 ∧ hi * d1 / d3 - lo * d1 / d3
      = (hi - lo) * d1 / d3 :=
  interval_third_distance_prediction

public theorem evolution_closed_form_challenge :
    ∀ {sStar gain s0 r d : Rat},
    ∀ n : Nat, widthIter sStar gain s0 n - sStar = powR (1 - gain) n * (s0 - sStar) ∧ angle r
      (widthIter sStar gain s0 n) d = (r + sStar) / d + powR (1 - gain) n * (s0 - sStar) / d ∧
      widthIter sStar gain sStar n = sStar :=
  evolution_closed_form

public theorem angle_accumulation_challenge :
    ∀ {r d sStar gain s0 : Rat},
    ∀ n : Nat, angleAccum r d sStar gain s0 n = (n : Rat) * ((r + sStar) / d) + ((s0 - sStar) / d)
      * geomSum (1 - gain) n ∧ angleAccum r d sStar 0 s0 n = (n : Rat) * angle r s0 d :=
  angle_accumulation

public theorem tolerance_attainment_challenge :
    ∀ {r d sStar gain s0 eps : Rat} (_hd : 0 < d) (_h0 : 0 < gain) (_h2 : gain
      < 2) (_heps : 0 < eps),
    ∃ n : Nat, absR (widthIter sStar gain s0 n - sStar) < eps ∧ absR (angle r (widthIter sStar gain
      s0 n) d - angle r sStar d) < eps / d ∧ ∀ m : Nat, absR (widthIter sStar gain s0 (n + m) -
      sStar) < eps :=
  tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {target gain x : Rat} (_hn : 0 < n),
    (widthIter target gain x n = target ↔ gain = 1 ∨ x = target) ∧ widthIter target 1 x 1 = target
      ∧ widthIter target gain target n = target :=
  finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {r d theta sStar gain target : Rat} (_hd : 0 < d)
      (_hG : geomSum (1 - gain) n ≠ 0),
    angle r (recoveredWidth r d theta) d = theta ∧ (∀ s : Rat, angle r s d = theta → s =
      recoveredWidth r d theta) ∧ (∀ x y : Rat, x ≠ sStar → ∃ g
      : Rat, x + g * (sStar - x) = y ∧ ∀ g' : Rat, x + g' * (sStar - x) = y → g' = g) ∧ (∃ a : Rat,
      angleAccum r d sStar gain a n = target ∧ ∀ a' : Rat, angleAccum r d sStar gain a' n = target
      → a' = a) :=
  driven_attainment

public theorem gain_regimes_challenge :
    ∀ {target gain x : Rat},
    widthIter target 0 x 1 = x ∧ widthIter target 1 x 1 = target ∧ widthIter target 2 x 1 - target
      = -(x - target) ∧ (0 < gain → gain < 1 → x ≠ target → absR (widthIter target gain x 1 -
      target) < absR (x - target)) ∧ (gain < 0 ∨ 2 < gain → x ≠ target → absR (x - target) < absR
      (widthIter target gain x 1 - target)) :=
  gain_regimes

public theorem width_scaling_regimes_challenge :
    ∀ {r sigma d t : Rat} (_hr : 0 < r) (_hs : 0 < sigma) (_hd : 0 < d) (_ht :
      0 < t),
    angle (t * r) (t * sigma) (t * d) = angle r sigma d ∧ angle r sigma d = angle (r + sigma) 0 d ∧
      biasFrac r r = 1 / 2 ∧ biasFrac r sigma < 1 ∧ angle r r d = 2 * sharpAngle r d :=
  width_scaling_regimes

public theorem ratio_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ r sigma d1 d2 : Rat, 0 < r → 0 ≤ sigma → 0 < d1 → 0 < d2 → f (angle r
      sigma d1 / angle r sigma d2) = sigma) ∧ (¬ ∃ f : Rat → Rat, ∀ r sigma d : Rat, 0 < r → 0 ≤
      sigma → 0 < d → f (angle r sigma d) = sigma) :=
  ratio_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {r sigma s1 s2 d d1 d2 d3 : Rat} (_hr : 0 < r) (_hs : 0 < sigma)
      (_hd : 0 < d) (_h1 : 0 < d1) (_h2 : 0 < d2) (_h3 : 0 < d3) (_hwidth : s1 < s2) (_hdist : d1 <
        d2),
    ¬ angle r s2 d ≤ angle r s1 d ∧ ¬ angle r sigma d1 ≤ angle r sigma d2 ∧ ¬ d ≤ inferredDist r
      sigma d ∧ ¬ angle r sigma d ≤ sharpAngle r d ∧ (angle r sigma d1 / angle r sigma d2) * (angle
      r sigma d2 / angle r sigma d3) * (angle r sigma d3 / angle r sigma d1) = 1 :=
  falsification_kill_criteria

public theorem capstone_acoustic_ruler_interface_challenge :
    ∀ {r sigma d : Rat} (_hr : 0 < r) (_hs : 0 < sigma) (_hd : 0 <
      d),
    sharpAngle r d < angle r sigma d ∧ angle r sigma d - sharpAngle r d = sigma / d ∧
      recoveredWidth r d (angle r sigma d) = sigma ∧ inferredDist r sigma d < d ∧ biasFrac r sigma
      < 1 :=
  capstone_acoustic_ruler_interface

public theorem physical_joint_width_iff_challenge :
    ∀ {r sigma d1 d2 lo1 hi1 lo2 hi2 : Rat}
      (_h1 : 0 < d1) (_h2 : 0 < d2),
    (0 ≤ sigma ∧ inAngleBand r sigma d1 lo1 hi1 ∧ inAngleBand r sigma d2 lo2 hi2) ↔
      jointWidthLower r d1 d2 lo1 lo2 ≤ sigma ∧ sigma ≤ jointWidthUpper r d1 d2 hi1 hi2 :=
  physical_joint_width_iff

public theorem physical_two_distance_feasible_iff_challenge :
    ∀ {r d1 d2 lo1 hi1 lo2 hi2 : Rat}
      (_h1 : 0 < d1) (_h2 : 0 < d2),
    (∃ sigma : Rat, 0 ≤ sigma ∧ inAngleBand r sigma d1 lo1 hi1 ∧
      inAngleBand r sigma d2 lo2 hi2) ↔
      jointWidthLower r d1 d2 lo1 lo2 ≤ jointWidthUpper r d1 d2 hi1 hi2 :=
  physical_two_distance_feasible_iff

public theorem physical_two_distance_endpoints_challenge :
    ∀ {r d1 d2 lo1 hi1 lo2 hi2 : Rat}
      (_h1 : 0 < d1) (_h2 : 0 < d2)
      (_h : jointWidthLower r d1 d2 lo1 lo2 ≤ jointWidthUpper r d1 d2 hi1 hi2),
    let lower := jointWidthLower r d1 d2 lo1 lo2
    let upper := jointWidthUpper r d1 d2 hi1 hi2
    (0 ≤ lower ∧ inAngleBand r lower d1 lo1 hi1 ∧ inAngleBand r lower d2 lo2 hi2) ∧
    (0 ≤ upper ∧ inAngleBand r upper d1 lo1 hi1 ∧ inAngleBand r upper d2 lo2 hi2) :=
  physical_two_distance_endpoints

public theorem physical_third_prediction_iff_challenge :
    ∀ {r d1 d2 d3 lo1 hi1 lo2 hi2 theta : Rat}
      (_h1 : 0 < d1) (_h2 : 0 < d2) (_h3 : 0 < d3),
    (∃ sigma : Rat, 0 ≤ sigma ∧ inAngleBand r sigma d1 lo1 hi1 ∧
      inAngleBand r sigma d2 lo2 hi2 ∧ angle r sigma d3 = theta) ↔
      angle r (jointWidthLower r d1 d2 lo1 lo2) d3 ≤ theta ∧
        theta ≤ angle r (jointWidthUpper r d1 d2 hi1 hi2) d3 :=
  physical_third_prediction_iff

public theorem physical_third_prediction_tightening_challenge :
    ∀ {r d1 d2 d3 lo1 hi1 lo2 hi2 : Rat}
      (_h3 : 0 < d3),
    let firstLo := max 0 (lo1 * d1 - r)
    let firstHi := hi1 * d1 - r
    let jointLo := jointWidthLower r d1 d2 lo1 lo2
    let jointHi := jointWidthUpper r d1 d2 hi1 hi2
    (angle r firstLo d3 < angle r jointLo d3 ↔ firstLo < lo2 * d2 - r) ∧
    (angle r jointHi d3 < angle r firstHi d3 ↔ hi2 * d2 - r < firstHi) ∧
    (angle r jointHi d3 - angle r jointLo d3 < angle r firstHi d3 - angle r firstLo d3 ↔
      firstLo < lo2 * d2 - r ∨ hi2 * d2 - r < firstHi) :=
  physical_third_prediction_tightening

public theorem widthIter_physical_iff_challenge :
    ∀ {target gain x : Rat} (_ht : 0 ≤ target)
      (_hg : 0 ≤ gain) (_hg2 : gain ≤ 2),
    (∀ n : Nat, 0 ≤ widthIter target gain x n) ↔
      0 ≤ x ∧ 0 ≤ x + gain * (target - x) :=
  widthIter_physical_iff

public theorem timed_ruler_width_recovery_challenge :
    ∀ {r x target gain d0 d1 theta0 theta1 : Rat}
      (_h0 : 0 < d0) (_h1 : 0 < d1) (_hg : gain ≠ 0)
      (_hnear : angle r x d0 = theta0)
      (_hnext : angle r (widthIter target gain x 1) d1 = theta1),
    x = timedInitialWidth target gain d0 d1 theta0 theta1 ∧
      r = timedRuler target gain d0 d1 theta0 theta1 :=
  timed_ruler_width_recovery

public theorem timed_ruler_width_feasible_iff_challenge :
    ∀ {target gain d0 d1 theta0 theta1 : Rat}
      (_h0 : 0 < d0) (_h1 : 0 < d1) (_hg : 0 < gain) (_hg2 : gain ≤ 2) (_ht : 0 ≤ target),
    (∃! state : Rat × Rat, 0 < state.1 ∧ (∀ n : Nat, 0 ≤ widthIter target gain state.2 n) ∧
      angle state.1 state.2 d0 = theta0 ∧
      angle state.1 (widthIter target gain state.2 1) d1 = theta1) ↔
    0 < timedRuler target gain d0 d1 theta0 theta1 ∧
      0 ≤ timedInitialWidth target gain d0 d1 theta0 theta1 ∧
      0 ≤ theta1 * d1 - timedRuler target gain d0 d1 theta0 theta1 :=
  timed_ruler_width_feasible_iff

public theorem timed_target_band_feasible_iff_challenge :
    ∀ {lo hi gain d0 d1 theta0 theta1 : Rat}
      (_h0 : 0 < d0) (_h1 : 0 < d1) (_hg : 0 < gain) (_hg2 : gain ≤ 2),
    (∃ target : Rat, lo ≤ target ∧ target ≤ hi ∧ 0 ≤ target ∧
      ∃! state : Rat × Rat, 0 < state.1 ∧ (∀ n : Nat, 0 ≤ widthIter target gain state.2 n) ∧
        angle state.1 state.2 d0 = theta0 ∧
        angle state.1 (widthIter target gain state.2 1) d1 = theta1) ↔
      let difference := theta1 * d1 - theta0 * d0
      let offset := difference / gain
      let lower := max (max lo 0) (max offset (offset - difference))
      lower ≤ hi ∧ lower < theta0 * d0 + offset :=
  timed_target_band_feasible_iff
