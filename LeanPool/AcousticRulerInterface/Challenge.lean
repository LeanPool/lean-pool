/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.AcousticRulerInterface.Attainment
public import LeanPool.AcousticRulerInterface.Basic
public import LeanPool.AcousticRulerInterface.Evolution
public import LeanPool.AcousticRulerInterface.Falsification
public import LeanPool.AcousticRulerInterface.Interval
public import LeanPool.AcousticRulerInterface.Regimes

open LeanPool.AcousticRulerInterface

challenge_pair


theorem ruler_shift_challenge :
    ∀ {r sigma d : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d),
    r < effRuler r sigma ∧ sharpAngle r d < angle r sigma d ∧ angle r sigma d - sharpAngle r d = sigma / d ∧ (angle r sigma d - sharpAngle r d) / sharpAngle r d = sigma / r ∧ 0 < angle r sigma d := sorry

theorem angle_ordering_challenge :
    ∀ {r r2 s1 s2 d d2 : Rat} (hr : 0 < r) (hs1 : 0 ≤ s1) (hd : 0 < d) (hruler : r < r2) (hwidth : s1 < s2) (hdist : d < d2),
    angle r s1 d2 < angle r s1 d ∧ angle r s1 d < angle r s2 d ∧ angle r s1 d < angle r2 s1 d ∧ (angle r s1 d = angle r s2 d ↔ s1 = s2) ∧ (angle r s1 d = angle r s1 d2 ↔ d = d2) := sorry

theorem two_distance_ratio_challenge :
    ∀ {r sigma d1 d2 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1) (h2 : 0 < d2),
    angle r sigma d1 / angle r sigma d2 = d2 / d1 ∧ angle r sigma d1 * d1 = angle r sigma d2 * d2 ∧ angle r sigma d1 * d1 = r + sigma := sorry

theorem three_distance_closure_challenge :
    ∀ {r sigma d1 d2 d3 : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3),
    (angle r sigma d1 / angle r sigma d2) * (angle r sigma d2 / angle r sigma d3) * (angle r sigma d3 / angle r sigma d1) = 1 ∧ angle r sigma d1 / angle r sigma d3 = d3 / d1 := sorry

theorem width_identification_challenge :
    ∀ {r sigma d theta : Rat} (hr : 0 < r) (hs : 0 ≤ sigma) (hd : 0 < d),
    recoveredWidth r d (angle r sigma d) = sigma ∧ angle r (recoveredWidth r d theta) d = theta ∧ recoveredDist r sigma (angle r sigma d) = d ∧ recoveredRuler sigma d (angle r sigma d) = r ∧ (∀ s : Rat, angle r s d = angle r sigma d → s = sigma) := sorry

theorem distance_bias_challenge :
    ∀ {r sigma d : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d),
    inferredDist r sigma d < d ∧ inferredDist r sigma d / d = r / (r + sigma) ∧ 1 - inferredDist r sigma d / d = biasFrac r sigma ∧ 0 < biasFrac r sigma ∧ biasFrac r sigma < 1 := sorry

theorem interval_bounds_sharp_challenge :
    ∀ {r d lo hi theta : Rat} (hd : 0 < d) (hlo : lo ≤ theta) (hhi : theta ≤ hi),
    lo * d - r ≤ recoveredWidth r d theta ∧ recoveredWidth r d theta ≤ hi * d - r ∧ angle r (lo * d - r) d = lo ∧ angle r (hi * d - r) d = hi ∧ (hi * d - r) - (lo * d - r) = (hi - lo) * d := sorry

theorem interval_two_distance_feasibility_challenge :
    ∀ {r d1 d2 lo1 hi1 lo2 hi2 : Rat} (h1 : 0 < d1) (h2 : 0 < d2) (hlo1 : lo1 ≤ hi1) (hlo2 : lo2 ≤ hi2),
    (∃ sigma : Rat, lo1 ≤ angle r sigma d1 ∧ angle r sigma d1 ≤ hi1 ∧ lo2 ≤ angle r sigma d2 ∧ angle r sigma d2 ≤ hi2) ↔ lo1 * d1 - r ≤ hi2 * d2 - r ∧ lo2 * d2 - r ≤ hi1 * d1 - r := sorry

theorem interval_third_distance_prediction_challenge :
    ∀ {r sigma d1 d3 lo hi : Rat} (h1 : 0 < d1) (h3 : 0 < d3) (hlo : lo ≤ angle r sigma d1) (hhi : angle r sigma d1 ≤ hi),
    lo * d1 / d3 ≤ angle r sigma d3 ∧ angle r sigma d3 ≤ hi * d1 / d3 ∧ hi * d1 / d3 - lo * d1 / d3 = (hi - lo) * d1 / d3 := sorry

theorem evolution_closed_form_challenge :
    ∀ {sStar gain s0 r d : Rat} (_hd : 0 < d),
    ∀ n : Nat, widthIter sStar gain s0 n - sStar = powR (1 - gain) n * (s0 - sStar) ∧ angle r (widthIter sStar gain s0 n) d = (r + sStar) / d + powR (1 - gain) n * (s0 - sStar) / d ∧ widthIter sStar gain sStar n = sStar := sorry

theorem angle_accumulation_challenge :
    ∀ {r d sStar gain s0 : Rat} ,
    ∀ n : Nat, angleAccum r d sStar gain s0 n = (n : Rat) * ((r + sStar) / d) + ((s0 - sStar) / d) * geomSum (1 - gain) n ∧ angleAccum r d sStar 0 s0 n = (n : Rat) * angle r s0 d := sorry

theorem tolerance_attainment_challenge :
    ∀ {r d sStar gain s0 eps : Rat} (hd : 0 < d) (h0 : 0 < gain) (h2 : gain < 2) (heps : 0 < eps),
    ∃ n : Nat, absR (widthIter sStar gain s0 n - sStar) < eps ∧ absR (angle r (widthIter sStar gain s0 n) d - angle r sStar d) < eps / d ∧ ∀ m : Nat, absR (widthIter sStar gain s0 (n + m) - sStar) < eps := sorry

theorem finite_arrival_obstruction_challenge :
    ∀ {target gain x : Rat} {n : Nat} (hn : 0 < n),
    (widthIter target gain x n = target ↔ gain = 1 ∨ x = target) ∧ widthIter target 1 x 1 = target ∧ widthIter target gain target n = target := sorry

theorem driven_attainment_challenge :
    ∀ {r d theta sStar gain target : Rat} {n : Nat} (_hr : 0 < r) (hd : 0 < d) (_ht : 0 < theta) (hG : geomSum (1 - gain) n ≠ 0),
    angle r (recoveredWidth r d theta) d = theta ∧ (∀ s : Rat, angle r s d = theta → s = recoveredWidth r d theta) ∧ angle r (theta * d - r) d = theta ∧ (∀ x y : Rat, x ≠ sStar → ∃ g : Rat, x + g * (sStar - x) = y ∧ ∀ g' : Rat, x + g' * (sStar - x) = y → g' = g) ∧ (∃ a : Rat, angleAccum r d sStar gain a n = target ∧ ∀ a' : Rat, angleAccum r d sStar gain a' n = target → a' = a) := sorry

theorem gain_regimes_challenge :
    ∀ {target gain x : Rat} ,
    widthIter target 0 x 1 = x ∧ widthIter target 1 x 1 = target ∧ widthIter target 2 x 1 - target = -(x - target) ∧ (0 < gain → gain < 1 → x ≠ target → absR (widthIter target gain x 1 - target) < absR (x - target)) ∧ (gain < 0 ∨ 2 < gain → x ≠ target → absR (x - target) < absR (widthIter target gain x 1 - target)) := sorry

theorem width_scaling_regimes_challenge :
    ∀ {r sigma d t : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d) (ht : 0 < t),
    angle (t * r) (t * sigma) (t * d) = angle r sigma d ∧ angle r sigma d = angle (r + sigma) 0 d ∧ biasFrac r r = 1 / 2 ∧ biasFrac r sigma < 1 ∧ angle r r d = 2 * sharpAngle r d := sorry

theorem ratio_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ r sigma d1 d2 : Rat, 0 < r → 0 ≤ sigma → 0 < d1 → 0 < d2 → f (angle r sigma d1 / angle r sigma d2) = sigma) ∧ (¬ ∃ f : Rat → Rat, ∀ r sigma d : Rat, 0 < r → 0 ≤ sigma → 0 < d → f (angle r sigma d) = sigma) := sorry

theorem falsification_kill_criteria_challenge :
    ∀ {r sigma s1 s2 d d1 d2 d3 : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d) (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3) (hwidth : s1 < s2) (hdist : d1 < d2),
    ¬ angle r s2 d ≤ angle r s1 d ∧ ¬ angle r sigma d1 ≤ angle r sigma d2 ∧ ¬ d ≤ inferredDist r sigma d ∧ ¬ angle r sigma d ≤ sharpAngle r d ∧ (angle r sigma d1 / angle r sigma d2) * (angle r sigma d2 / angle r sigma d3) * (angle r sigma d3 / angle r sigma d1) = 1 := sorry

theorem capstone_acoustic_ruler_interface_challenge :
    ∀ {r sigma d : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d),
    sharpAngle r d < angle r sigma d ∧ angle r sigma d - sharpAngle r d = sigma / d ∧ recoveredWidth r d (angle r sigma d) = sigma ∧ inferredDist r sigma d < d ∧ biasFrac r sigma < 1 := sorry

