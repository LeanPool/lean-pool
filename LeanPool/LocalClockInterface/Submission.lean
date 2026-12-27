/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.LocalClockInterface.Attainment
public import LeanPool.LocalClockInterface.Basic
public import LeanPool.LocalClockInterface.Evolution
public import LeanPool.LocalClockInterface.Falsification
public import LeanPool.LocalClockInterface.Observations
public import LeanPool.LocalClockInterface.Regimes

open LeanPool.LocalClockInterface

challenge_pair


public theorem rate_softening_challenge :
    ∀ {u H sigma : Rat} (_hu : 0 < u) (_hH : 0 < H)
    (_hs : 0 < sigma),
    effDepth u H sigma < u
      ∧ sharpRateSq u < rateSq u H sigma
      ∧ rateSq u H sigma - sharpRateSq u
        = u * hesitance H sigma
      ∧ 1 - rateSq u H sigma = effDepth u H sigma
      ∧ effDepth u H sigma
        = u * (1 - hesitance H sigma)
      ∧ 0 < hesitance H sigma
      ∧ hesitance H sigma < 1
      ∧ rateSq u H sigma < 1 := rate_softening

public theorem depth_ordering_challenge :
    ∀ {u1 u2 H H2 s1 s2 : Rat} (_hu1 : 0 < u1)
    (_hH : 0 < H) (_hs1 : 0 < s1) (_hdepth : u1 < u2)
    (_hwidth : s1 < s2) (_hscale : H < H2),
    rateSq u2 H s1 < rateSq u1 H s1
      ∧ rateSq u1 H s1 < rateSq u1 H s2
      ∧ rateSq u1 H2 s1 < rateSq u1 H s1
      ∧ effDepth u1 H s1 < effDepth u2 H s1
      ∧ hesitance H s1 < hesitance H s2
      ∧ hesitance H2 s1 < hesitance H s1
      ∧ (rateSq u1 H s1 = rateSq u2 H s1 ↔ u1 = u2) := depth_ordering

public theorem redshift_ratio_challenge :
    ∀ {deep shallow H sigma : Rat} (_hdeep : 0 < deep)
    (_hshallow : 0 ≤ shallow) (_hH : 0 < H)
    (_hs : 0 < sigma) (_h : shallow < deep)
    (_hr : 0 < rateSq deep H sigma)
    (_hsharp : 0 < sharpRateSq deep),
    redshiftSq deep shallow H sigma
        = rateSq shallow H sigma
          / rateSq deep H sigma
      ∧ 1 < redshiftSq deep shallow H sigma
      ∧ redshiftSq deep shallow H sigma
          * redshiftSq shallow deep H sigma = 1
      ∧ redshiftSq deep shallow H sigma
          < sharpRateSq shallow / sharpRateSq deep
      ∧ rateSq deep H sigma < rateSq shallow H sigma := redshift_ratio

public theorem three_clock_closure_challenge :
    ∀ {u1 u2 u3 H sigma : Rat} (_hu1 : 0 < u1)
    (_hu2 : 0 < u2) (_hu3 : 0 < u3) (_hH : 0 < H)
    (_hs : 0 ≤ sigma)
    (_h1 : rateSq u1 H sigma ≠ 0)
    (_h2 : rateSq u2 H sigma ≠ 0)
    (_h3 : rateSq u3 H sigma ≠ 0),
    redshiftSq u1 u2 H sigma
        * redshiftSq u2 u3 H sigma
        * redshiftSq u3 u1 H sigma = 1
      ∧ (1 - rateSq u1 H sigma)
          / (1 - rateSq u2 H sigma) = u1 / u2
      ∧ (1 - rateSq u2 H sigma)
          / (1 - rateSq u3 H sigma) = u2 / u3
      ∧ ((1 - rateSq u1 H sigma)
          / (1 - rateSq u2 H sigma))
        * ((1 - rateSq u2 H sigma)
          / (1 - rateSq u3 H sigma))
        * ((1 - rateSq u3 H sigma)
          / (1 - rateSq u1 H sigma)) = 1 := three_clock_closure

public theorem width_identification_challenge :
    ∀ {u H r : Rat} (_hu : 0 < u) (_hH : 0 < H)
    (_hr : r < 1) (_hpos : 0 ≤ recoveredSigma u H r),
    rateSq u H (recoveredSigma u H r) = r
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
        rateSq u H sigma = r →
        sigma = recoveredSigma u H r)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
        recoveredSigma u H (rateSq u H sigma)
          = sigma)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
        recoveredDepth H sigma (rateSq u H sigma)
          = u) := width_identification

public theorem horizon_threshold_challenge :
    ∀ {u H sigma : Rat} (_hu : 1 < u) (_hH : 0 < H)
    (_hs : 0 ≤ sigma),
    (0 < rateSq u H sigma ↔ H * (u - 1) < sigma)
      ∧ (rateSq u H sigma = 0
        ↔ sigma = H * (u - 1))
      ∧ (rateSq u H sigma < 0
        ↔ sigma < H * (u - 1))
      ∧ sharpRateSq u < 0
      ∧ 0 < H * (u - 1)
      ∧ rateSq u H (H * (u - 1) + H) > 0 := horizon_threshold

public theorem evolution_closed_form_challenge :
    ∀ {u H sigma dStar gain : Rat} (_hH : 0 < H)
    (_hs : 0 ≤ sigma) (n : Nat),
    relaxIter dStar gain (effDepth u H sigma) n
        = dStar + powR (1 - gain) n
          * (effDepth u H sigma - dStar)
      ∧ relaxIter dStar gain (effDepth u H sigma) n
          - dStar
        = powR (1 - gain) n
          * (effDepth u H sigma - dStar)
      ∧ 1 - relaxIter dStar gain (effDepth u H sigma) n
        = (1 - dStar) - powR (1 - gain) n
          * (effDepth u H sigma - dStar)
      ∧ relaxIter dStar gain dStar n = dStar
      ∧ rateSq u H sigma
        = 1 - effDepth u H sigma := evolution_closed_form

public theorem phase_accumulation_challenge :
    ∀ {a b dStar gain : Rat} (n : Nat),
    phase a dStar gain n
        = (n : Rat) * (1 - dStar)
          - (a - dStar) * geomSum (1 - gain) n
      ∧ phase a dStar gain n - phase b dStar gain n
        = -(a - b) * geomSum (1 - gain) n
      ∧ phase a dStar 0 n = (n : Rat) * (1 - a)
      ∧ phase a dStar 1 (n + 1)
        = (1 - a) + (n : Rat) * (1 - dStar)
      ∧ phase a dStar gain (n + 1)
        = phase a dStar gain n
          + (1 - relaxIter dStar gain a n) := phase_accumulation

public theorem tolerance_attainment_challenge :
    ∀ {dStar gain d0 eps : Rat} (_h0 : 0 < gain)
    (_h2 : gain < 2) (_heps : 0 < eps),
    ∃ n : Nat,
      absR (relaxIter dStar gain d0 n - dStar) < eps
      ∧ absR ((1 - relaxIter dStar gain d0 n)
          - (1 - dStar)) < eps
      ∧ ∀ m : Nat,
        absR (relaxIter dStar gain d0 (n + m) - dStar)
          < eps := tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {target gain x : Rat} {n : Nat} (_hn : 0 < n),
    (relaxIter target gain x n = target
      ↔ gain = 1 ∨ x = target)
    ∧ relaxIter target 1 x 1 = target
    ∧ relaxIter target gain target n = target := finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {u H sigma r target dStar gain : Rat} {n : Nat}
    (_hu : 0 < u) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hr : r < 1) (_hpos : 0 ≤ recoveredSigma u H r)
    (_hG : geomSum (1 - gain) n ≠ 0),
    rateSq u H (recoveredSigma u H r) = r
      ∧ (∀ s : Rat, 0 ≤ s → rateSq u H s = r →
        s = recoveredSigma u H r)
      ∧ rateSq (recoveredDepth H sigma r) H sigma = r
      ∧ (∀ v : Rat,
        rateSq v H sigma = r →
        v = recoveredDepth H sigma r)
      ∧ (∀ x y : Rat, x ≠ dStar →
        ∃ g : Rat, x + g * (dStar - x) = y
          ∧ ∀ g' : Rat,
            x + g' * (dStar - x) = y → g' = g)
      ∧ (∃ a : Rat, phase a dStar gain n = target
        ∧ ∀ a' : Rat,
          phase a' dStar gain n = target → a' = a) := driven_attainment

public theorem gain_regimes_challenge :
    ∀ {target gain x : Rat} (_hx : x ≠ target),
    (gain = 0 → relaxIter target gain x 1 = x)
      ∧ (0 < gain ∧ gain < 1 →
        (relaxIter target gain x 1 - target)
            * (x - target) > 0
        ∧ absR (relaxIter target gain x 1 - target)
          < absR (x - target))
      ∧ (gain = 1 →
        relaxIter target gain x 1 = target)
      ∧ (1 < gain ∧ gain < 2 →
        (relaxIter target gain x 1 - target)
            * (x - target) < 0
        ∧ absR (relaxIter target gain x 1 - target)
          < absR (x - target))
      ∧ (gain = 2 →
        relaxIter target gain x 1 - target
          = -(x - target))
      ∧ (gain < 0 ∨ 2 < gain →
        absR (x - target)
          < absR (relaxIter target gain x 1
            - target)) := gain_regimes

public theorem width_scaling_regimes_challenge :
    ∀ {u H sigma t s2 : Rat} (_hH : 0 < H)
    (_hs : 0 ≤ sigma) (_ht : 0 < t) (_hwidth : sigma < s2),
    hesitance (t * H) (t * sigma) = hesitance H sigma
      ∧ effDepth u (t * H) (t * sigma)
        = effDepth u H sigma
      ∧ rateSq u (t * H) (t * sigma)
        = rateSq u H sigma
      ∧ hesitance H H = 1 / 2
      ∧ effDepth u H H = u / 2
      ∧ hesitance H sigma < hesitance H s2
      ∧ hesitance H s2 < 1
      ∧ effDepth (2 * u) H sigma
        = 2 * effDepth u H sigma
      ∧ (H * (u - 1) < sigma → 0 < rateSq u H sigma)
      ∧ (sigma < H * (u - 1) → rateSq u H sigma < 0) := width_scaling_regimes

public theorem ratio_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ u1 u2 H sigma : Rat,
      0 < u2 → 0 < H → 0 ≤ sigma →
      f ((1 - rateSq u1 H sigma)
        / (1 - rateSq u2 H sigma)) = sigma)
    ∧ (¬ ∃ f : Rat → Rat, ∀ u H sigma : Rat,
      0 < H → 0 ≤ sigma →
      f (rateSq u H sigma) = sigma)
    ∧ (¬ ∃ f : Rat → Rat, ∀ u H sigma : Rat,
      0 < H → 0 ≤ sigma →
      f (rateSq u H sigma) = u)
    ∧ (∀ u H sigma t : Rat, 0 < t → 0 < H →
      0 ≤ sigma →
      rateSq u (t * H) (t * sigma)
        = rateSq u H sigma) := ratio_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {u1 u2 u3 H sigma s2 a b dStar gain : Rat}
    {n : Nat} (_hu1 : 0 < u1) (_hu2 : 0 < u2)
    (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hdepth : u1 < u2) (_hwidth : sigma < s2)
    (_h1 : rateSq u1 H sigma ≠ 0)
    (_h2 : rateSq u2 H sigma ≠ 0)
    (_h3 : rateSq u3 H sigma ≠ 0)
    (_hphase : b < a)
    (_hG : 0 < geomSum (1 - gain) n),
    (¬ rateSq u1 H sigma ≤ rateSq u2 H sigma)
      ∧ (¬ rateSq u1 H s2 ≤ rateSq u1 H sigma)
      ∧ (¬ (1 - rateSq u1 H sigma)
          / (1 - rateSq u2 H sigma) ≠ u1 / u2)
      ∧ (¬ redshiftSq u1 u2 H sigma
          * redshiftSq u2 u3 H sigma
          * redshiftSq u3 u1 H sigma ≠ 1)
      ∧ (sigma ≤ H * (u2 - 1) →
        ¬ 0 < rateSq u2 H sigma)
      ∧ phase a dStar gain n
        < phase b dStar gain n := falsification_kill_criteria

public theorem capstone_local_clock_interface_challenge :
    ∀ {deep shallow H sigma eps : Rat}
    (_hshallow : 0 < shallow)
    (_hH : 0 < H) (_hs : 0 < sigma)
    (_h : shallow < deep)
    (_hr : 0 < rateSq deep H sigma)
    (_hsharp : 0 < sharpRateSq deep)
    (_heps : 0 < eps),
    sharpRateSq deep < rateSq deep H sigma
      ∧ rateSq deep H sigma < rateSq shallow H sigma
      ∧ 1 < redshiftSq deep shallow H sigma
      ∧ redshiftSq deep shallow H sigma
        < sharpRateSq shallow / sharpRateSq deep
      ∧ (∀ thresholdDepth : Rat, 1 < thresholdDepth →
        0 < H * (thresholdDepth - 1) ∧
          (0 < rateSq thresholdDepth H sigma ↔ H * (thresholdDepth - 1) < sigma))
      ∧ recoveredSigma deep H
          (rateSq deep H sigma) = sigma
      ∧ (∃ n : Nat,
        absR (relaxIter (effDepth shallow H sigma)
            (1 / 2) (effDepth deep H sigma) n
          - effDepth shallow H sigma) < eps)
      ∧ (¬ ∃ f : Rat → Rat, ∀ u1 u2 H' s' : Rat,
        0 < u2 → 0 < H' → 0 ≤ s' →
        f ((1 - rateSq u1 H' s')
          / (1 - rateSq u2 H' s')) = s') := capstone_local_clock_interface

public theorem widthFromRedshift_eq_challenge :
    ∀ {deep shallow H sigma ratio : Rat} (_hH : 0 < H)
      (_hs : 0 ≤ sigma) (_hdepth : shallow < deep) (_hr : 0 < rateSq deep H sigma)
      (_hread : redshiftSq deep shallow H sigma = ratio),
    1 < ratio ∧ widthFromRedshift deep shallow H ratio = sigma := widthFromRedshift_eq

public theorem all_clock_samples_positive_iff_challenge :
    ∀ {depth H sigma target gain : Rat} (_hH : 0 < H)
      (_hs : 0 ≤ sigma) (_hg : 0 < gain) (_hg2 : gain < 2),
    (∀ n : Nat, 0 < 1 - relaxIter target gain (effDepth depth H sigma) n) ↔
      H * (depth - 1) < sigma ∧
        if gain < 1 then target ≤ 1
        else relaxIter target gain (effDepth depth H sigma) 1 < 1 :=
  all_clock_samples_positive_iff
