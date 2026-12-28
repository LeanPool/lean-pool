/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.StefanFrontInterface.Attainment
public import LeanPool.StefanFrontInterface.Basic
public import LeanPool.StefanFrontInterface.Evolution
public import LeanPool.StefanFrontInterface.Falsification
public import LeanPool.StefanFrontInterface.Interval
public import LeanPool.StefanFrontInterface.Regimes

/-! Exercises for the checked interface theorems. -/

open LeanPool.StefanFrontInterface

challenge_pair

public theorem exercise_front_profile_exact :
    ∀ {L q H s0 : Rat} (_hL : 0 < L) (_hq : 0 < q) (_hH : 0 < H) (_hs0 :
    0 ≤ s0) (_hlt : s0 < H), 0 < stepWidth L q ∧ 0 < critHeat L H s0 ∧ 0
    < remaining H s0 ∧ meltFrac H s0 < 1 ∧ 0 ≤ meltFrac H s0 ∧ L *
    stepWidth L q = q ∧ meltFrac H s0 + remaining H s0 / H = 1 ∧
    recoveredHeat L s0 H = critHeat L H s0 ∧ frontAt L q s0 1 = s0 +
    stepWidth L q ∧ heatAt q 1 = q :=
  front_profile_exact

public theorem exercise_derived_front_law :
    ∀ {L q H s0 s x : Rat} (_hL : L ≠ 0) (_hH : H ≠ 0), (L * x = q ↔ x =
    stepWidth L q) ∧ L * (frontStep L q s - s) = q ∧ recoveredHeat L s0
    (frontStep L q s) = recoveredHeat L s0 s + q ∧ meltFrac H s +
    remaining H s / H = 1 ∧ recoveredHeat L s0 (s0 + q / L) = q ∧ s0 +
    recoveredHeat L s0 s / L = s :=
  derived_front_law

public theorem exercise_threshold_regime_exact :
    ∀ {H s : Rat} (_hH : 0 < H), (s < H ↔ meltFrac H s < 1) ∧ (s < H ↔ 0
    < remaining H s) ∧ (s = H ↔ meltFrac H s = 1) ∧ (s = H ↔ remaining H
    s = 0) ∧ (H < s ↔ 1 < meltFrac H s) ∧ (H < s ↔ remaining H s < 0) :=
  threshold_regime_exact

public theorem exercise_width_flips_meltthrough :
    ∀ {L H s0 s1 s2 : Rat} (_hL : 0 < L) (_hH : 0 < H) (_h1 : s1 < H)
    (_h2 : H < s2), 0 < remaining H s1 ∧ remaining H s2 < 0 ∧ meltFrac H
    s1 < 1 ∧ 1 < meltFrac H s2 ∧ recoveredHeat L s0 s1 < critHeat L H s0
    ∧ critHeat L H s0 < recoveredHeat L s0 s2 ∧ meltFrac H H = 1 ∧
    remaining H H = 0 :=
  width_flips_meltthrough

public theorem exercise_cross_readout_consistency :
    ∀ {L1 L2 q H s0 : Rat} (_h1 : 0 < L1) (_h2 : 0 < L2) (_hq : 0 < q)
    (_hH : 0 < H), L1 * stepWidth L1 q = L2 * stepWidth L2 q ∧
    recoveredLatent q (stepWidth L1 q) = L1 ∧ recoveredLatent q
    (stepWidth L2 q) = L2 ∧ (L1 < L2 → stepWidth L2 q < stepWidth L1 q)
    ∧ critHeat L1 H s0 / L1 = critHeat L2 H s0 / L2 ∧ meltFrac H s0 +
    remaining H s0 / H = 1 :=
  cross_readout_consistency

public theorem exercise_width_identification :
    ∀ {L q H s0 s t : Rat} (_hL : L ≠ 0) (_hH : H ≠ 0) (_hq : q ≠ 0),
    (recoveredHeat L s0 s = t ↔ s = s0 + t / L) ∧ (meltFrac H s = t ↔ s
    = t * H) ∧ recoveredLatent q (stepWidth L q) = L ∧ (stepWidth L q =
    t → t ≠ 0 → recoveredLatent q t = L) ∧ s0 + recoveredHeat L s0 s / L
    = s :=
  width_identification

public theorem exercise_interval_readout_bounds :
    ∀ {L H s0 lo hi : Rat} (_hL : 0 < L) (_hH : 0 < H) (_hs0 : s0 ≤ H)
    (_hlohi : lo ≤ hi) (_hhi0 : 0 ≤ hi) (_hloc : lo ≤ critHeat L H s0),
    (∀ t : Rat, lo ≤ t → t ≤ hi → 0 ≤ t → t ≤ critHeat L H s0 → max s0
    (widthOfHeat L s0 lo) ≤ widthOfHeat L s0 t ∧ widthOfHeat L s0 t ≤
    min H (widthOfHeat L s0 hi)) ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 ≤ t ∧
    t ≤ critHeat L H s0 ∧ widthOfHeat L s0 t = max s0 (widthOfHeat L s0
    lo)) ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 ≤ t ∧ t ≤ critHeat L H s0 ∧
    widthOfHeat L s0 t = min H (widthOfHeat L s0 hi)) ∧ (∀ w : Rat, max
    s0 (widthOfHeat L s0 lo) ≤ w → w ≤ min H (widthOfHeat L s0 hi) → ∃ t
    : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 ≤ t ∧ t ≤ critHeat L H s0 ∧ widthOfHeat L
    s0 t = w) :=
  interval_readout_bounds

public theorem exercise_interval_width_bounds :
    ∀ {L H s0 a b s : Rat} (_hL : 0 < L) (_hH : 0 < H) (_ha : a ≤ s)
    (_hb : s ≤ b), remaining H b ≤ remaining H s ∧ remaining H s ≤
    remaining H a ∧ meltFrac H a ≤ meltFrac H s ∧ meltFrac H s ≤
    meltFrac H b ∧ recoveredHeat L s0 a ≤ recoveredHeat L s0 s ∧
    recoveredHeat L s0 s ≤ recoveredHeat L s0 b ∧ (b < H → 0 < remaining
    H s) ∧ (H < a → remaining H s < 0) :=
  interval_width_bounds

public theorem exercise_interval_common_width :
    ∀ {L1 L2 s0 w lo1 hi1 lo2 hi2 : Rat} (_h1 : 0 < L1) (_h2 : 0 < L2)
    (_hw1 : widthOfHeat L1 s0 lo1 ≤ w) (_hw2 : w ≤ widthOfHeat L1 s0
    hi1) (_hw3 : widthOfHeat L2 s0 lo2 ≤ w) (_hw4 : w ≤ widthOfHeat L2
    s0 hi2), max (widthOfHeat L1 s0 lo1) (widthOfHeat L2 s0 lo2) ≤ min
    (widthOfHeat L1 s0 hi1) (widthOfHeat L2 s0 hi2) ∧ ¬ (widthOfHeat L1
    s0 hi1 < widthOfHeat L2 s0 lo2) ∧ ¬ (widthOfHeat L2 s0 hi2 <
    widthOfHeat L1 s0 lo1) ∧ recoveredHeat L1 s0 w / L1 = recoveredHeat
    L2 s0 w / L2 :=
  interval_common_width

public theorem exercise_front_evolution :
    ∀ {L q H s0 : Rat} (_hL : 0 < L) (_hq : 0 < q) (_hH : 0 < H) (_hlt :
    s0 < H), (∀ n : Nat, frontAt L q s0 n = s0 + n * stepWidth L q) ∧ (∀
    n : Nat, recoveredHeat L s0 (frontAt L q s0 n) = heatAt q n) ∧ (∀ n
    : Nat, frontAt L q s0 n < frontAt L q s0 (n + 1)) ∧ (∃ n : Nat, H <
    frontAt L q s0 n ∧ ∀ m : Nat, n ≤ m → H < frontAt L q s0 m ∧
    remaining H (frontAt L q s0 m) < 0 ∧ 1 < meltFrac H (frontAt L q s0
    m)) ∧ (∀ n : Nat, frontAt L q s0 n < H → heatAt q n < critHeat L H
    s0) :=
  front_evolution

public theorem exercise_direction_evolution :
    ∀ {L q H s0 bound : Rat} (_hL : 0 < L) (_hH : 0 < H) (_hlt : s0 <
    H), (q = 0 → ∀ n : Nat, frontAt L q s0 n = s0) ∧ (q < 0 → ∃ n : Nat,
    frontAt L q s0 n < bound ∧ ∀ m : Nat, n ≤ m → frontAt L q s0 m <
    bound) ∧ (q ≤ 0 → ∀ n : Nat, frontAt L q s0 n ≤ s0) ∧ (q ≤ 0 → ∀ n :
    Nat, frontAt L q s0 n < H) ∧ (0 < q → ∃ n : Nat, H < frontAt L q s0
    n) :=
  direction_evolution

public theorem exercise_accumulation_exact :
    ∀ {L q s0 : Rat} (_hL : L ≠ 0), (∀ n : Nat, heatAt q n = n * q) ∧ (∀
    n : Nat, accumFront L q s0 n = n * s0 + stepWidth L q * tri n) ∧ (∀
    n : Nat, 2 * tri n = n * (n - 1)) ∧ (∀ n : Nat, recoveredHeat L s0
    (frontAt L q s0 n) = heatAt q n) ∧ (∀ n : Nat, heatAt q (n + 1) -
    heatAt q n = q) ∧ (∀ n : Nat, frontAt L q s0 (n + 1) - frontAt L q
    s0 n = stepWidth L q) :=
  accumulation_exact

public theorem exercise_tolerance_attainment :
    ∀ {L q H s0 bound eps : Rat} (_hL : 0 < L) (_heps : 0 < eps),
    (0 < q → ∃ n : Nat, bound < frontAt L q s0 n)
      ∧ (0 < q → s0 ≤ H → stepWidth L q < eps → ∃ n : Nat,
        (∀ k < n, frontAt L q s0 k ≤ H) ∧ 0 ≤ frontAt L q s0 n - H ∧ frontAt L q s0 n - H < eps)
      ∧ (0 < q → ∃ n : Nat, bound < heatAt q n)
      ∧ (0 < q → ∃ L' : Rat, 0 < L' ∧ stepWidth L' q < eps)
      ∧ (q < 0 → ∃ n : Nat, frontAt L q s0 n < bound) :=
  tolerance_attainment


public theorem exercise_finite_arrival_obstruction :
    ∀ {L q H s0 : Rat} (_hL : 0 < L) (_hH : 0 < H), (∀ n : Nat, frontAt
    L q s0 n = H ↔ heatAt q n = critHeat L H s0) ∧ (∀ n : Nat, heatAt q
    n ≠ critHeat L H s0 → frontAt L q s0 n ≠ H) ∧ (stepWidth L q = 0 ↔ q
    = 0) ∧ (meltFrac H s0 = 1 ↔ s0 = H) ∧ (remaining H s0 = 0 ↔ s0 = H)
    ∧ (q = 0 → s0 ≠ H → ∀ n : Nat, frontAt L q s0 n ≠ H) :=
  finite_arrival_obstruction

public theorem exercise_driven_attainment :
    ∀ {L q H s0 target : Rat} (_hL : L ≠ 0) (_hH : H ≠ 0) (_hq : q ≠ 0)
    (_ht : target ≠ 0), (∃ t : Rat, widthOfHeat L s0 t = target ∧ ∀ t' :
    Rat, widthOfHeat L s0 t' = target → t' = t) ∧ (∃ s : Rat, meltFrac H
    s = target ∧ ∀ s' : Rat, meltFrac H s' = target → s' = s) ∧ (∃ s :
    Rat, remaining H s = target ∧ ∀ s' : Rat, remaining H s' = target →
    s' = s) ∧ (∃ L' : Rat, L' ≠ 0 ∧ stepWidth L' q = target ∧ ∀ L'' :
    Rat, L'' ≠ 0 → stepWidth L'' q = target → L'' = L') ∧ widthOfHeat L
    s0 (critHeat L H s0) = H :=
  driven_attainment

public theorem exercise_admissible_regimes :
    ∀ {L q H s0 x : Rat} (_hL : 0 < L) (_hH : 0 < H), (0
    < stepWidth L q ↔ 0 < q) ∧ (stepWidth L q = 0 ↔ q = 0) ∧ (stepWidth
    L q < 0 ↔ q < 0) ∧ (q ≠ 0 → ¬ ((0 : Rat) * x = q)) ∧ ((0 : Rat) * x
    = 0) ∧ (0 < q → ∃ n : Nat, H < frontAt L q s0 n) ∧
    (s0 < H → q ≤ 0 → ∀ n : Nat, frontAt L q s0 n < H) ∧ (s0 < H → 0 < critHeat L H s0) ∧ (H ≤ s0 →
    remaining H s0 ≤ 0 ∧ 1 ≤ meltFrac H s0) :=
  admissible_regimes

public theorem exercise_scaling_regimes :
    ∀ {L q H s0 c : Rat} (_hc : c ≠ 0) (_hL : L ≠ 0), stepWidth (c * L)
    (c * q) = stepWidth L q ∧ stepWidth L (c * q) = c * stepWidth L q ∧
    stepWidth (c * L) q = stepWidth L q / c ∧ meltFrac (c * H) (c * s0)
    = meltFrac H s0 ∧ remaining (c * H) (c * s0) = c * remaining H s0 ∧
    critHeat (c * L) H s0 = c * critHeat L H s0 ∧ (∀ n : Nat, frontAt (c
    * L) (c * q) s0 n = frontAt L q s0 n) ∧ stepWidth (L / 2) q = 2 *
    stepWidth L q ∧ stepWidth (2 * L) q = stepWidth L q / 2 :=
  scaling_regimes

public theorem exercise_degeneracy_obstruction :
    (stepWidth 1 1 = stepWidth 2 2 ∧ (1 : Rat) ≠ 2) ∧ (meltFrac 1 (1 /
    2) = meltFrac 2 1 ∧ (1 : Rat) ≠ 2) ∧ (recoveredHeat 1 0 2 =
    recoveredHeat 2 0 1 ∧ (2 : Rat) ≠ 1) ∧ (critHeat 1 2 0 = critHeat 2
    1 0 ∧ (2 : Rat) ≠ 1) ∧ (∀ L q : Rat, L ≠ 0 → q ≠ 0 → stepWidth (2 *
    L) (2 * q) = stepWidth L q) :=
  degeneracy_obstruction

public theorem exercise_falsification_kill_criteria :
    ∀ {L q H s0 s t : Rat} (_hL : 0 < L) (_hH : 0 < H), (q ≤ 0 →
    stepWidth L q ≤ 0) ∧ (t < critHeat L H s0 → widthOfHeat L s0 t < H)
    ∧ (s ≤ H → meltFrac H s ≤ 1) ∧ (s < H → meltFrac H s < 1 ∧ 0 <
    remaining H s) ∧ (recoveredHeat L s0 s ≠ t → widthOfHeat L s0 t ≠ s)
    ∧ (∀ n : Nat, recoveredHeat L s0 (frontAt L q s0 n) = heatAt q n) ∧
    (q = 0 → ∀ n : Nat, frontAt L q s0 n = s0) ∧ (H < s → 1 < meltFrac H
    s ∧ remaining H s < 0) :=
  falsification_kill_criteria

public theorem exercise_capstone_stefan_front :
    ∀ {L q H s0 : Rat} (_hL : 0 < L) (_hq : 0 < q) (_hH : 0 < H) (_hlt :
    s0 < H), (∀ x : Rat, L * x = q ↔ x = stepWidth L q) ∧ (∀ n : Nat,
    recoveredHeat L s0 (frontAt L q s0 n) = heatAt q n) ∧ meltFrac H s0
    < 1 ∧ 0 < remaining H s0 ∧ (∃ n : Nat, H < frontAt L q s0 n ∧
    remaining H (frontAt L q s0 n) < 0) ∧ widthOfHeat L s0 (critHeat L H
    s0) = H ∧ stepWidth (2 * L) (2 * q) = stepWidth L q ∧ stepWidth 1 1
    = stepWidth 2 2 :=
  capstone_stefan_front

public theorem exercise_scheduled_first_passage :
    ∀ {L H s0 : Rat} (_hL : 0 < L) (input : Nat → Rat)
    (_nonnegative : ∀ k, 0 ≤ input k) (n : Nat),
    ((∀ k ≤ n, scheduledFront L s0 input k < H) ∧ H ≤ scheduledFront L s0 input (n + 1)) ↔
      scheduledHeat input n < critHeat L H s0 ∧ critHeat L H s0 ≤ scheduledHeat input (n + 1) :=
  scheduled_first_passage

public theorem exercise_joint_width_observations :
    ∀ {L s0 lowerFirst upperFirst lowerSecond upperSecond lowerPulse upperPulse : Rat}
    (_hL : 0 < L) (_observeOrder : lowerSecond ≤ upperSecond)
    (_pulseRange : 0 ≤ lowerPulse ∧ lowerPulse ≤ upperPulse),
    (∃ first pulse : Rat, 0 ≤ first ∧ lowerPulse ≤ pulse ∧ pulse ≤ upperPulse ∧
      lowerFirst ≤ widthOfHeat L s0 first ∧ widthOfHeat L s0 first ≤ upperFirst ∧
      lowerSecond ≤ widthOfHeat L s0 (first + pulse) ∧
      widthOfHeat L s0 (first + pulse) ≤ upperSecond) ↔
    max 0 (max (recoveredHeat L s0 lowerFirst) (recoveredHeat L s0 lowerSecond - upperPulse)) ≤
      min (recoveredHeat L s0 upperFirst) (recoveredHeat L s0 upperSecond - lowerPulse) :=
  joint_width_observations

public theorem exercise_latentHeat_separated_observations :
    ∀ {L s0 lowerFirst upperFirst lowerSecond upperSecond lowerPulse upperPulse : Rat}
    (_hL : 0 < L) (_firstOrder : max s0 lowerFirst ≤ upperFirst)
    (_separated : upperFirst < lowerSecond) (_observeOrder : lowerSecond ≤ upperSecond)
    (_pulseRange : 0 ≤ lowerPulse ∧ lowerPulse ≤ upperPulse),
    (∃ first pulse : Rat, 0 ≤ first ∧ lowerPulse ≤ pulse ∧ pulse ≤ upperPulse ∧
      lowerFirst ≤ widthOfHeat L s0 first ∧ widthOfHeat L s0 first ≤ upperFirst ∧
      lowerSecond ≤ widthOfHeat L s0 (first + pulse) ∧
      widthOfHeat L s0 (first + pulse) ≤ upperSecond) ↔
    lowerPulse / (upperSecond - max s0 lowerFirst) ≤ L ∧
      L ≤ upperPulse / (lowerSecond - upperFirst) :=
  latentHeat_separated_observations

public theorem exercise_positive_advance_feasible :
    ∀ {q target : Rat} (_hq : 0 < q),
    (∃ L : Rat, 0 < L ∧ stepWidth L q = target) ↔ 0 < target :=
  positive_advance_feasible
