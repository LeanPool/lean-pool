/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.GravitationalWaveEchoInterface.Attainment
public import LeanPool.GravitationalWaveEchoInterface.Basic
public import LeanPool.GravitationalWaveEchoInterface.Evolution
public import LeanPool.GravitationalWaveEchoInterface.Falsification
public import LeanPool.GravitationalWaveEchoInterface.Observation
public import LeanPool.GravitationalWaveEchoInterface.Regimes

open LeanPool.GravitationalWaveEchoInterface

challenge_pair

public theorem reflection_bounds_sign_challenge :
    ∀ {p q : Rat} (_hp : 0 < p) (_hq : 0 < q), -1 < reflect p q ∧ reflect p q < 1 ∧ absR (reflect p q) < 1 ∧ (0 < reflect p q ↔ p < q) ∧ (reflect p q < 0 ↔ q < p) ∧ (reflect p q = 0 ↔ p = q) ∧ reflect q p = - reflect p q := reflection_bounds_sign

public theorem energy_partition_transmission_challenge :
    ∀ {p q : Rat} (_hp : 0 < p) (_hq : 0 < q), reflect p q * reflect p q + transmit p q = 1 ∧ 0 < transmit p q ∧ transmit p q ≤ 1 ∧ (transmit p q = 1 ↔ p = q) ∧ (1 + reflect p q) / (1 - reflect p q) = q / p := energy_partition_transmission

public theorem echo_train_closed_form_challenge :
    ∀ (A E R : Rat) (n : Nat), echoAmp A R 0 = A ∧ echoAmp A R (n + 1) = R * echoAmp A R n ∧ echoEnergy E R (n + 1) = (R * R) * echoEnergy E R n ∧ absR (echoAmp A R n) = absR A * powR (absR R) n := echo_train_closed_form

public theorem delay_arrival_identification_challenge :
    ∀ {t L c : Rat} (_hL : 0 < L) (_hc : 0 < c) (n : Nat), 0 < delay L c ∧ delay L c * c / 2 = L ∧ 2 * L / delay L c = c ∧ arrival t L c (n + 1) - arrival t L c n = delay L c ∧ arrival t L c n < arrival t L c (n + 1) := delay_arrival_identification

public theorem cavity_retention_bound_challenge :
    ∀ {p q u v : Rat} (_hp : 0 < p) (_hq : 0 < q) (_hu : 0 < u) (_hv : 0 < v), absR (retention (reflect p q) (reflect u v)) < 1 ∧ retention (reflect p q) (reflect u v) = reflect p q * reflect u v := cavity_retention_bound

public theorem cumulative_energy_bound_challenge :
    ∀ {E R : Rat} (_hE : 0 ≤ E) (_hR : absR R < 1) (n : Nat), 0 ≤ cumEnergy E R n ∧ cumEnergy E R n ≤ cumEnergy E R (n + 1) ∧ cumEnergy E R n ≤ E / (1 - R * R) := cumulative_energy_bound

public theorem coupled_evolution_closed_form_challenge :
    ∀ (R g target A w : Rat) (n : Nat), (evolve R g target A w n).1 = echoAmp A R n ∧ (evolve R g target A w n).2 = target + powR (1 - g) n * (w - target) ∧ absR ((evolve R g target A w n).2 - target) = powR (absR (1 - g)) n * absR (w - target) := coupled_evolution_closed_form

public theorem echo_width_attainment_tolerance_challenge :
    ∀ {A E R g target w eps : Rat} (_hR : absR R < 1) (_hg0 : 0 < g) (_hg2 : g < 2) (_heps : 0 < eps), (∃ n : Nat, absR (echoAmp A R n) < eps) ∧ (∃ n : Nat, absR (echoEnergy E R n) < eps) ∧ (∃ n : Nat, absR ((evolve R g target A w n).2 - target) < eps) := echo_width_attainment_tolerance

public theorem finite_arrival_obstruction_challenge :
    ∀ {A R g target w : Rat} {n : Nat}, (echoAmp A R n = 0 ↔ A = 0 ∨ (R = 0 ∧ 0 < n)) ∧ ((evolve R g target A w n).2 = target ↔ w = target ∨ (g = 1 ∧ 0 < n)) := finite_arrival_obstruction

public theorem driven_attainment_unique_challenge :
    ∀ {R A target w : Rat} (_hw : w ≠ target), R * A + (target - R * A) = target ∧ (∀ d : Rat, R * A + d = target → d = target - R * A) ∧ widthStep 1 target w = target ∧ (∀ g : Rat, widthStep g target w = target → g = 1) := driven_attainment_unique

public theorem retention_gain_regimes_challenge :
    ∀ {A R target w : Rat} (_hA : A ≠ 0) (n : Nat), echoAmp A 0 (n + 1) = 0 ∧ echoAmp A 1 n = A ∧ absR (echoAmp A (-1) n) = absR A ∧ (1 < absR R → absR (echoAmp A R n) < absR (echoAmp A R (n + 1))) ∧ (absR R < 1 → R ≠ 0 ∨ n = 0 → absR (echoAmp A R (n + 1)) < absR (echoAmp A R n)) ∧ (evolve R 1 target A w 1).2 = target ∧ (evolve R 0 target A w n).2 = w := retention_gain_regimes

public theorem identification_channels_challenge :
    ∀ {A E R L c : Rat} (_hA : A ≠ 0) (_hE : E ≠ 0) (_hc : c ≠ 0) (n : Nat) (_hR : R ≠ 0 ∨ n = 0), echoAmp A R (n + 1) / echoAmp A R n = R ∧ echoEnergy E R (n + 1) / echoEnergy E R n = R * R ∧ delay L c * c / 2 = L := identification_channels

public theorem energy_sign_obstruction_challenge :
    ∀ (E R : Rat) (n : Nat), echoEnergy E (-R) n = echoEnergy E R n ∧ ¬ ∃ f : Rat → Rat, ∀ x : Rat, f (x * x) = x := energy_sign_obstruction

public theorem delay_single_echo_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ L c : Rat, 0 < L → 0 < c → f (delay L c) = L) ∧ (¬ ∃ f : Rat → Rat, ∀ A R : Rat, A ≠ 0 → f (echoAmp A R 1) = R) ∧ ∀ {L c k : Rat}, k ≠ 0 → c ≠ 0 → delay (k * L) (k * c) = delay L c := delay_single_echo_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {p q A R : Rat} (_hp : 0 < p) (_hq : 0 < q) (_hA : A ≠ 0) (n : Nat), absR (reflect p q) < 1 ∧ (absR R < 1 → R ≠ 0 ∨ n = 0 → absR (echoAmp A R (n + 1)) < absR (echoAmp A R n)) ∧ echoEnergy A (-R) n = echoEnergy A R n ∧ (echoAmp A R n = 0 → R = 0 ∧ 0 < n) := falsification_kill_criteria

public theorem cavityWidth_lower_bound_challenge :
    ∀ {gain target initial lower : Rat} (_hgain : 0 ≤ gain)
    (_hgain_le : gain ≤ 1) (_htarget : lower ≤ target) (_hinitial : lower ≤ initial) (n : Nat),
    lower ≤ cavityWidth gain target initial n := cavityWidth_lower_bound

public theorem evolvingArrival_lt_next_challenge :
    ∀ {start speed gain target initial : Rat} (_hspeed : 0 < speed)
    (_hgain : 0 ≤ gain) (_hgain_le : gain ≤ 1) (_htarget : 0 < target) (_hinitial : 0 < initial)
    (n : Nat),
    evolvingArrival start speed gain target initial n <
      evolvingArrival start speed gain target initial (n + 1) := evolvingArrival_lt_next

public theorem echoSpacing_identifies_relaxation_challenge :
    ∀ {start speed gain target initial : Rat}
    (_hspeed : speed ≠ 0) (n : Nat)
    (_varies : echoSpacing start speed gain target initial (n + 1) ≠
      echoSpacing start speed gain target initial n),
    let spacing := echoSpacing start speed gain target initial
    cavityWidth gain target initial n = spacing n * speed / 2 ∧
      gain = 1 - (spacing (n + 2) - spacing (n + 1)) / (spacing (n + 1) - spacing n) ∧
      target = (spacing (n + 1) - (1 - gain) * spacing n) / gain * speed / 2 := echoSpacing_identifies_relaxation

public theorem echo_retention_ambiguity_challenge :
    reflect 1 3 ≠ reflect 1 2 ∧ reflect 3 9 ≠ reflect 2 14 ∧
      ∀ amplitude : Rat, ∀ n : Nat,
        echoAmp amplitude (retention (reflect 1 3) (reflect 3 9)) n =
          echoAmp amplitude (retention (reflect 1 2) (reflect 2 14)) n := echo_retention_ambiguity

public theorem echo_recovers_second_reflectivity_challenge :
    ∀ {amplitude first second : Rat} (_hamp : amplitude ≠ 0)
    (_hfirst : first ≠ 0) (n : Nat) (_hret : retention first second ≠ 0 ∨ n = 0),
    (echoAmp amplitude (retention first second) (n + 1) /
      echoAmp amplitude (retention first second) n) / first = second := echo_recovers_second_reflectivity

public theorem echo_spacings_feasible_iff_challenge :
    ∀ (start speed first second third : Rat) (_hSpeed : 0 < speed),
    let inferredGain := 1 - (third - second) / (second - first)
    (∃ gain target initial : Rat, 0 ≤ gain ∧ gain ≤ 1 ∧ 0 < target ∧ 0 < initial ∧
      echoSpacing start speed gain target initial 0 = first ∧
      echoSpacing start speed gain target initial 1 = second ∧
      echoSpacing start speed gain target initial 2 = third) ↔
    0 < first ∧
      ((second = first ∧ third = second) ∨
        (second ≠ first ∧ 0 < inferredGain ∧ inferredGain ≤ 1 ∧
          0 < (second - (1 - inferredGain) * first) / inferredGain)) :=
  echo_spacings_feasible_iff

public theorem constant_echo_spacings_iff_challenge :
    ∀ {start speed gain target initial datum : Rat}
    (_hSpeed : speed ≠ 0),
    (∀ n, echoSpacing start speed gain target initial n = datum) ↔
      initial = datum * speed / 2 ∧ (gain = 0 ∨ target = initial) :=
  constant_echo_spacings_iff
