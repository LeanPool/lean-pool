/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.GravitationalWaveEchoInterface.Attainment
public import LeanPool.GravitationalWaveEchoInterface.Basic
public import LeanPool.GravitationalWaveEchoInterface.Evolution
public import LeanPool.GravitationalWaveEchoInterface.Falsification
public import LeanPool.GravitationalWaveEchoInterface.Regimes

open LeanPool.GravitationalWaveEchoInterface

challenge_pair

theorem reflection_bounds_sign_challenge :
    ∀ {p q : Rat} (hp : 0 < p) (hq : 0 < q), -1 < reflect p q ∧ reflect p q < 1 ∧ absR (reflect p q) < 1 ∧ (0 < reflect p q ↔ p < q) ∧ (reflect p q < 0 ↔ q < p) ∧ (reflect p q = 0 ↔ p = q) ∧ reflect q p = - reflect p q := reflection_bounds_sign

theorem energy_partition_transmission_challenge :
    ∀ {p q : Rat} (hp : 0 < p) (hq : 0 < q), reflect p q * reflect p q + transmit p q = 1 ∧ 0 < transmit p q ∧ transmit p q ≤ 1 ∧ (transmit p q = 1 ↔ p = q) ∧ (1 + reflect p q) / (1 - reflect p q) = q / p := energy_partition_transmission

theorem echo_train_closed_form_challenge :
    ∀ (A E R : Rat) (n : Nat), echoAmp A R 0 = A ∧ echoAmp A R (n + 1) = R * echoAmp A R n ∧ echoEnergy E R (n + 1) = (R * R) * echoEnergy E R n ∧ absR (echoAmp A R n) = absR A * powR (absR R) n := echo_train_closed_form

theorem delay_arrival_identification_challenge :
    ∀ {t L c : Rat} (hL : 0 < L) (hc : 0 < c) (n : Nat), 0 < delay L c ∧ delay L c * c / 2 = L ∧ 2 * L / delay L c = c ∧ arrival t L c (n + 1) - arrival t L c n = delay L c ∧ arrival t L c n < arrival t L c (n + 1) := delay_arrival_identification

theorem cavity_retention_bound_challenge :
    ∀ {p q u v : Rat} (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (h1 : reflect p q ≠ 0) (h2 : reflect u v ≠ 0), absR (retention (reflect p q) (reflect u v)) < 1 ∧ retention (reflect p q) (reflect u v) = reflect p q * reflect u v := cavity_retention_bound

theorem cumulative_energy_bound_challenge :
    ∀ {E R : Rat} (hE : 0 ≤ E) (hR : absR R < 1) (n : Nat), 0 ≤ cumEnergy E R n ∧ cumEnergy E R n ≤ cumEnergy E R (n + 1) ∧ cumEnergy E R n ≤ E / (1 - R * R) := cumulative_energy_bound

theorem coupled_evolution_closed_form_challenge :
    ∀ (R g target A w : Rat) (n : Nat), (evolve R g target A w n).1 = echoAmp A R n ∧ (evolve R g target A w n).2 = target + powR (1 - g) n * (w - target) ∧ absR ((evolve R g target A w n).2 - target) = powR (absR (1 - g)) n * absR (w - target) := coupled_evolution_closed_form

theorem echo_width_attainment_tolerance_challenge :
    ∀ {A E R g target w eps : Rat} (hR : absR R < 1) (hg0 : 0 < g) (hg2 : g < 2) (heps : 0 < eps), (∃ n : Nat, absR (echoAmp A R n) < eps) ∧ (∃ n : Nat, absR (echoEnergy E R n) < eps) ∧ (∃ n : Nat, absR ((evolve R g target A w n).2 - target) < eps) := echo_width_attainment_tolerance

theorem finite_arrival_obstruction_challenge :
    ∀ {A R g target w : Rat} {n : Nat}, (echoAmp A R n = 0 ↔ A = 0 ∨ (R = 0 ∧ 0 < n)) ∧ ((evolve R g target A w n).2 = target ↔ w = target ∨ (g = 1 ∧ 0 < n)) := finite_arrival_obstruction

theorem driven_attainment_unique_challenge :
    ∀ {R A target w : Rat} (hw : w ≠ target), R * A + (target - R * A) = target ∧ (∀ d : Rat, R * A + d = target → d = target - R * A) ∧ widthStep 1 target w = target ∧ (∀ g : Rat, widthStep g target w = target → g = 1) := driven_attainment_unique

theorem retention_gain_regimes_challenge :
    ∀ {A R target w : Rat} (hA : A ≠ 0) (n : Nat), echoAmp A 0 (n + 1) = 0 ∧ echoAmp A 1 n = A ∧ absR (echoAmp A (-1) n) = absR A ∧ (1 < absR R → absR (echoAmp A R n) < absR (echoAmp A R (n + 1))) ∧ (absR R < 1 → R ≠ 0 ∨ n = 0 → absR (echoAmp A R (n + 1)) < absR (echoAmp A R n)) ∧ (evolve R 1 target A w 1).2 = target ∧ (evolve R 0 target A w n).2 = w := retention_gain_regimes

theorem identification_channels_challenge :
    ∀ {A E R L c : Rat} (hA : A ≠ 0) (hE : E ≠ 0) (hc : c ≠ 0) (n : Nat) (hR : R ≠ 0 ∨ n = 0), echoAmp A R (n + 1) / echoAmp A R n = R ∧ echoEnergy E R (n + 1) / echoEnergy E R n = R * R ∧ delay L c * c / 2 = L := identification_channels

theorem energy_sign_obstruction_challenge :
    ∀ (E R : Rat) (n : Nat), echoEnergy E (-R) n = echoEnergy E R n ∧ ¬ ∃ f : Rat → Rat, ∀ x : Rat, f (x * x) = x := energy_sign_obstruction

theorem delay_single_echo_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ L c : Rat, 0 < L → 0 < c → f (delay L c) = L) ∧ (¬ ∃ f : Rat → Rat, ∀ A R : Rat, A ≠ 0 → f (echoAmp A R 1) = R) ∧ ∀ {L c k : Rat}, k ≠ 0 → c ≠ 0 → delay (k * L) (k * c) = delay L c := delay_single_echo_obstruction

theorem falsification_kill_criteria_challenge :
    ∀ {p q A R : Rat} (hp : 0 < p) (hq : 0 < q) (hA : A ≠ 0) (n : Nat), absR (reflect p q) < 1 ∧ (absR R < 1 → R ≠ 0 ∨ n = 0 → absR (echoAmp A R (n + 1)) < absR (echoAmp A R n)) ∧ echoEnergy A (-R) n = echoEnergy A R n ∧ (echoAmp A R n = 0 → R = 0 ∧ 0 < n) := falsification_kill_criteria

