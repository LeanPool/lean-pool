/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.OrbitalDecayInterface.Attainment
public import LeanPool.OrbitalDecayInterface.Basic
public import LeanPool.OrbitalDecayInterface.Evolution
public import LeanPool.OrbitalDecayInterface.Falsification
public import LeanPool.OrbitalDecayInterface.Interval
public import LeanPool.OrbitalDecayInterface.Regimes

open LeanPool.OrbitalDecayInterface

challenge_pair


theorem softening_exact_challenge :
    ∀ {q k H sigma : Rat} (_hq : 0 < q) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 < sigma) ,
    0 < soft H sigma ∧ soft H sigma < 1 ∧ 0 < hesitance H sigma ∧ hesitance H sigma < 1 ∧ soft H sigma + hesitance H sigma = 1 ∧ sharpRate k - rate k H sigma = k * hesitance H sigma ∧ rate k H sigma < sharpRate k ∧ sharpLifetime q k < lifetime q k H sigma ∧ rate k H sigma * lifetime q k H sigma = q ∧ rate k H H = k / 2 ∧ lifetime q k H H = 2 * sharpLifetime q k := softening_exact

theorem rate_lifetime_ordering_challenge :
    ∀ {q k H s1 s2 q2 k2 : Rat} (_hq : 0 < q) (_hk : 0 < k) (_hH : 0 < H) (_hs1 : 0 ≤ s1) (_hs : s1 < s2) (_hq2 : q < q2) (_hk2 : k < k2) ,
    rate k H s2 < rate k H s1 ∧ lifetime q k H s1 < lifetime q k H s2 ∧ lifetime q k H s1 < lifetime q2 k H s1 ∧ lifetime q k2 H s1 < lifetime q k H s1 ∧ (rate k H s1 = rate k H s2 → s1 = s2) ∧ (lifetime q k H s1 = lifetime q k H s2 → s1 = s2) := rate_lifetime_ordering

theorem lifetime_threshold_exact_challenge :
    ∀ {q k H sigma T : Rat} (_hq : 0 < q) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hT : sharpLifetime q k < T) ,
    0 < critWidth q k H T ∧ lifetime q k H (critWidth q k H T) = T ∧ (T < lifetime q k H sigma ↔ critWidth q k H T < sigma) ∧ (lifetime q k H sigma = T ↔ sigma = critWidth q k H T) ∧ (lifetime q k H sigma < T ↔ sigma < critWidth q k H T) := lifetime_threshold_exact

theorem ratio_closure_exact_challenge :
    ∀ {q1 q2 q3 k1 k2 k3 k H sigma : Rat} (_hq1 : 0 < q1) (_hq2 : 0 < q2) (_hq3 : 0 < q3) (_hk1 : 0 < k1) (_hk2 : 0 < k2) (_hk3 : 0 < k3) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    rate k1 H sigma / rate k2 H sigma = k1 / k2 ∧ lifetime q1 k H sigma / lifetime q2 k H sigma = q1 / q2 ∧ (rate k1 H sigma / rate k2 H sigma) * (rate k2 H sigma / rate k3 H sigma) * (rate k3 H sigma / rate k1 H sigma) = 1 ∧ (lifetime q1 k H sigma / lifetime q2 k H sigma) * (lifetime q2 k H sigma / lifetime q3 k H sigma) * (lifetime q3 k H sigma / lifetime q1 k H sigma) = 1 ∧ rate k H sigma * lifetime q1 k H sigma = q1 := ratio_closure_exact

theorem width_identification_challenge :
    ∀ {k H sigma y : Rat} (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hy : 0 < y) ,
    recoveredSigma k H (rate k H sigma) = sigma ∧ rate k H (recoveredSigma k H y) = y ∧ -H < recoveredSigma k H y ∧ recoveredCoeff H sigma (rate k H sigma) = k ∧ rate (recoveredCoeff H sigma y) H sigma = y := width_identification

theorem rate_threshold_challenge :
    ∀ {k H sigma y : Rat} (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hy : 0 < y) ,
    (rate k H sigma < y ↔ recoveredSigma k H y < sigma) ∧ (rate k H sigma = y ↔ sigma = recoveredSigma k H y) ∧ (y < rate k H sigma ↔ sigma < recoveredSigma k H y) := rate_threshold

theorem accumulation_exact_challenge :
    ∀ {q k H sigma : Rat} (_hq : 0 < q) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 < sigma) ,
    decaySum k H sigma 0 = 0 ∧ lifeSum q k H sigma 0 = 0 ∧ (∀ n : Nat, decaySum k H sigma (n + 1) = decaySum k H sigma n + rate k H sigma) ∧ (∀ n : Nat, lifeSum q k H sigma (n + 1) = lifeSum q k H sigma n + lifetime q k H sigma) ∧ (∀ n : Nat, 0 < n → decaySum k H sigma n < (n : Rat) * sharpRate k ∧ (n : Rat) * sharpLifetime q k < lifeSum q k H sigma n ∧ lifeSum q k H sigma n - (n : Rat) * sharpLifetime q k = (n : Rat) * (q * sigma / (k * H)) ∧ (n : Rat) * sharpRate k - decaySum k H sigma n = (n : Rat) * (k * hesitance H sigma)) := accumulation_exact

theorem interval_rate_bounds_challenge :
    ∀ {k H sigma lo hi : Rat} (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hlo : 0 < lo) (_h1 : lo ≤ rate k H sigma) (_h2 : rate k H sigma ≤ hi) ,
    recoveredSigma k H hi ≤ sigma ∧ sigma ≤ recoveredSigma k H lo ∧ recoveredSigma k H lo - recoveredSigma k H hi = H * k * (hi - lo) / (lo * hi) ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ recoveredSigma k H y = recoveredSigma k H hi) ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ recoveredSigma k H y = recoveredSigma k H lo) := interval_rate_bounds

theorem interval_width_bounds_challenge :
    ∀ {k H lo hi : Rat} (_hk : 0 < k) (_hH : 0 < H) (_hlo : 0 ≤ lo) (_hhi : lo ≤ hi) ,
    rate k H hi ≤ rate k H lo ∧ (∀ s : Rat, lo ≤ s → s ≤ hi → rate k H hi ≤ rate k H s ∧ rate k H s ≤ rate k H lo) ∧ rate k H lo - rate k H hi = k * H * (hi - lo) / ((H + lo) * (H + hi)) ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi ∧ rate k H s = rate k H hi) ∧ (∃ s : Rat, lo ≤ s ∧ s ≤ hi ∧ rate k H s = rate k H lo) := interval_width_bounds

theorem interval_common_width_challenge :
    ∀ {k1 k2 H sigma lo1 hi1 lo2 hi2 : Rat} (_hk1 : 0 < k1) (_hk2 : 0 < k2) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_hlo1 : 0 < lo1) (_hlo2 : 0 < lo2) (_ha1 : lo1 ≤ rate k1 H sigma) (_ha2 : rate k1 H sigma ≤ hi1) (_hb1 : lo2 ≤ rate k2 H sigma) (_hb2 : rate k2 H sigma ≤ hi2) ,
    recoveredSigma k1 H hi1 ≤ sigma ∧ sigma ≤ recoveredSigma k1 H lo1 ∧ recoveredSigma k2 H hi2 ≤ sigma ∧ sigma ≤ recoveredSigma k2 H lo2 ∧ ¬ (recoveredSigma k1 H lo1 < recoveredSigma k2 H hi2) ∧ ¬ (recoveredSigma k2 H lo2 < recoveredSigma k1 H hi1) := interval_common_width

theorem evolution_closed_form_challenge :
    ∀ {q0 k H sigma target : Rat} (_hq : 0 < q0) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    (∀ n : Nat, quarticIter q0 k H sigma n = q0 - (n : Rat) * rate k H sigma) ∧ (∀ n : Nat, sharpIter q0 k n = q0 - (n : Rat) * k) ∧ (∀ n : Nat, quarticIter q0 k H sigma n - sharpIter q0 k n = (n : Rat) * (k * hesitance H sigma)) ∧ (∀ n : Nat, 0 < quarticIter q0 k H sigma n ↔ (n : Rat) < lifetime q0 k H sigma) ∧ (∃ n : Nat, quarticIter q0 k H sigma n ≤ 0) ∧ (∃ n : Nat, quarticIter q0 k H sigma n < target) := evolution_closed_form

theorem deviation_accumulation_challenge :
    ∀ {q0 k H sigma : Rat} (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    devAccum q0 k H sigma 0 = 0 ∧ (∀ n : Nat, devAccum q0 k H sigma (n + 1) = devAccum q0 k H sigma n + (quarticIter q0 k H sigma n - sharpIter q0 k n)) ∧ (∀ n : Nat, devAccum q0 k H sigma n = (k * hesitance H sigma) * ((n : Rat) * ((n : Rat) - 1) / 2)) ∧ (∀ n : Nat, devAccum q0 k H 0 n = 0) ∧ (∀ n : Nat, 0 ≤ devAccum q0 k H sigma n) := deviation_accumulation

theorem tolerance_attainment_challenge :
    ∀ {q0 k H sigma tol T target : Rat} (_hq : 0 < q0) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 ≤ sigma) (_htol : 0 < tol) ,
    (∃ s : Rat, 0 ≤ s ∧ rate k H s < tol) ∧ (∃ s : Rat, 0 ≤ s ∧ T < lifetime q0 k H s) ∧ (∃ n : Nat, quarticIter q0 k H sigma n < target) ∧ (∃ n : Nat, quarticIter q0 k H sigma n ≤ 0) := tolerance_attainment

theorem finite_arrival_obstruction_challenge :
    ∀ {q0 k H sigma : Rat} (_hq : 0 < q0) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    (∀ n : Nat, quarticIter q0 k H sigma n = 0 ↔ q0 = (n : Rat) * rate k H sigma) ∧ (∀ n : Nat, quarticIter q0 k H sigma n = 0 ↔ (n : Rat) = lifetime q0 k H sigma) ∧ (∀ n : Nat, quarticIter 1 2 1 0 n ≠ 0) := finite_arrival_obstruction

theorem driven_attainment_challenge :
    ∀ {q k H T y : Rat} (_hq : 0 < q) (_hk : 0 < k) (_hH : 0 < H) (_hT : sharpLifetime q k < T) (_hy : 0 < y) (_hyk : y < k) ,
    (∃ s : Rat, 0 ≤ s ∧ lifetime q k H s = T ∧ ∀ s2 : Rat, 0 ≤ s2 → lifetime q k H s2 = T → s2 = s) ∧ (∃ s : Rat, 0 ≤ s ∧ rate k H s = y ∧ ∀ s2 : Rat, 0 ≤ s2 → rate k H s2 = y → s2 = s) ∧ (∃ kk : Rat, rate kk H (critWidth q k H T) = y ∧ ∀ kk2 : Rat, rate kk2 H (critWidth q k H T) = y → kk2 = kk) ∧ (∃ qq : Rat, lifetime qq k H (critWidth q k H T) = T ∧ ∀ qq2 : Rat, lifetime qq2 k H (critWidth q k H T) = T → qq2 = qq) := driven_attainment

theorem step_regimes_challenge :
    ∀ {q0 k H sigma : Rat} (_hq : 0 < q0) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 < sigma) ,
    (∀ n : Nat, quarticIter q0 k H sigma (n + 1) = quarticIter q0 k H sigma n - rate k H sigma) ∧ (∀ n : Nat, quarticIter q0 k H sigma (n + 1) < quarticIter q0 k H sigma n) ∧ (∀ n : Nat, quarticIter q0 k H 0 n = sharpIter q0 k n) ∧ rate k H H = k / 2 ∧ lifetime q0 k H H = 2 * sharpLifetime q0 k ∧ hesitance H sigma < 1 ∧ 0 < rate k H sigma := step_regimes

theorem width_scaling_regimes_challenge :
    ∀ {q k H sigma t : Rat} (_hq : 0 < q) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 < sigma) (_ht : 0 < t) ,
    rate k (t * H) (t * sigma) = rate k H sigma ∧ lifetime q k (t * H) (t * sigma) = lifetime q k H sigma ∧ soft (t * H) (t * sigma) = soft H sigma ∧ hesitance (t * H) (t * sigma) = hesitance H sigma ∧ hesitance H sigma < 1 ∧ rate k H sigma < sharpRate k ∧ sharpLifetime q k < lifetime q k H sigma := width_scaling_regimes

theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ k H sigma : Rat, 0 < k → 0 < H → 0 ≤ sigma → f (rate k H sigma) = sigma) ∧ (¬ ∃ f : Rat → Rat, ∀ q k H sigma : Rat, 0 < q → 0 < k → 0 < H → 0 ≤ sigma → f (lifetime q k H sigma) = sigma) ∧ (¬ ∃ f : Rat → Rat, ∀ k1 k2 H sigma : Rat, 0 < k1 → 0 < k2 → 0 < H → 0 ≤ sigma → f (rate k1 H sigma / rate k2 H sigma) = sigma) ∧ (∃ k1 k2 H s1 s2 : Rat, s1 ≠ s2 ∧ rate k1 H s1 = rate k2 H s2) := degeneracy_obstruction

theorem falsification_kill_criteria_challenge :
    ∀ {q0 k H s1 s2 : Rat} (_hq : 0 < q0) (_hk : 0 < k) (_hH : 0 < H) (_hs1 : 0 < s1) (_hs : s1 < s2) ,
    rate k H s2 < rate k H s1 ∧ rate k H s1 < sharpRate k ∧ sharpLifetime q0 k < lifetime q0 k H s1 ∧ lifetime q0 k H s1 < lifetime q0 k H s2 ∧ hesitance H s1 < hesitance H s2 ∧ (∀ n : Nat, quarticIter q0 k H s1 n - sharpIter q0 k n = (n : Rat) * (k * hesitance H s1)) ∧ rate k H s1 * lifetime q0 k H s1 = q0 := falsification_kill_criteria

theorem capstone_orbital_decay_interface_challenge :
    ∀ {q0 k H sigma : Rat} (_hq : 0 < q0) (_hk : 0 < k) (_hH : 0 < H) (_hs : 0 < sigma) ,
    rate k H sigma < sharpRate k ∧ sharpLifetime q0 k < lifetime q0 k H sigma ∧ rate k H sigma * lifetime q0 k H sigma = q0 ∧ recoveredSigma k H (rate k H sigma) = sigma ∧ (∃ n : Nat, quarticIter q0 k H sigma n ≤ 0) ∧ (∀ n : Nat, 0 < quarticIter q0 k H sigma n ↔ (n : Rat) < lifetime q0 k H sigma) := capstone_orbital_decay_interface
