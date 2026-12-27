/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.VortexCoreInterface.Attainment
public import LeanPool.VortexCoreInterface.Basic
public import LeanPool.VortexCoreInterface.Evolution
public import LeanPool.VortexCoreInterface.Falsification
public import LeanPool.VortexCoreInterface.Interval
public import LeanPool.VortexCoreInterface.Regimes

open LeanPool.VortexCoreInterface

challenge_pair


theorem core_profile_exact_challenge :
    ∀ {G sigma r : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_hr : 0 < r) ,
    0 < speed G sigma r
      ∧ speed G sigma 0 = 0
      ∧ speed G sigma sigma = peakSpeed G sigma
      ∧ speed G sigma r = r * angular G sigma r
      ∧ r * speed G sigma r = G * circFrac sigma r
      ∧ speed G sigma r < sharpSpeed G r
      ∧ speed G sigma r / sharpSpeed G r
        = circFrac sigma r
      ∧ circFrac sigma sigma = 1 / 2
      ∧ 0 ≤ circFrac sigma r ∧ circFrac sigma r < 1
      ∧ angular G sigma 0 = G / (sigma * sigma) := core_profile_exact

theorem peak_maximum_challenge :
    ∀ {G sigma r : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_hr : 0 ≤ r) ,
    speed G sigma r ≤ peakSpeed G sigma
      ∧ (speed G sigma r = peakSpeed G sigma
        ↔ r = sigma)
      ∧ peakSpeed G sigma - speed G sigma r
        = G * ((r - sigma) * (r - sigma))
          / (2 * sigma * denom sigma r)
      ∧ 0 < peakSpeed G sigma := peak_maximum

theorem side_monotonicity_challenge :
    ∀ {G sigma r1 r2 : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_h1 : 0 < r1)
    (_h2 : r1 < r2) ,
    (r2 ≤ sigma
      → speed G sigma r1 < speed G sigma r2)
      ∧ (sigma ≤ r1
        → speed G sigma r2 < speed G sigma r1)
      ∧ angular G sigma r2 < angular G sigma r1 := side_monotonicity

theorem reciprocal_pair_challenge :
    ∀ {G sigma r1 r2 : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma)
    (_h1 : 0 < r1) (_h2 : 0 < r2) ,
    (speed G sigma r1 = speed G sigma r2
      ↔ r1 = r2 ∨ r1 * r2 = sigma * sigma)
      ∧ speed G sigma (partner sigma r1)
        = speed G sigma r1
      ∧ r1 * partner sigma r1 = sigma * sigma
      ∧ 0 < partner sigma r1 := reciprocal_pair

theorem width_identification_challenge :
    ∀ {G sigma r : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_hr : 0 < r) ,
    recoveredSq G r (angular G sigma r)
        = sigma * sigma
      ∧ recoveredWidthFromPeak G (peakSpeed G sigma)
        = sigma
      ∧ (∀ s2 : Rat, 0 < s2 → s2 * s2 = sigma * sigma
        → s2 = sigma)
      ∧ (angular G sigma r
          = angular G sigma (partner sigma r)
        → r = partner sigma r) := width_identification

theorem readout_threshold_challenge :
    ∀ {G sigma r t : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_hr : 0 < r)
    (_ht : 0 < t) ,
    (t ≤ angular G sigma r
      ↔ r * r ≤ G / t - sigma * sigma)
      ∧ (1 / 2 ≤ circFrac sigma r ↔ sigma ≤ r)
      ∧ (t ≤ peakSpeed G sigma
        ↔ sigma ≤ recoveredWidthFromPeak G t) := readout_threshold

theorem circulation_fraction_challenge :
    ∀ {G sigma r : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_hr : 0 < r) ,
    r * speed G sigma r = G * circFrac sigma r
      ∧ circFrac sigma r < 1
      ∧ (sigma ≤ r → 1 / 2 ≤ circFrac sigma r)
      ∧ (r < sigma → circFrac sigma r < 1 / 2)
      ∧ circFrac sigma (partner sigma r)
        = 1 - circFrac sigma r := circulation_fraction

theorem interval_readout_bounds_challenge :
    ∀ {G sigma r lo hi : Rat} (_hG : 0 < G)
    (_hs : 0 < sigma) (_hlo : 0 < lo)
    (_h1 : lo ≤ angular G sigma r)
    (_h2 : angular G sigma r ≤ hi) ,
    recoveredSq G r hi ≤ sigma * sigma
      ∧ sigma * sigma ≤ recoveredSq G r lo
      ∧ recoveredSq G r lo - recoveredSq G r hi
        = G / lo - G / hi
      ∧ recoveredSq G r (angular G sigma r)
        = sigma * sigma := interval_readout_bounds

theorem interval_width_bounds_challenge :
    ∀ {G sigma lo hi r : Rat} (_hG : 0 < G)
    (_hs : 0 < sigma) (_hlo : 0 < lo)
    (_hr : 0 < r) (_h1 : lo ≤ r) (_h2 : r ≤ hi) ,
    (hi ≤ sigma
      → speed G sigma lo ≤ speed G sigma r
        ∧ speed G sigma r ≤ speed G sigma hi)
      ∧ (sigma ≤ lo
        → speed G sigma hi ≤ speed G sigma r
          ∧ speed G sigma r ≤ speed G sigma lo)
      ∧ (lo ≤ sigma → sigma ≤ hi
        → speed G hi r ≤ speed G sigma r
          ∧ speed G sigma r ≤ speed G lo r) := interval_width_bounds

theorem interval_common_width_challenge :
    ∀ {G sigma r1 r2 lo1 hi1 lo2 hi2 : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma)
    (_hlo1 : 0 < lo1) (_hlo2 : 0 < lo2) ,
    (lo1 ≤ angular G sigma r1
      → angular G sigma r1 ≤ hi1
      → lo2 ≤ angular G sigma r2
      → angular G sigma r2 ≤ hi2
      → recoveredSq G r1 hi1 ≤ recoveredSq G r2 lo2
        ∧ recoveredSq G r2 hi2
          ≤ recoveredSq G r1 lo1)
      ∧ (recoveredSq G r2 lo2
          < recoveredSq G r1 hi1
        → ¬ (lo1 ≤ angular G sigma r1
          ∧ angular G sigma r1 ≤ hi1
          ∧ lo2 ≤ angular G sigma r2
          ∧ angular G sigma r2 ≤ hi2)) := interval_common_width

theorem evolution_closed_form_challenge :
    ∀ {G sigma r0 d r t : Rat} (_hG : 0 < G)
    (_hs : 0 < sigma) (_hr0 : 0 < r0) (_hd : 0 < d) ,
    (∀ n : Nat, phaseSum G sigma r n
      = n * angular G sigma r)
      ∧ (∀ n : Nat, speedSum G sigma r n
        = n * speed G sigma r)
      ∧ (∃ n : Nat, sigma ≤ ramp r0 d n)
      ∧ (∃ n : Nat, t < phaseSum G sigma r n)
      ∧ (∀ n : Nat, ramp r0 d (n + 1)
        - ramp r0 d n = d) := evolution_closed_form

theorem phase_accumulation_challenge :
    ∀ {G sigma r1 r2 t : Rat} (_hG : 0 < G)
    (_hs : 0 < sigma) (_h1 : 0 < r1) (_h2 : r1 < r2) ,
    (∀ n : Nat, phaseSum G sigma r1 n
        - phaseSum G sigma r2 n
      = n * (angular G sigma r1
        - angular G sigma r2))
      ∧ (∃ n : Nat, t < phaseSum G sigma r1 n
        - phaseSum G sigma r2 n)
      ∧ angular G sigma r2 < angular G sigma r1
      ∧ (∀ n : Nat, 0 < n
        → 0 < phaseSum G sigma r1 n
          - phaseSum G sigma r2 n) := phase_accumulation

theorem tolerance_attainment_challenge :
    ∀ {G r tol : Rat}
    (_hG : 0 < G) (_hr : 0 < r) (_htol : 0 < tol) ,
    (∃ sigma : Rat, 0 < sigma
      ∧ speed G sigma r < tol)
      ∧ (∃ sigma : Rat, 0 < sigma
        ∧ angular G sigma r < tol)
      ∧ (∃ sigma : Rat, 0 < sigma
        ∧ peakSpeed G sigma < tol) := tolerance_attainment

theorem finite_arrival_obstruction_challenge :
    ∀ {G sigma r : Rat} (_hG : 0 < G)
    (_hs : 0 < sigma) (_hr : 0 < r) ,
    speed G sigma r ≠ sharpSpeed G r
      ∧ angular G sigma r ≠ 0
      ∧ peakSpeed G sigma ≠ 0
      ∧ speed G sigma r ≠ 0
      ∧ circFrac sigma r ≠ 1 := finite_arrival_obstruction

theorem driven_attainment_challenge :
    ∀ {G sigma r t : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_hr : 0 < r)
    (_ht : 0 < t) ,
    (∃ G2 : Rat, speed G2 sigma r = t
      ∧ ∀ G3 : Rat, speed G3 sigma r = t → G3 = G2)
      ∧ (∃ s2 : Rat, 0 < s2
        ∧ peakSpeed G s2 = t
        ∧ ∀ s3 : Rat, 0 < s3
          → peakSpeed G s3 = t → s3 = s2)
      ∧ speed G sigma (partner sigma r)
        = speed G sigma r
      ∧ (∃ r2 : Rat, 0 < r2
        ∧ speed G sigma r2 = peakSpeed G sigma) := driven_attainment

theorem core_regimes_challenge :
    ∀ {G sigma r : Rat}
    (_hs : 0 < sigma) (_hr : 0 < r) ,
    speed G 0 r = sharpSpeed G r
      ∧ angular G 0 r = G / (r * r)
      ∧ circFrac 0 r = 1
      ∧ speed G sigma (sigma / 2)
        = 4 / 5 * peakSpeed G sigma
      ∧ speed G sigma (2 * sigma)
        = 4 / 5 * peakSpeed G sigma
      ∧ speed G sigma (sigma / 2)
        = speed G sigma (2 * sigma) := core_regimes

theorem scaling_regimes_challenge :
    ∀ {G sigma r k : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_hr : 0 < r)
    (_hk : 0 < k) ,
    speed (k * G) (k * sigma) (k * r)
        = speed G sigma r
      ∧ speed G (k * sigma) (k * r)
        = speed G sigma r / k
      ∧ angular (k * G) (k * sigma) (k * r)
        = angular G sigma r / k
      ∧ partner (k * sigma) (k * r)
        = k * partner sigma r
      ∧ speed G sigma r ≤ G * r / (sigma * sigma)
      ∧ angular G sigma r ≤ G / (sigma * sigma) := scaling_regimes

theorem degeneracy_obstruction_challenge :
    ∀ {G sigma r : Rat}
    (_hG : 0 < G) (_hs : 0 < sigma) (_hr : 0 < r) ,
    (¬ ∃ f : Rat → Rat, ∀ G2 s2 r2 : Rat,
      0 < G2 → 0 < s2 → 0 < r2
      → f (speed G2 s2 r2) = s2)
      ∧ (¬ ∃ f : Rat → Rat, ∀ G2 s2 r2 : Rat,
        0 < G2 → 0 < s2 → 0 < r2
        → f (angular G2 s2 r2) = s2)
      ∧ (¬ ∃ f : Rat → Rat, ∀ G2 s2 r2 : Rat,
        0 < G2 → 0 < s2 → 0 < r2
        → f (speed G2 s2 r2) = r2)
      ∧ speed G (-sigma) r = speed G sigma r
      ∧ angular G (-sigma) r = angular G sigma r := degeneracy_obstruction

theorem falsification_kill_criteria_challenge :
    ∀ {G sigma r r1 r2 : Rat} (_hG : 0 < G)
    (_hs : 0 < sigma) (_hr : 0 < r)
    (_h1 : 0 < r1) (_h2 : r1 < r2) ,
    ¬ peakSpeed G sigma < speed G sigma r
      ∧ ¬ (r1 * r2 = sigma * sigma
        ∧ speed G sigma r1 ≠ speed G sigma r2)
      ∧ ¬ (r2 ≤ sigma
        ∧ speed G sigma r2 ≤ speed G sigma r1)
      ∧ ¬ (sigma ≤ r1
        ∧ speed G sigma r1 ≤ speed G sigma r2)
      ∧ ¬ 1 ≤ circFrac sigma r
      ∧ ¬ sharpSpeed G r ≤ speed G sigma r := falsification_kill_criteria

theorem capstone_vortex_core_interface_challenge :
    ∀ {G sigma r : Rat} (_hG : 0 < G)
    (_hs : 0 < sigma) (_hr : 0 < r) ,
    speed G sigma r ≤ peakSpeed G sigma
      ∧ speed G sigma sigma = peakSpeed G sigma
      ∧ speed G sigma (partner sigma r)
        = speed G sigma r
      ∧ recoveredSq G r (angular G sigma r)
        = sigma * sigma
      ∧ recoveredWidthFromPeak G (peakSpeed G sigma)
        = sigma
      ∧ speed G sigma r < sharpSpeed G r
      ∧ circFrac sigma r < 1 := capstone_vortex_core_interface
