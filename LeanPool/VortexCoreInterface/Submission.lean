/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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

/-! # Vortex core interface exercises -/

open LeanPool.VortexCoreInterface

challenge_pair

public theorem core_profile_exact_challenge :
    ∀ {G sigma r : Rat}
    (_ : 0 < G) (_ : 0 < sigma) (_ : 0 < r),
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
      ∧ angular G sigma 0 = G / (sigma * sigma) :=
  core_profile_exact

public theorem peak_maximum_challenge :
    ∀ {G sigma r : Rat}
    (_ : 0 < G) (_ : 0 < sigma),
    speed G sigma r ≤ peakSpeed G sigma
      ∧ (speed G sigma r = peakSpeed G sigma
        ↔ r = sigma)
      ∧ peakSpeed G sigma - speed G sigma r
        = G * ((r - sigma) * (r - sigma))
          / (2 * sigma * denom sigma r)
      ∧ 0 < peakSpeed G sigma :=
  peak_maximum

public theorem side_monotonicity_challenge :
    ∀ {G sigma r1 r2 : Rat}
    (_ : 0 < G) (_ : 0 < sigma) (_ : 0 < r1)
    (_ : r1 < r2),
    (r2 ≤ sigma
      → speed G sigma r1 < speed G sigma r2)
      ∧ (sigma ≤ r1
        → speed G sigma r2 < speed G sigma r1)
      ∧ angular G sigma r2 < angular G sigma r1 :=
  side_monotonicity

public theorem reciprocal_pair_challenge :
    ∀ {G sigma r1 r2 : Rat}
    (_ : 0 < G) (_ : 0 < sigma)
    (_ : 0 < r1),
    (speed G sigma r1 = speed G sigma r2
      ↔ r1 = r2 ∨ r1 * r2 = sigma * sigma)
      ∧ speed G sigma (partner sigma r1)
        = speed G sigma r1
      ∧ r1 * partner sigma r1 = sigma * sigma
      ∧ 0 < partner sigma r1 :=
  reciprocal_pair

public theorem width_identification_challenge :
    ∀ {G sigma r : Rat}
    (_ : 0 < G) (_ : 0 < sigma) (_ : 0 < r),
    recoveredSq G r (angular G sigma r)
        = sigma * sigma
      ∧ recoveredWidthFromPeak G (peakSpeed G sigma)
        = sigma
      ∧ (∀ s2 : Rat, 0 < s2 → s2 * s2 = sigma * sigma
        → s2 = sigma)
      ∧ (angular G sigma r
          = angular G sigma (partner sigma r)
        → r = partner sigma r) :=
  width_identification

public theorem readout_threshold_challenge :
    ∀ {G sigma r t : Rat}
    (_ : 0 < sigma) (_ : 0 < r) (_ : 0 < t),
    (t ≤ angular G sigma r
      ↔ r * r ≤ G / t - sigma * sigma)
      ∧ (1 / 2 ≤ circFrac sigma r ↔ sigma ≤ r)
      ∧ (t ≤ peakSpeed G sigma
        ↔ sigma ≤ recoveredWidthFromPeak G t) :=
  readout_threshold

public theorem circulation_fraction_challenge :
    ∀ {G sigma r : Rat}
    (_ : 0 < sigma) (_ : 0 < r),
    r * speed G sigma r = G * circFrac sigma r
      ∧ circFrac sigma r < 1
      ∧ (sigma ≤ r → 1 / 2 ≤ circFrac sigma r)
      ∧ (r < sigma → circFrac sigma r < 1 / 2)
      ∧ circFrac sigma (partner sigma r)
        = 1 - circFrac sigma r :=
  circulation_fraction

public theorem interval_readout_bounds_challenge :
    ∀ {G sigma r lo hi : Rat} (_ : 0 < G)
    (_ : 0 < sigma) (_ : 0 < lo)
    (_ : lo ≤ angular G sigma r)
    (_ : angular G sigma r ≤ hi),
    recoveredSq G r hi ≤ sigma * sigma
      ∧ sigma * sigma ≤ recoveredSq G r lo
      ∧ recoveredSq G r lo - recoveredSq G r hi
        = G / lo - G / hi
      ∧ recoveredSq G r (angular G sigma r)
        = sigma * sigma :=
  interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {G sigma lo hi r : Rat} (_ : 0 < G)
    (_ : 0 < sigma) (_ : 0 < lo)
    (_ : 0 < r) (_ : lo ≤ r) (_ : r ≤ hi),
    (hi ≤ sigma
      → speed G sigma lo ≤ speed G sigma r
        ∧ speed G sigma r ≤ speed G sigma hi)
      ∧ (sigma ≤ lo
        → speed G sigma hi ≤ speed G sigma r
          ∧ speed G sigma r ≤ speed G sigma lo)
      ∧ (lo ≤ sigma → sigma ≤ hi
        → speed G hi r ≤ speed G sigma r
          ∧ speed G sigma r ≤ speed G lo r) :=
  interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {G sigma r1 r2 lo1 hi1 lo2 hi2 : Rat}
    (_ : 0 < G) (_ : 0 < sigma)
    (_ : 0 < lo1) (_ : 0 < lo2),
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
          ∧ angular G sigma r2 ≤ hi2)) :=
  interval_common_width

public theorem angular_readout_attainment_iff_challenge :
    ∀ (G r value : Rat) (_ : 0 < G) (_ : 0 < value),
    (∃! width : Rat, 0 < width ∧ angular G width r = value) ↔
      0 < recoveredSq G r value ∧ IsSquare (recoveredSq G r value) :=
  angular_readout_attainment_iff

public theorem joint_angular_bands_feasible_challenge :
    ∀ (G r₁ r₂ lo₁ hi₁ lo₂ hi₂ : Rat)
      (_ : 0 < G) (_ : 0 < lo₁) (_ : 0 < hi₁) (_ : 0 < lo₂) (_ : 0 < hi₂),
    let lower := max 0 (max (recoveredSq G r₁ hi₁) (recoveredSq G r₂ hi₂))
    let upper := min (recoveredSq G r₁ lo₁) (recoveredSq G r₂ lo₂)
    ((∃ width : Rat, 0 < width ∧
        (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
        (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
      lower < upper ∨ (lower = upper ∧ 0 < upper ∧ IsSquare upper)) ∧
    (∀ offset : Rat, lower ≤ offset → offset ≤ upper →
      ((∃! width : Rat, 0 < width ∧ width * width = offset ∧
          (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
          (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
        0 < offset ∧ IsSquare offset)) :=
  joint_angular_bands_feasible

public theorem joint_angular_bands_unknown_coefficient_challenge :
    ∀ (r₁ r₂ lo₁ hi₁ lo₂ hi₂ : Rat)
      (_ : 0 ≤ r₁) (_ : r₁ < r₂) (_ : 0 < lo₁) (_ : 0 < lo₂)
      (_ : lo₁ ≤ hi₁) (_ : lo₂ ≤ hi₂),
    let lower := max 0 ((lo₂ * (r₂ * r₂) - hi₁ * (r₁ * r₁)) / (hi₁ - lo₂))
    let upper := (hi₂ * (r₂ * r₂) - lo₁ * (r₁ * r₁)) / (lo₁ - hi₂)
    (∀ width : Rat, 0 < width →
      ((∃ G : Rat, 0 < G ∧ (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
          (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
        lo₂ < hi₁ ∧ lower ≤ width * width ∧
          (lo₁ ≤ hi₂ ∨ (hi₂ < lo₁ ∧ width * width ≤ upper)))) ∧
    ((∃ width G : Rat, 0 < width ∧ 0 < G ∧
        (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
        (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
      lo₂ < hi₁ ∧ (lo₁ ≤ hi₂ ∨
        (hi₂ < lo₁ ∧ (lower < upper ∨ (lower = upper ∧ 0 < upper ∧ IsSquare upper))))) :=
  joint_angular_bands_unknown_coefficient

public theorem evolution_closed_form_challenge :
    ∀ {G sigma r0 d r t : Rat} (_ : 0 < G)
    (_ : 0 < sigma) (_ : 0 < d),
    (∀ n : Nat, phaseSum G sigma r n
      = n * angular G sigma r)
      ∧ (∀ n : Nat, speedSum G sigma r n
        = n * speed G sigma r)
      ∧ (∃ n : Nat, sigma ≤ ramp r0 d n)
      ∧ (∃ n : Nat, t < phaseSum G sigma r n)
      ∧ (∀ n : Nat, ramp r0 d (n + 1)
        - ramp r0 d n = d) :=
  evolution_closed_form

public theorem sampled_speed_comparison_challenge :
    ∀ {G sigma r₀ d : Rat}
      (_ : 0 < G) (_ : 0 < sigma) (_ : 0 < d) (n : Nat),
    let r₁ := ramp r₀ d n
    let r₂ := ramp r₀ d (n + 1)
    (speed G sigma r₁ < speed G sigma r₂ ↔ r₁ * r₂ < sigma * sigma) ∧
      (speed G sigma r₂ < speed G sigma r₁ ↔ sigma * sigma < r₁ * r₂) ∧
      (speed G sigma r₁ = speed G sigma r₂ ↔ r₁ * r₂ = sigma * sigma) :=
  sampled_speed_comparison

public theorem sampled_turnover_challenge :
    ∀ {G sigma r₀ d : Rat}
      (_ : 0 < G) (_ : 0 < sigma) (_ : 0 < r₀) (_ : 0 < d),
    let velocity (n : Nat) := speed G sigma (ramp r₀ d n)
    ∃ k : Nat,
      (∀ n : Nat, n < k → velocity n < velocity (n + 1)) ∧
      velocity (k + 1) ≤ velocity k ∧
      (velocity k = velocity (k + 1) ↔ ramp r₀ d k * ramp r₀ d (k + 1) = sigma * sigma) ∧
      (∀ n : Nat, k < n → velocity (n + 1) < velocity n) ∧
      (∀ n : Nat, velocity n ≤ velocity k) :=
  sampled_turnover

public theorem sampled_peak_localized_under_error_challenge :
    ∀ {G sigma r₀ d : Rat} (_ : 0 < G) (_ : 0 < sigma) (_ : 0 < r₀) (_ : 0 < d),
    let velocity (n : Nat) := speed G sigma (ramp r₀ d n)
    ∃ k : Nat, (∀ n : Nat, velocity n ≤ velocity k) ∧
      ∀ (error : Rat) (observed : Nat → Rat),
        (∀ n : Nat, velocity n - error ≤ observed n ∧ observed n ≤ velocity n + error) →
        (0 < k → velocity (k - 1) + 2 * error < velocity k) →
        velocity (k + 2) + 2 * error < velocity k →
        ∀ n : Nat, n < k ∨ k + 1 < n → observed n < observed k :=
  sampled_peak_localized_under_error

public theorem phase_accumulation_challenge :
    ∀ {G sigma r1 r2 t : Rat} (_ : 0 < G)
    (_ : 0 < sigma) (_ : 0 < r1) (_ : r1 < r2),
    (∀ n : Nat, phaseSum G sigma r1 n
        - phaseSum G sigma r2 n
      = n * (angular G sigma r1
        - angular G sigma r2))
      ∧ (∃ n : Nat, t < phaseSum G sigma r1 n
        - phaseSum G sigma r2 n)
      ∧ angular G sigma r2 < angular G sigma r1
      ∧ (∀ n : Nat, 0 < n
        → 0 < phaseSum G sigma r1 n
          - phaseSum G sigma r2 n) :=
  phase_accumulation

public theorem tolerance_attainment_challenge :
    ∀ {G r tol : Rat}
    (_ : 0 < G) (_ : 0 < r) (_ : 0 < tol),
    (∃ sigma : Rat, 0 < sigma
      ∧ speed G sigma r < tol)
      ∧ (∃ sigma : Rat, 0 < sigma
        ∧ angular G sigma r < tol)
      ∧ (∃ sigma : Rat, 0 < sigma
        ∧ peakSpeed G sigma < tol) :=
  tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {G sigma r : Rat} (_ : 0 < G)
    (_ : 0 < sigma) (_ : 0 < r),
    speed G sigma r ≠ sharpSpeed G r
      ∧ angular G sigma r ≠ 0
      ∧ peakSpeed G sigma ≠ 0
      ∧ speed G sigma r ≠ 0
      ∧ circFrac sigma r ≠ 1 :=
  finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {G sigma r t : Rat}
    (_ : 0 < G) (_ : 0 < sigma) (_ : 0 < r)
    (_ : 0 < t),
    (∃ G2 : Rat, speed G2 sigma r = t
      ∧ ∀ G3 : Rat, speed G3 sigma r = t → G3 = G2)
      ∧ (∃ s2 : Rat, 0 < s2
        ∧ peakSpeed G s2 = t
        ∧ ∀ s3 : Rat, 0 < s3
          → peakSpeed G s3 = t → s3 = s2)
      ∧ speed G sigma (partner sigma r)
        = speed G sigma r
      ∧ (∃ r2 : Rat, 0 < r2
        ∧ speed G sigma r2 = peakSpeed G sigma) :=
  driven_attainment

public theorem core_regimes_challenge :
    ∀ {G sigma r : Rat}
    (_ : 0 < sigma) (_ : 0 < r),
    speed G 0 r = sharpSpeed G r
      ∧ angular G 0 r = G / (r * r)
      ∧ circFrac 0 r = 1
      ∧ speed G sigma (sigma / 2)
        = 4 / 5 * peakSpeed G sigma
      ∧ speed G sigma (2 * sigma)
        = 4 / 5 * peakSpeed G sigma
      ∧ speed G sigma (sigma / 2)
        = speed G sigma (2 * sigma) :=
  core_regimes

public theorem scaling_regimes_challenge :
    ∀ {G sigma r k : Rat}
    (_ : 0 < G) (_ : 0 < sigma) (_ : 0 < r)
    (_ : 0 < k),
    speed (k * G) (k * sigma) (k * r)
        = speed G sigma r
      ∧ speed G (k * sigma) (k * r)
        = speed G sigma r / k
      ∧ angular (k * G) (k * sigma) (k * r)
        = angular G sigma r / k
      ∧ partner (k * sigma) (k * r)
        = k * partner sigma r
      ∧ speed G sigma r ≤ G * r / (sigma * sigma)
      ∧ angular G sigma r ≤ G / (sigma * sigma) :=
  scaling_regimes

public theorem degeneracy_obstruction_challenge :
    ∀ {G sigma r : Rat},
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
      ∧ angular G (-sigma) r = angular G sigma r :=
  degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {G sigma r r1 r2 : Rat} (_ : 0 < G)
    (_ : 0 < sigma) (_ : 0 < r)
    (_ : 0 < r1) (_ : r1 < r2),
    ¬ peakSpeed G sigma < speed G sigma r
      ∧ ¬ (r1 * r2 = sigma * sigma
        ∧ speed G sigma r1 ≠ speed G sigma r2)
      ∧ ¬ (r2 ≤ sigma
        ∧ speed G sigma r2 ≤ speed G sigma r1)
      ∧ ¬ (sigma ≤ r1
        ∧ speed G sigma r1 ≤ speed G sigma r2)
      ∧ ¬ 1 ≤ circFrac sigma r
      ∧ ¬ sharpSpeed G r ≤ speed G sigma r :=
  falsification_kill_criteria

public theorem capstone_vortex_core_interface_challenge :
    ∀ {G sigma r : Rat} (_ : 0 < G)
    (_ : 0 < sigma) (_ : 0 < r),
    speed G sigma r ≤ peakSpeed G sigma
      ∧ speed G sigma sigma = peakSpeed G sigma
      ∧ speed G sigma (partner sigma r)
        = speed G sigma r
      ∧ recoveredSq G r (angular G sigma r)
        = sigma * sigma
      ∧ recoveredWidthFromPeak G (peakSpeed G sigma)
        = sigma
      ∧ speed G sigma r < sharpSpeed G r
      ∧ circFrac sigma r < 1 :=
  capstone_vortex_core_interface
