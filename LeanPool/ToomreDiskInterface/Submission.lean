/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.ToomreDiskInterface.Attainment
public import LeanPool.ToomreDiskInterface.Basic
public import LeanPool.ToomreDiskInterface.Evolution
public import LeanPool.ToomreDiskInterface.Falsification
public import LeanPool.ToomreDiskInterface.Interval
public import LeanPool.ToomreDiskInterface.Regimes

open LeanPool.ToomreDiskInterface

challenge_pair

public theorem disk_profile_exact_challenge :
    ∀ {K B v sigma k : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hv : 0 < v)
    (_hs : 0 ≤ sigma)
    (_hk : 0 ≤ k),
    dispSq v sigma = v * v + sigma * sigma
      ∧ v * v ≤ dispSq v sigma
      ∧ 0 < dispSq v sigma
      ∧ omegaSq K B (dispSq v sigma) 0 = K
      ∧ drive K B (dispSq v sigma) k
        = -omegaSq K B (dispSq v sigma) k
      ∧ omegaSq K B (dispSq v sigma) k
        = K - B * k + dispSq v sigma * k * k
      ∧ (k < K / B →
          0 < omegaSq K B (dispSq v sigma) k)
      ∧ (B / dispSq v sigma ≤ k →
          0 < omegaSq K B (dispSq v sigma) k) := disk_profile_exact

public theorem dispersion_minimum_challenge :
    ∀ {K B D k : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hD : 0 < D),
    0 < peakK B D
      ∧ omegaSq K B D (peakK B D)
        = minOmegaSq K B D
      ∧ minOmegaSq K B D ≤ omegaSq K B D k
      ∧ (omegaSq K B D k = minOmegaSq K B D
          ↔ k = peakK B D)
      ∧ omegaSq K B D k
        = minOmegaSq K B D
          + D * (k - peakK B D) * (k - peakK B D)
      ∧ drive K B D (peakK B D) = growthSq K B D
      ∧ growthSq K B D = -minOmegaSq K B D := dispersion_minimum

public theorem stability_threshold_challenge :
    ∀ {K B D : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hD : 0 < D),
    (1 ≤ qSq K B D ↔ critDispSq K B ≤ D)
      ∧ (1 < qSq K B D ↔ critDispSq K B < D)
      ∧ (qSq K B D < 1 ↔ D < critDispSq K B)
      ∧ (0 ≤ minOmegaSq K B D ↔ 1 ≤ qSq K B D)
      ∧ (0 < minOmegaSq K B D ↔ 1 < qSq K B D)
      ∧ (minOmegaSq K B D < 0 ↔ qSq K B D < 1)
      ∧ ((∀ k : Rat, 0 ≤ k →
            0 ≤ omegaSq K B D k)
          ↔ 1 ≤ qSq K B D)
      ∧ ((∀ k : Rat, 0 ≤ k →
            0 < omegaSq K B D k)
          ↔ 1 < qSq K B D)
      ∧ ((∃ k : Rat, 0 ≤ k ∧ omegaSq K B D k < 0)
          ↔ qSq K B D < 1) := stability_threshold

public theorem unstable_band_challenge :
    ∀ {K B D k : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hD : 0 < D),
    (omegaSq K B D k < 0
      ↔ (k - peakK B D) * (k - peakK B D)
        < bandHalfSq K B D)
      ∧ (omegaSq K B D k = 0
        ↔ (k - peakK B D) * (k - peakK B D)
          = bandHalfSq K B D)
      ∧ (0 < omegaSq K B D k
        ↔ bandHalfSq K B D
          < (k - peakK B D) * (k - peakK B D))
      ∧ (0 < bandHalfSq K B D ↔ qSq K B D < 1)
      ∧ (omegaSq K B D k < 0 → K / B < k ∧ k < B / D)
      ∧ omegaSq K B D k
        = D * ((k - peakK B D) * (k - peakK B D)
          - bandHalfSq K B D) := unstable_band

public theorem monotonicity_readouts_challenge :
    ∀ {K B D1 D2 k : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hD1 : 0 < D1)
    (_hD : D1 < D2)
    (_hk : k ≠ 0),
    omegaSq K B D1 k < omegaSq K B D2 k
      ∧ omegaSq K B D2 k - omegaSq K B D1 k
        = (D2 - D1) * k * k
      ∧ minOmegaSq K B D1 < minOmegaSq K B D2
      ∧ minOmegaSq K B D2 - minOmegaSq K B D1
        = B * B * (D2 - D1) / (4 * D1 * D2)
      ∧ peakK B D2 < peakK B D1
      ∧ qSq K B D1 < qSq K B D2
      ∧ growthSq K B D2 < growthSq K B D1 := monotonicity_readouts

public theorem cross_readout_consistency_challenge :
    ∀ {K B D v sigma r1 r2 : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hD : 0 < D)
    (_hDeq : D = dispSq v sigma)
    (_h1 : omegaSq K B D r1 = 0)
    (_h2 : omegaSq K B D r2 = 0)
    (_hne : r1 ≠ r2),
    recoveredDispSqPeak B (peakK B D) = D
      ∧ recoveredDispSqMin K B (minOmegaSq K B D) = D
      ∧ recoveredWidthSq D v = sigma * sigma
      ∧ minOmegaSq K B D + B * peakK B D / 2 = K
      ∧ qSq K B D * B * peakK B D = 2 * K
      ∧ minOmegaSq K B D = K - K / qSq K B D
      ∧ growthSq K B D = K / qSq K B D - K
      ∧ r1 + r2 = B / D
      ∧ r1 * r2 = K / D := cross_readout_consistency

public theorem width_elimination_challenge :
    ∀ {K B v sigma : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hv : 0 < v)
    (_hs : 0 ≤ sigma),
    (1 ≤ qSq K B (dispSq v sigma)
      ↔ critWidthSq K B v ≤ sigma * sigma)
      ∧ (1 < qSq K B (dispSq v sigma)
        ↔ critWidthSq K B v < sigma * sigma)
      ∧ (qSq K B (dispSq v sigma) < 1
        ↔ sigma * sigma < critWidthSq K B v)
      ∧ (sigma * sigma = critWidthSq K B v →
          qSq K B (dispSq v sigma) = 1
          ∧ minOmegaSq K B (dispSq v sigma) = 0
          ∧ ∀ k : Rat, 0 ≤ k →
              0 ≤ omegaSq K B (dispSq v sigma) k)
      ∧ (qSq K B (v * v) < 1 →
          0 < critWidthSq K B v) := width_elimination

public theorem interval_peak_bounds_challenge :
    ∀ {B D lo hi : Rat}
    (_hB : 0 < B)
    (_hD : 0 < D)
    (_hlo : 0 < lo)
    (_hlo_le : lo ≤ peakK B D)
    (_hhi_le : peakK B D ≤ hi),
    recoveredDispSqPeak B hi ≤ D
      ∧ D ≤ recoveredDispSqPeak B lo
      ∧ recoveredDispSqPeak B lo
          - recoveredDispSqPeak B hi
        = B * (hi - lo) / (2 * lo * hi)
      ∧ (∃ p : Rat, lo ≤ p ∧ p ≤ hi
          ∧ recoveredDispSqPeak B p
            = recoveredDispSqPeak B hi)
      ∧ (∃ p : Rat, lo ≤ p ∧ p ≤ hi
          ∧ recoveredDispSqPeak B p
            = recoveredDispSqPeak B lo) := interval_peak_bounds

public theorem interval_min_bounds_challenge :
    ∀ {K B D lo hi : Rat}
    (_hB : 0 < B)
    (_hD : 0 < D)
    (_hlo_le : lo ≤ minOmegaSq K B D)
    (_hhi_le : minOmegaSq K B D ≤ hi)
    (_hhi : hi < K),
    recoveredDispSqMin K B lo ≤ D
      ∧ D ≤ recoveredDispSqMin K B hi
      ∧ recoveredDispSqMin K B hi
          - recoveredDispSqMin K B lo
        = B * B * (hi - lo)
          / (4 * (K - hi) * (K - lo))
      ∧ (∃ m : Rat, lo ≤ m ∧ m ≤ hi
          ∧ recoveredDispSqMin K B m
            = recoveredDispSqMin K B lo)
      ∧ (∃ m : Rat, lo ≤ m ∧ m ≤ hi
          ∧ recoveredDispSqMin K B m
            = recoveredDispSqMin K B hi) := interval_min_bounds

public theorem interval_common_width_challenge :
    ∀ {B1 B2 v1 v2 sigma lo1 hi1 lo2 hi2 : Rat}
    (_hB1 : 0 < B1)
    (_hB2 : 0 < B2)
    (_hv1 : 0 < v1)
    (_hv2 : 0 < v2)
    (_hlo1 : 0 < lo1)
    (_hlo2 : 0 < lo2)
    (_h1lo : lo1 ≤ peakK B1 (dispSq v1 sigma))
    (_h1hi : peakK B1 (dispSq v1 sigma) ≤ hi1)
    (_h2lo : lo2 ≤ peakK B2 (dispSq v2 sigma))
    (_h2hi : peakK B2 (dispSq v2 sigma) ≤ hi2),
    recoveredWidthSqPeak B1 v1 hi1 ≤ sigma * sigma
      ∧ sigma * sigma
        ≤ recoveredWidthSqPeak B1 v1 lo1
      ∧ recoveredWidthSqPeak B2 v2 hi2
        ≤ sigma * sigma
      ∧ sigma * sigma
        ≤ recoveredWidthSqPeak B2 v2 lo2
      ∧ recoveredWidthSqPeak B1 v1 hi1
        ≤ recoveredWidthSqPeak B2 v2 lo2
      ∧ recoveredWidthSqPeak B2 v2 hi2
        ≤ recoveredWidthSqPeak B1 v1 lo1
      ∧ ¬ (recoveredWidthSqPeak B1 v1 lo1
            < recoveredWidthSqPeak B2 v2 hi2
          ∨ recoveredWidthSqPeak B2 v2 lo2
            < recoveredWidthSqPeak B1 v1 hi1) := interval_common_width

public theorem evolution_closed_form_challenge :
    ∀ {K B D0 d k0 h drv E0 T : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hd : 0 < d)
    (_hh : 0 < h)
    (_hdrive : 0 < drv)
    (_hE : 0 < E0),
    (∀ n : Nat, ramp D0 d (n + 1)
      = ramp D0 d n + d)
      ∧ (∀ n : Nat, energyAt h drv E0 (n + 1)
          = ampFactor h drv
            * energyAt h drv E0 n)
      ∧ (∃ N : Nat, ∀ n : Nat, N ≤ n →
          1 < qSq K B (ramp D0 d n)
          ∧ ∀ k : Rat, 0 ≤ k →
              0 < omegaSq K B (ramp D0 d n) k)
      ∧ (∃ n : Nat, T < energyAt h drv E0 n)
      ∧ (∀ n : Nat, drive K B (ramp D0 d n) k0
          = drive K B D0 k0 - n * (d * k0 * k0)) := evolution_closed_form

public theorem accumulation_bounds_challenge :
    ∀ {K B D0 d k h drv E0 : Rat}
    (_hfac : ampFactor h drv ≠ 1)
    (_hfac_ge : 1 ≤ ampFactor h drv)
    (_hE : 0 ≤ E0)
    (n : Nat),
    accumEnergy h drv E0 n
        = E0 * (ampFactor h drv ^ n - 1)
          / (ampFactor h drv - 1)
      ∧ n * E0 ≤ accumEnergy h drv E0 n
      ∧ 0 ≤ accumEnergy h drv E0 n
      ∧ accumLinear (drive K B D0 k)
            (-(d * k * k)) n
          = n * drive K B D0 k
            - d * k * k
              * ((n : Rat) * ((n : Rat) - 1) / 2) := accumulation_bounds

public theorem tolerance_attainment_challenge :
    ∀ {K B v T eps h drv E0 : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hv : 0 < v)
    (_hT : T < K)
    (_heps : 0 < eps)
    (_hh : 0 < h)
    (_hdrive : 0 < drv)
    (_hE : 0 < E0),
    (∃ w : Rat, 0 ≤ w
      ∧ 1 ≤ qSq K B (v * v + w))
    ∧ (∃ w : Rat, 0 ≤ w
        ∧ T < minOmegaSq K B (v * v + w))
    ∧ (∃ w : Rat, 0 ≤ w
        ∧ peakK B (v * v + w) < eps)
    ∧ (∃ w : Rat, 0 ≤ w
        ∧ growthSq K B (v * v + w) < eps)
    ∧ (∃ n : Nat, T < energyAt h drv E0 n) := tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {K B v sigma h drv E0 : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hv : 0 < v)
    (_hsharp : 1 < qSq K B (v * v))
    (_hfac : 0 < ampFactor h drv)
    (_hE : 0 < E0),
    (qSq K B (dispSq v sigma) = 1
      ↔ sigma * sigma = critWidthSq K B v)
    ∧ critWidthSq K B v < 0
    ∧ (∀ s : Rat, qSq K B (dispSq v s) ≠ 1)
    ∧ peakK B (dispSq v sigma) ≠ 0
    ∧ minOmegaSq K B (dispSq v sigma) < K
    ∧ (∀ n : Nat, 0 < energyAt h drv E0 n) := finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {K B v p m q : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hp : 0 < p)
    (_hm : m < K)
    (_hq : 0 < q),
    peakK B (recoveredDispSqPeak B p) = p
      ∧ minOmegaSq K B (recoveredDispSqMin K B m) = m
      ∧ qSq K B (q * B * B / (4 * K)) = q
      ∧ (0 ≤ recoveredDispSqPeak B p - v * v
          ↔ v * v ≤ recoveredDispSqPeak B p)
      ∧ (0 ≤ recoveredDispSqMin K B m - v * v
          ↔ v * v ≤ recoveredDispSqMin K B m)
      ∧ (0 ≤ q * B * B / (4 * K) - v * v
          ↔ v * v ≤ q * B * B / (4 * K))
      ∧ (∀ D : Rat, 0 < D → peakK B D = p →
          D = recoveredDispSqPeak B p)
      ∧ (∀ D : Rat, 0 < D → minOmegaSq K B D = m →
          D = recoveredDispSqMin K B m)
      ∧ (∀ D : Rat, qSq K B D = q →
          D = q * B * B / (4 * K)) := driven_attainment

public theorem disk_regimes_challenge :
    ∀ {K B v sigma : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hv : 0 < v)
    (_hs : sigma ≠ 0),
    dispSq v 0 = v * v
      ∧ dispSq v v = 2 * (v * v)
      ∧ peakK B (dispSq v v)
          = peakK B (v * v) / 2
      ∧ qSq K B (dispSq v v)
          = 2 * qSq K B (v * v)
      ∧ minOmegaSq K B (dispSq v v)
          = K - B * B / (8 * (v * v))
      ∧ qSq K B (critDispSq K B) = 1
      ∧ minOmegaSq K B (critDispSq K B) = 0
      ∧ peakK B (dispSq v sigma)
          ≤ B / (2 * (sigma * sigma))
      ∧ K - B * B / (4 * (sigma * sigma))
          ≤ minOmegaSq K B (dispSq v sigma)
      ∧ 4 * K * (sigma * sigma) / (B * B)
          ≤ qSq K B (dispSq v sigma) := disk_regimes

public theorem scaling_regimes_challenge :
    ∀ {K B D k lam s : Rat}
    (_hB : 0 < B)
    (_hD : 0 < D)
    (_hlam : lam ≠ 0)
    (_hs : s ≠ 0),
    omegaSq (K / (lam * lam)) (B / lam) D (k / lam)
        = omegaSq K B D k / (lam * lam)
      ∧ peakK (B / lam) D = peakK B D / lam
      ∧ minOmegaSq (K / (lam * lam)) (B / lam) D
          = minOmegaSq K B D / (lam * lam)
      ∧ qSq (K / (lam * lam)) (B / lam) D
          = qSq K B D
      ∧ omegaSq (s * s * K) (s * s * B)
            (s * s * D) k
          = s * s * omegaSq K B D k
      ∧ peakK (s * s * B) (s * s * D) = peakK B D
      ∧ minOmegaSq (s * s * K) (s * s * B)
            (s * s * D)
          = s * s * minOmegaSq K B D
      ∧ qSq (s * s * K) (s * s * B) (s * s * D)
          = qSq K B D := scaling_regimes

public theorem degeneracy_obstruction_challenge :
    ∀ {K B v s D1 D2 : Rat}
    (_hs : s ≠ 0),
    peakK (2 * (s * s)) (s * s)
        = peakK (8 * (s * s)) (4 * (s * s))
      ∧ minOmegaSq K (2 * (s * s)) (s * s)
          = minOmegaSq K (4 * (s * s)) (4 * (s * s))
      ∧ qSq K (2 * (s * s)) (s * s)
          = qSq K (4 * (s * s)) (4 * (s * s))
      ∧ s * s ≠ 4 * (s * s)
      ∧ dispSq v (-s) = dispSq v s
      ∧ omegaSq K B D1 0 = omegaSq K B D2 0 := degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {K B v sigma k m h drv E0 : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hv : 0 < v)
    (_hq : 1 ≤ qSq K B (dispSq v sigma))
    (_hm : m < minOmegaSq K B (dispSq v sigma))
    (n : Nat),
    ¬ omegaSq K B (dispSq v sigma) k < 0
      ∧ omegaSq K B (dispSq v sigma) k ≠ m
      ∧ recoveredDispSqPeak B
            (peakK B (dispSq v sigma))
          = recoveredDispSqMin K B
            (minOmegaSq K B (dispSq v sigma))
      ∧ (omegaSq K B (dispSq v sigma) k < 0
          ↔ (k - peakK B (dispSq v sigma))
              * (k - peakK B (dispSq v sigma))
              < bandHalfSq K B (dispSq v sigma))
      ∧ energyAt h drv E0 (n + 1)
          = ampFactor h drv * energyAt h drv E0 n := falsification_kill_criteria

public theorem capstone_toomre_disk_interface_challenge :
    ∀ {K B v sigma k : Rat}
    (_hK : 0 < K)
    (_hB : 0 < B)
    (_hv : 0 < v)
    (_hs : 0 ≤ sigma),
    omegaSq K B (dispSq v sigma) k
        = minOmegaSq K B (dispSq v sigma)
          + dispSq v sigma
            * (k - peakK B (dispSq v sigma))
            * (k - peakK B (dispSq v sigma))
      ∧ (1 ≤ qSq K B (dispSq v sigma)
          ↔ critDispSq K B ≤ dispSq v sigma)
      ∧ (critWidthSq K B v ≤ sigma * sigma
          ↔ ∀ j : Rat, 0 ≤ j →
              0 ≤ omegaSq K B (dispSq v sigma) j)
      ∧ (sigma * sigma < critWidthSq K B v
          ↔ ∃ j : Rat, 0 ≤ j ∧
              omegaSq K B (dispSq v sigma) j < 0)
      ∧ recoveredDispSqPeak B
            (peakK B (dispSq v sigma))
          = dispSq v sigma
      ∧ recoveredDispSqMin K B
            (minOmegaSq K B (dispSq v sigma))
          = dispSq v sigma
      ∧ recoveredWidthSq (dispSq v sigma) v
          = sigma * sigma := capstone_toomre_disk_interface

public theorem joint_disk_readouts_iff_constraints_challenge :
    ∀ {K B D : Rat}, 0 < B → 0 < D → ∀ bands : DiskReadoutBands,
      fitsDiskReadouts K B D bands ↔ diskReadoutConstraints K B D bands :=
  joint_disk_readouts_iff_constraints

public theorem joint_width_feasibility_iff_challenge :
    ∀ {K B v : Rat}, 0 < B → ∀ bands : DiskReadoutBands,
      (∃ sigma : Rat, 0 ≤ sigma ∧ 0 < dispSq v sigma ∧
        fitsDiskReadouts K B (dispSq v sigma) bands) ↔
        ∃ D : Rat, 0 < D ∧ diskReadoutConstraints K B D bands ∧
          ∃ root : Rat, root * root = D - v * v :=
  joint_width_feasibility_iff

public theorem joint_width_endpoint_iff_challenge :
    ∀ {K B v endpoint : Rat}, 0 < K → 0 < B → ∀ bands : DiskReadoutBands,
      0 < bands.peakLower → 0 < bands.peakUpper →
      bands.minimumLower < K → bands.minimumUpper < K →
      (endpoint = jointDispersionLower K B bands ∨ endpoint = jointDispersionUpper K B bands) →
      ((∃ sigma : Rat, 0 ≤ sigma ∧ 0 < dispSq v sigma ∧ dispSq v sigma = endpoint ∧
        fitsDiskReadouts K B (dispSq v sigma) bands) ↔
        jointDispersionLower K B bands ≤ jointDispersionUpper K B bands ∧
          ∃ root : Rat, root * root = endpoint - v * v) :=
  joint_width_endpoint_iff
