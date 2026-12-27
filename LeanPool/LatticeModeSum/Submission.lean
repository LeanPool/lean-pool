/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.LatticeModeSum.Basic
public import LeanPool.LatticeModeSum.Spectrum
public import LeanPool.LatticeModeSum.Energy
public import LeanPool.LatticeModeSum.Thermo
public import LeanPool.LatticeModeSum.Cutoff
public import LeanPool.LatticeModeSum.Falsification

namespace LeanPool.LatticeModeSum

challenge_pair

theorem sumPow_closed_forms_challenge :
    ∀ (n : Nat),
      sumPow 0 n = n
      ∧ sumPow 1 n = n * (n + 1) / 2
      ∧ sumPow 2 n = n * (n + 1) * (2 * n + 1) / 6
      ∧ sumPow 3 n = (n * (n + 1) / 2) ^ 2
      ∧ sumPow 3 n = (sumPow 1 n) ^ 2 := sumPow_closed_forms

theorem spectrum_bounds_challenge :
    ∀ {f0 : Rat} {k N : Nat}, 0 < f0 → 1 ≤ k → k ≤ N →
      0 < modeFreq f0 k N
      ∧ modeFreq f0 k N < f0
      ∧ 0 < modeFreqSq f0 k N
      ∧ modeFreqSq f0 k N < f0 ^ 2
      ∧ waveNumber k N ≤ dispersion k N
      ∧ dispersion k N ≤ 2 * waveNumber k N
      ∧ dispersion k N < 1
      ∧ (waveNumber k N) ^ 2 ≤ dispersion k N
      ∧ 0 < dispersion k N := spectrum_bounds

theorem spectrum_spacing_monotone_challenge :
    ∀ {f0 : Rat} {k j N : Nat}, 0 < f0 → 1 ≤ k → k < j → j ≤ N →
      modeFreq f0 (k + 1) N - modeFreq f0 k N
        = f0 / ((N : Rat) + 1)
      ∧ modeFreq f0 k N < modeFreq f0 j N
      ∧ modeFreqSq f0 k N < modeFreqSq f0 j N
      ∧ dispersion k N < dispersion j N
      ∧ modeFreq f0 1 N = f0 / ((N : Rat) + 1)
      ∧ f0 - modeFreq f0 N N = f0 / ((N : Rat) + 1)
      ∧ modeFreq f0 k N = k * modeFreq f0 1 N := spectrum_spacing_monotone

theorem dos_count_exact_challenge :
    ∀ {f0 : Rat} {N M M1 M2 : Nat}, 0 < f0 → M ≤ N → M1 ≤ M2 → M2 ≤ N →
      countLE N M = M
      ∧ countLE N N = N
      ∧ countLE N M2 - countLE N M1 = M2 - M1
      ∧ (∀ k : Nat, 1 ≤ k → k ≤ N →
          (modeFreq f0 k N ≤ f0 * M / ((N : Rat) + 1)
            ↔ k ≤ M))
      ∧ (∀ k : Nat, 1 ≤ k → k ≤ N →
          modeFreq f0 k N ≤ modeFreq f0 N N) := dos_count_exact

theorem mode_freq_sum_exact_challenge :
    ∀ {f0 : Rat} {N : Nat}, 0 < f0 → 1 ≤ N →
      modeSum (fun k => modeFreq f0 k N) N = f0 * N / 2
      ∧ modeSum (fun k => modeFreq f0 k N) N / N
        = f0 / 2
      ∧ 0 < modeSum (fun k => modeFreq f0 k N) N
      ∧ modeSum (fun k => modeFreq f0 k N) N < f0 * N := mode_freq_sum_exact

theorem squared_and_dispersion_sums_challenge :
    ∀ {f0 : Rat} {N : Nat}, 0 < f0 → 1 ≤ N →
      modeSum (fun k => modeFreqSq f0 k N) N
        = f0 ^ 2 * N * (2 * N + 1)
          / (6 * ((N : Rat) + 1))
      ∧ modeSum (fun k => dispersion k N) N
        = N - N * (2 * N + 1) / (6 * ((N : Rat) + 1))
      ∧ (N : Rat) / 2
        < modeSum (fun k => dispersion k N) N
      ∧ modeSum (fun k => dispersion k N) N < N
      ∧ 0 < modeSum (fun k => modeFreqSq f0 k N) N := squared_and_dispersion_sums

theorem zero_point_total_exact_challenge :
    ∀ {h f0 : Rat} {N : Nat}, 0 < h → 0 < f0 → 1 ≤ N →
      modeSum (fun k =>
        zeroPointMode h (modeFreq f0 k N)) N
        = h * f0 * N / 4
      ∧ modeSum (fun k =>
          zeroPointMode h (modeFreq f0 k N)) N / N
        = h * f0 / 4
      ∧ 0 < modeSum (fun k =>
          zeroPointMode h (modeFreq f0 k N)) N := zero_point_total_exact

theorem equipartition_total_challenge :
    ∀ {T : Rat} {N : Nat}, 0 ≤ T →
      equipartitionMode T = T
      ∧ modeSum (fun _ => T / 2) N = N * T / 2
      ∧ modeSum (fun _ => equipartitionMode T) N
        = N * T
      ∧ 0 ≤ modeSum (fun _ => equipartitionMode T) N
      ∧ modeSum (fun _ => equipartitionMode T) N
        = modeSum (fun _ => T / 2) N
          + modeSum (fun _ => T / 2) N := equipartition_total

theorem thermal_surrogate_bounds_challenge :
    ∀ {T f0 : Rat} {N : Nat}, 0 < T → 0 < f0 →
      0 ≤ modeSum (fun k =>
        thermalMode T (modeFreq f0 k N)) N
      ∧ modeSum (fun k =>
          thermalMode T (modeFreq f0 k N)) N ≤ N * T
      ∧ (N : Rat) * (T ^ 2 / (T + f0))
        ≤ modeSum (fun k =>
            thermalMode T (modeFreq f0 k N)) N
      ∧ (f0 ≤ T → (N : Rat) * T / 2
          ≤ modeSum (fun k =>
              thermalMode T (modeFreq f0 k N)) N) := thermal_surrogate_bounds

theorem heat_capacity_classical_challenge :
    ∀ {e0 T d : Rat} {N : Nat}, 1 ≤ N → d ≠ 0 →
      (classicalEnergy e0 N (T + d)
        - classicalEnergy e0 N T) / d = N
      ∧ ((classicalEnergy e0 N (T + d)
          - classicalEnergy e0 N T) / d) / N = 1
      ∧ classicalEnergy e0 N (T + d)
        - classicalEnergy e0 N T = N * d
      ∧ (0 < d → classicalEnergy e0 N T
          < classicalEnergy e0 N (T + d)) := heat_capacity_classical

theorem heat_capacity_surrogate_bounds_challenge :
    ∀ {T f0 : Rat} {N : Nat}, 0 < T → 0 < f0 → 1 ≤ N →
      0 ≤ modeSum (fun k =>
        heatCapMode T (modeFreq f0 k N)) N
      ∧ modeSum (fun k =>
          heatCapMode T (modeFreq f0 k N)) N ≤ N
      ∧ modeSum (fun k =>
          heatCapMode T (modeFreq f0 k N)) N / N ≤ 1
      ∧ (f0 ≤ T → 3 * (N : Rat) / 4
          ≤ modeSum (fun k =>
              heatCapMode T (modeFreq f0 k N)) N) := heat_capacity_surrogate_bounds

theorem per_site_limit_enclosures_challenge :
    ∀ {h f0 : Rat} {M N : Nat}, 0 < h → 0 < f0 → 1 ≤ N → M ≤ N →
      modeSum (fun k => modeFreq f0 k N) N / N = f0 / 2
      ∧ modeSum (fun k =>
          zeroPointMode h (modeFreq f0 k N)) N / N
        = h * f0 / 4
      ∧ modeSum (fun k => modeFreqSq f0 k N) N / N
        = f0 ^ 2 / 3
          - f0 ^ 2 / (6 * ((N : Rat) + 1))
      ∧ modeSum (fun k => dispersion k N) N / N
        = 2 / 3 + 1 / (6 * ((N : Rat) + 1))
      ∧ modeSum (fun k => modeFreqSq f0 k N) N / N
        < f0 ^ 2 / 3
      ∧ 2 / 3 < modeSum (fun k => dispersion k N) N / N
      ∧ 1 / (6 * ((N : Rat) + 1))
        ≤ 1 / (6 * ((M : Rat) + 1)) := per_site_limit_enclosures

theorem cutoff_sum_exact_diverges_challenge :
    ∀ {delta B : Rat} {K J : Nat}, 0 < delta → 2 * B / delta < K → K ≤ J →
      modeSum (fun k => cutoffFreq delta k) K
        = delta * K * (K + 1) / 2
      ∧ B < modeSum (fun k => cutoffFreq delta k) K
      ∧ B < modeSum (fun k => cutoffFreq delta k) J
      ∧ modeSum (fun k => cutoffFreq delta k) K
        ≤ modeSum (fun k => cutoffFreq delta k) J := cutoff_sum_exact_diverges

theorem cutoff_doubling_obstruction_challenge :
    ∀ {delta : Rat} {K : Nat}, 0 < delta → 1 ≤ K →
      modeSum (fun k => cutoffFreq delta k) (2 * K)
        = (4 - 2 / ((K : Rat) + 1))
          * modeSum (fun k => cutoffFreq delta k) K
      ∧ 3 ≤ 4 - 2 / ((K : Rat) + 1)
      ∧ 4 - 2 / ((K : Rat) + 1) < 4
      ∧ modeSum (fun k => cutoffFreq delta k) (2 * K)
          - modeSum (fun k => cutoffFreq delta k) K
        = delta * K * (3 * K + 1) / 2 := cutoff_doubling_obstruction

theorem falsification_kill_criteria_challenge :
    ∀ {h f0 T : Rat} {N M K : Nat}, 0 < h → 0 < f0 → 0 < T → 1 ≤ N → M ≤ N → 1 ≤ K →
      (∀ obs : Rat, obs ≤ 2 / 3 →
        obs ≠ modeSum (fun k => dispersion k N) N / N)
      ∧ (∀ obs : Rat, f0 ^ 2 / 3 ≤ obs →
          obs ≠ modeSum (fun k =>
            modeFreqSq f0 k N) N / N)
      ∧ (∀ obs : Rat, 1 < obs →
          obs ≠ modeSum (fun k =>
            heatCapMode T (modeFreq f0 k N)) N / N)
      ∧ (∀ obs : Rat, obs < 3 ∨ 4 ≤ obs →
          obs ≠ 4 - 2 / ((K : Rat) + 1))
      ∧ countLE N M = M
      ∧ (∀ obs : Rat, obs ≠ h * f0 / 4 →
          obs ≠ modeSum (fun k =>
            zeroPointMode h (modeFreq f0 k N)) N / N) := falsification_kill_criteria

theorem capstone_lattice_mode_sum_challenge :
    ∀ {h f0 T delta B : Rat} {N M K J : Nat}, 0 < h → 0 < f0 → 0 < T → 0 < delta → 2 ≤ N → M ≤ N → 1 ≤ K → 2 * B / delta < K → K ≤ J →
      sumPow 1 N = N * (N + 1) / 2
      ∧ sumPow 2 N = N * (N + 1) * (2 * N + 1) / 6
      ∧ 0 < modeFreq f0 1 N ∧ modeFreq f0 N N < f0
      ∧ modeFreq f0 2 N - modeFreq f0 1 N
        = f0 / ((N : Rat) + 1)
      ∧ countLE N M = M
      ∧ modeSum (fun k => modeFreq f0 k N) N
        = f0 * N / 2
      ∧ modeSum (fun k => dispersion k N) N / N
        = 2 / 3 + 1 / (6 * ((N : Rat) + 1))
      ∧ modeSum (fun k =>
          zeroPointMode h (modeFreq f0 k N)) N / N
        = h * f0 / 4
      ∧ modeSum (fun _ => equipartitionMode T) N
        = N * T
      ∧ modeSum (fun k =>
          thermalMode T (modeFreq f0 k N)) N ≤ N * T
      ∧ modeSum (fun k =>
          heatCapMode T (modeFreq f0 k N)) N ≤ N
      ∧ modeSum (fun k => modeFreqSq f0 k N) N / N
        < f0 ^ 2 / 3
      ∧ B < modeSum (fun k => cutoffFreq delta k) J
      ∧ 3 ≤ 4 - 2 / ((K : Rat) + 1)
      ∧ 4 - 2 / ((K : Rat) + 1) < 4 := capstone_lattice_mode_sum

end LeanPool.LatticeModeSum
