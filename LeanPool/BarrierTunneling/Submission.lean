/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/


module

meta import LeanPoolLinters.Challenge

public import LeanPool.BarrierTunneling.Basic
public import LeanPool.BarrierTunneling.Decay
public import LeanPool.BarrierTunneling.Falsification
public import LeanPool.BarrierTunneling.ResonanceFlux
public import LeanPool.BarrierTunneling.Thickness

namespace LeanPool.BarrierTunneling

challenge_pair

theorem profile_closed_form_challenge :
    ∀ {a0 q : Rat}
    (_ha0 : 0 < a0) (_hq0 : 0 < q) (_hq1 : q < 1)
    (n : Nat),
    profile a0 q n = amplitude a0 q n
      ∧ profile a0 q (n + 1) = q * profile a0 q n
      ∧ 0 < profile a0 q n
      ∧ profile a0 q (n + 1) < profile a0 q n := profile_closed_form

theorem transmission_pow_form_challenge :
    ∀ {q : Rat}
    (_hq0 : 0 < q) (_hq1 : q ≤ 1) (n : Nat),
    transmission q n = (q ^ 2) ^ n
      ∧ transmission q n = q ^ (2 * n)
      ∧ 0 < transmission q n
      ∧ transmission q n ≤ 1
      ∧ (q < 1 → 0 < n → transmission q n < 1) := transmission_pow_form

theorem transmission_strict_anti_challenge :
    ∀ {q : Rat}
    (_hq0 : 0 < q) (_hq1 : q < 1) (n m : Nat),
    (n < m → transmission q m < transmission q n)
      ∧ (n ≤ m → transmission q m ≤ transmission q n)
      ∧ transmission q (n + 1)
          = q ^ 2 * transmission q n
      ∧ transmission q (n + m)
          = transmission q n * transmission q m := transmission_strict_anti

theorem heterogeneous_product_bounds_challenge :
    ∀ {lo hi : Rat} (_hlo : 0 ≤ lo)
    (factors : List Rat)
    (_h : ∀ f ∈ factors, lo ≤ f ∧ f ≤ hi),
    lo ^ factors.length ≤ prodFactors factors
      ∧ prodFactors factors ≤ hi ^ factors.length
      ∧ (∀ q : Rat, ∀ n : Nat,
          prodFactors (List.replicate n q) = q ^ n) := heterogeneous_product_bounds

theorem geometric_stored_sum_challenge :
    ∀ {r : Rat}
    (_hr0 : 0 ≤ r) (_hr1 : r < 1) (n : Nat),
    geomSum r n = (1 - r ^ n) / (1 - r)
      ∧ geomSum r (n + 1) ≥ 1
      ∧ geomSum r n ≤ 1 / (1 - r)
      ∧ geomSum r n ≤ geomSum r (n + 1) := geometric_stored_sum

theorem exponential_suppression_challenge :
    ∀ {q c : Rat}
    (_hq0 : 0 < q) (_hqc : q ≤ c) (_hc1 : c < 1)
    (n : Nat),
    transmission q n ≤ (c ^ 2) ^ n
      ∧ transmission q (2 * n)
          = (transmission q n) ^ 2
      ∧ (q ≤ 1 / 2 → transmission q n ≤ (1 / 4) ^ n)
      ∧ transmission c n = (c ^ 2) ^ n := exponential_suppression

theorem thickness_minimal_challenge :
    ∀ {q eps : Rat}
    (_hq0 : 0 < q) (_hq1 : q < 1) (_heps : 0 < eps),
    ∃ N : Nat, transmission q N ≤ eps
      ∧ (∀ n : Nat, N ≤ n → transmission q n ≤ eps)
      ∧ (∀ k : Nat, k < N → eps < transmission q k) := thickness_minimal

theorem exact_thresholds_challenge :
    ∀ (n : Nat),
    (transmission (1 / 2) n ≤ 1 / 1000 ↔ 5 ≤ n)
      ∧ (transmission (2 / 3) n ≤ 1 / 100 ↔ 6 ≤ n)
      ∧ (transmission (1 / 3) n ≤ 1 / 1000000
          ↔ 7 ≤ n) := exact_thresholds

theorem resonance_exception_challenge :
    ∀ {q d eps : Rat}
    (_hq0 : 0 < q) (_hq1 : q < 1) (_heps : 0 < eps),
    (d = 0 → ∀ n : Nat,
        resonantTransmission q n d = 1)
      ∧ (d = 0 → eps < 1 → ∀ n : Nat,
          eps < resonantTransmission q n d)
      ∧ (0 < d → ∃ N : Nat,
          ∀ n : Nat, N ≤ n →
            resonantTransmission q n d ≤ eps) := resonance_exception

theorem resonance_threshold_challenge :
    ∀ {q d eps : Rat}
    (_hq : 0 < q) (_hd : 0 ≤ d)
    (_heps0 : 0 < eps) (_heps1 : eps < 1) (n : Nat),
    (1 / 2 ≤ resonantTransmission q n d
        ↔ d ≤ (q ^ n) ^ 2)
      ∧ (resonantTransmission q n d ≤ eps
          ↔ (1 - eps) * (q ^ n) ^ 2 ≤ eps * d)
      ∧ (1 - eps ≤ resonantTransmission q n d
          ↔ (1 - eps) * d ≤ eps * (q ^ n) ^ 2) := resonance_threshold

theorem flux_balance_resonant_challenge :
    ∀ {q d incident : Rat}
    (_hq : 0 < q) (_hd : 0 ≤ d) (n : Nat),
    resonantReflection q n d
        + resonantTransmission q n d = 1
      ∧ incident * resonantReflection q n d
          + incident * resonantTransmission q n d
          = incident
      ∧ 0 ≤ resonantReflection q n d
      ∧ resonantReflection q n d ≤ 1
      ∧ 0 ≤ resonantTransmission q n d
      ∧ resonantTransmission q n d ≤ 1 := flux_balance_resonant

theorem flux_balance_amplitudes_challenge :
    ∀ {incident r t a q : Rat} (n : Nat),
    (r ^ 2 + t ^ 2 = 1 →
        amplitudeFlux incident r
          + amplitudeFlux incident t = incident)
      ∧ (0 ≤ a → r ^ 2 + t ^ 2 + a = 1 →
          amplitudeFlux incident r
            + amplitudeFlux incident t
            + incident * a = incident)
      ∧ (0 ≤ incident → 0 ≤ a →
          r ^ 2 + t ^ 2 + a = 1 →
          amplitudeFlux incident t
            ≤ incident * (1 - a))
      ∧ (r ^ 2 + (q ^ n) ^ 2 = 1 →
          r ^ 2 = 1 - (q ^ 2) ^ n) := flux_balance_amplitudes

theorem identifiability_tradeoff_challenge :
    ∀ (q : Rat)
    (m n : Nat),
    transmission (q ^ m) n = transmission q (m * n)
      ∧ amplitude 1 (q ^ m) n = amplitude 1 q (m * n)
      ∧ transmission (1 / 4) 1 = 1 / 16
      ∧ transmission (1 / 2) 2 = 1 / 16
      ∧ (1 : Rat) / 4 ≠ 1 / 2
      ∧ (1 : Nat) ≠ 2 := identifiability_tradeoff

theorem identifiability_restored_challenge :
    ∀ {q p : Rat}
    (_hq : 0 < q) (_hp : 0 < p) (n : Nat),
    transmission q (n + 1) / transmission q n = q ^ 2
      ∧ (transmission q (n + 1) / transmission q n
          = transmission p (n + 1)
            / transmission p n → q = p)
      ∧ (0 < n → transmission q n = transmission p n
          → q = p) := identifiability_restored

theorem falsification_criteria_challenge :
    ∀ {q d incident : Rat}
    (_hq0 : 0 < q) (_hq1 : q < 1) (_hd : 0 ≤ d)
    (n : Nat),
    transmission q (n + 1) < transmission q n
      ∧ transmission q (n + 1) / transmission q n
          = transmission q (n + 2)
            / transmission q (n + 1)
      ∧ transmission q n ≤ 1
      ∧ 0 < transmission q n
      ∧ reflectedFlux incident q n
          + transmittedFlux incident q n = incident
      ∧ (d = 0 → resonantTransmission q n d = 1)
      ∧ (0 < d → ∃ N : Nat,
          resonantTransmission q N d ≤ 1 / 1000)
      ∧ (∀ lo hi : Rat, 0 ≤ lo →
          ∀ factors : List Rat,
            (∀ f ∈ factors, lo ≤ f ∧ f ≤ hi) →
            lo ^ factors.length ≤ prodFactors factors
              ∧ prodFactors factors
                  ≤ hi ^ factors.length) := falsification_criteria

theorem capstone_barrier_tunneling_challenge :
    (∀ a0 q : Rat, 0 < a0 → 0 < q → q < 1 →
        ∀ n : Nat, profile a0 q n = amplitude a0 q n)
      ∧ (∀ q : Rat, 0 < q → q < 1 → ∀ n m : Nat,
          n < m → transmission q m < transmission q n)
      ∧ (∀ q eps : Rat, 0 < q → q < 1 → 0 < eps →
          ∃ N : Nat, transmission q N ≤ eps
            ∧ ∀ k : Nat, k < N → eps < transmission q k)
      ∧ (∀ n : Nat,
          transmission (1 / 2) n ≤ 1 / 1000 ↔ 5 ≤ n)
      ∧ (∀ q : Rat, 0 < q → ∀ n : Nat,
          resonantTransmission q n 0 = 1)
      ∧ (∀ q d : Rat, 0 < q → q < 1 → 0 < d →
          ∃ N : Nat,
            resonantTransmission q N d ≤ 1 / 1000)
      ∧ (∀ q d incident : Rat, 0 < q → 0 ≤ d →
          ∀ n : Nat,
            incident * resonantReflection q n d
              + incident * resonantTransmission q n d
              = incident)
      ∧ transmission (1 / 4) 1 = transmission (1 / 2) 2
      ∧ (∀ q : Rat, 0 < q → ∀ n : Nat,
          transmission q (n + 1) / transmission q n
            = q ^ 2) := capstone_barrier_tunneling

end LeanPool.BarrierTunneling
