/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CoupledWaveReflection.Attainment
public import LeanPool.CoupledWaveReflection.Basic
public import LeanPool.CoupledWaveReflection.Evolution
public import LeanPool.CoupledWaveReflection.Falsification
public import LeanPool.CoupledWaveReflection.Interface
meta import LeanPoolLinters.Challenge

open LeanPool.CoupledWaveReflection

challenge_pair

public theorem evolution_linear_reversible_challenge :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (s u : WaveState) (k : Rat) (t : Nat), evolve zL zR t (addState s u)
          = addState (evolve zL zR t s)
              (evolve zL zR t u) ∧ evolve zL zR t (scaleState k s)
            = scaleState k (evolve zL zR t s)
        ∧ evolve zL zR t zeroState = zeroState
        ∧ invStep zL zR (step zL zR s) = s ∧ step zL zR (invStep zL zR s) = s
        ∧ invEvolve zL zR t (evolve zL zR t s) = s :=
  _root_.LeanPool.CoupledWaveReflection.evolution_linear_reversible

public theorem finite_propagation_arrival_challenge :
∀ {zL zR : Rat} (s : WaveState) {N : Nat}
      (_hs : BoundedSupport s N) (t : Nat),
      BoundedSupport (evolve zL zR t s) (N + t)
        ∧ (∀ i, (evolve zL zR t s).lr i = s.lr (i + t))
        ∧ (∀ j, (evolve zL zR t s).rl j = s.rl (j + t))
        ∧ (∀ m i, (evolve zL zR (m + 1 + i) s).ll i
            = outL zL zR (s.lr m) (s.rl m))
        ∧ (∀ m j, (evolve zL zR (m + 1 + j) s).rr j
            = outR zL zR (s.lr m) (s.rl m)) ∧ ((∀ i, i < t → s.lr i = 0)
            → (∀ i, i < t → s.rl i = 0) → (∀ i, s.ll i = 0)
            → (∀ i, s.rr i = 0) → (∀ i, (evolve zL zR t s).ll i = 0)
              ∧ ∀ j, (evolve zL zR t s).rr j = 0) :=
  _root_.LeanPool.CoupledWaveReflection.finite_propagation_arrival

public theorem segment_energy_balance_challenge :
∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (s : WaveState) (n : Nat), segEnergy zL zR (step zL zR s) (n + 1)
          - segEnergy zL zR s (n + 1) = (s.lr (n + 1) * s.lr (n + 1)) / zL
            + (s.rl (n + 1) * s.rl (n + 1)) / zR
            - (s.ll n * s.ll n) / zL
            - (s.rr n * s.rr n) / zR ∧ 0 ≤ segEnergy zL zR s n
        ∧ (∀ {N : Nat}, BoundedSupport s N → ∀ t : Nat, N + t ≤ n
              → segEnergy zL zR (evolve zL zR t s) (n + 1)
                  = segEnergy zL zR s (n + 1))
        ∧ (∀ {N : Nat}, BoundedSupport s N → ∀ k : Nat,
              segEnergy zL zR s (N + 1 + k) = segEnergy zL zR s (N + 1)) :=
  _root_.LeanPool.CoupledWaveReflection.segment_energy_balance

public theorem interface_continuity_unique_challenge :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d : Rat) (s : WaveState), a + outL zL zR a d = outR zL zR a d + d
        ∧ (a - outL zL zR a d) / zL = (outR zL zR a d - d) / zR
        ∧ (∀ b c : Rat, a + b = c + d → (a - b) / zL = (c - d) / zR
            → b = outL zL zR a d ∧ c = outR zL zR a d)
        ∧ s.lr 0 + (step zL zR s).ll 0 = (step zL zR s).rr 0 + s.rl 0
        ∧ (s.lr 0 - (step zL zR s).ll 0) / zL
            = ((step zL zR s).rr 0 - s.rl 0) / zR :=
  _root_.LeanPool.CoupledWaveReflection.interface_continuity_unique

public theorem reflection_transmission_derived_challenge :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d : Rat), outL zL zR a 0 = reflCoeff zL zR * a
        ∧ outR zL zR a 0 = transCoeff zL zR * a
        ∧ outR zL zR 0 d = reflCoeffR zL zR * d
        ∧ outL zL zR 0 d = transCoeffR zL zR * d ∧ outL zL zR a d
            = reflCoeff zL zR * a + transCoeffR zL zR * d ∧ outR zL zR a d
            = transCoeff zL zR * a + reflCoeffR zL zR * d
        ∧ transCoeff zL zR = 1 + reflCoeff zL zR
        ∧ reflCoeffR zL zR = -reflCoeff zL zR :=
  _root_.LeanPool.CoupledWaveReflection.reflection_transmission_derived

public theorem energy_flux_interface_challenge :
∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d : Rat), (a * a - outL zL zR a d * outL zL zR a d) / zL
          = (outR zL zR a d * outR zL zR a d - d * d) / zR
        ∧ outL zL zR a d * outL zL zR a d / zL
            + outR zL zR a d * outR zL zR a d / zR = a * a / zL + d * d / zR
        ∧ outL zL zR a 0 * outL zL zR a 0 / zL
            + outR zL zR a 0 * outR zL zR a 0 / zR = a * a / zL
        ∧ outL zL zR a 0 * outL zL zR a 0 / zL ≤ a * a / zL
        ∧ outR zL zR a 0 * outR zL zR a 0 / zR ≤ a * a / zL :=
  _root_.LeanPool.CoupledWaveReflection.energy_flux_interface

public theorem no_reflection_iff_matched_challenge :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a : Rat), (reflCoeff zL zR = 0 ↔ zL = zR)
        ∧ (transCoeff zL zR = 1 ↔ zL = zR)
        ∧ (outL zL zR a 0 = 0 ∧ a ≠ 0 → zL = zR)
        ∧ (zL = zR → outL zL zR a 0 = 0 ∧ outR zL zR a 0 = a) :=
  _root_.LeanPool.CoupledWaveReflection.no_reflection_iff_matched

public theorem sign_regimes_challenge :
∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR),
      (0 < reflCoeff zL zR ↔ zL < zR) ∧ (reflCoeff zL zR < 0 ↔ zR < zL)
        ∧ -1 < reflCoeff zL zR ∧ reflCoeff zL zR < 1
        ∧ 0 < transCoeff zL zR ∧ transCoeff zL zR < 2
        ∧ (1 < transCoeff zL zR ↔ zL < zR) ∧ (transCoeff zL zR < 1 ↔ zR < zL)
        ∧ (∀ y : Rat, zR < y → reflCoeff zL zR < reflCoeff zL y) :=
  _root_.LeanPool.CoupledWaveReflection.sign_regimes

public theorem energy_fractions_partition_challenge :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR),
      reflFrac zL zR + transFrac zL zR = 1
        ∧ 0 ≤ reflFrac zL zR ∧ reflFrac zL zR < 1
        ∧ 0 < transFrac zL zR ∧ transFrac zL zR ≤ 1
        ∧ (transFrac zL zR = 1 ↔ zL = zR) :=
  _root_.LeanPool.CoupledWaveReflection.energy_fractions_partition

public theorem total_reflection_limits_challenge :
∀ {zL : Rat} (_hL : 0 < zL) {eps : Rat}
      (_heps : 0 < eps), (∃ T : Nat, ∀ zR : Rat, T < zR →
        1 - eps < reflCoeff zL zR ∧ reflCoeff zL zR < 1
          ∧ transFrac zL zR < eps) ∧ (∃ delta : Rat, 0 < delta ∧ ∀ zR : Rat,
            0 < zR → zR < delta → reflCoeff zL zR < -1 + eps
                ∧ -1 < reflCoeff zL zR ∧ transCoeff zL zR < eps) :=
  _root_.LeanPool.CoupledWaveReflection.total_reflection_limits

public theorem identifiability_ratio_challenge :
∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR),
      reflCoeff zL zR = (zR / zL - 1) / (zR / zL + 1) ∧ zR / zL
            = (1 + reflCoeff zL zR) / (1 - reflCoeff zL zR) ∧ transCoeff zL zR
            = 2 * (zR / zL) / (zR / zL + 1) ∧ (∀ y : Rat, 0 < y
            → reflCoeff zL y = reflCoeff zL zR → y = zR) :=
  _root_.LeanPool.CoupledWaveReflection.identifiability_ratio

public theorem steady_mode_attained_challenge :
∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d : Rat) (t i j : Nat), step zL zR (steadyState zL zR a d)
          = steadyState zL zR a d ∧ evolve zL zR t (steadyState zL zR a d)
            = steadyState zL zR a d ∧ pressureL (steadyState zL zR a d) i
            = pressureR (steadyState zL zR a d) j
        ∧ velocityL zL (steadyState zL zR a d) i
            = velocityR zR (steadyState zL zR a d) j
        ∧ fluxL zL (steadyState zL zR a d) i
            = fluxR zR (steadyState zL zR a d) j
        ∧ (steadyState zL zR a 0).ll 0 = reflCoeff zL zR * a
        ∧ (steadyState zL zR a 0).rr 0 = transCoeff zL zR * a :=
  _root_.LeanPool.CoupledWaveReflection.steady_mode_attained

public theorem packet_reflection_attained_challenge :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (A : Rat) (n k : Nat), (∀ t, t ≤ n → evolve zL zR t (spikeState A n)
            = spikeState A (n - t)) ∧ evolve zL zR (n + 1 + k) (spikeState A n)
            = reflectedState (reflCoeff zL zR * A)
                (transCoeff zL zR * A) k ∧ (∀ f : Nat → Rat, ∀ m i : Nat,
            (evolve zL zR (m + 1 + i) (packetState f)).ll i
                = reflCoeff zL zR * f m ∧ (evolve zL zR (m + 1 + i)
                    (packetState f)).rr i = transCoeff zL zR * f m)
        ∧ segEnergy zL zR
              (evolve zL zR (n + 1 + k) (spikeState A n))
              (k + 1) = segEnergy zL zR (spikeState A n) (n + 1) ∧ (A ≠ 0 →
            (evolve zL zR (n + 1) (spikeState A n)).rr 0
              ≠ 0) :=
  _root_.LeanPool.CoupledWaveReflection.packet_reflection_attained

public theorem falsification_kill_criteria_challenge :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a : Rat) (n t i : Nat), ¬ a * a / zL
          < outL zL zR a 0 * outL zL zR a 0 / zL ∧ ¬ a * a / zL
            < outR zL zR a 0 * outR zL zR a 0 / zR
        ∧ (0 < a → 0 < outL zL zR a 0 → zL < zR)
        ∧ (0 < a → outL zL zR a 0 < 0 → zR < zL) ∧ ¬ 1 ≤ reflCoeff zL zR
        ∧ ¬ transCoeff zL zR ≤ 0 ∧ (t ≤ n
            → (evolve zL zR t (spikeState a n)).ll i = 0
              ∧ (evolve zL zR t (spikeState a n)).rr i = 0)
        ∧ (∀ s : WaveState, ∀ jump : Rat,
            jump ≠ (s.lr (n + 1) * s.lr (n + 1)) / zL
              + (s.rl (n + 1) * s.rl (n + 1)) / zR
              - (s.ll n * s.ll n) / zL
              - (s.rr n * s.rr n) / zR → segEnergy zL zR (step zL zR s) (n + 1)
                - segEnergy zL zR s (n + 1)
              ≠ jump) :=
  _root_.LeanPool.CoupledWaveReflection.falsification_kill_criteria

public theorem capstone_coupled_wave_reflection_challenge :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (A : Rat) (n k : Nat), evolve zL zR (n + 1 + k) (spikeState A n)
          = reflectedState (reflCoeff zL zR * A)
              (transCoeff zL zR * A) k ∧ outL zL zR A 0 * outL zL zR A 0 / zL
            + outR zL zR A 0 * outR zL zR A 0 / zR = A * A / zL
        ∧ reflFrac zL zR + transFrac zL zR = 1
        ∧ (reflCoeff zL zR = 0 ↔ zL = zR) ∧ (0 < reflCoeff zL zR ↔ zL < zR)
        ∧ zR / zL = (1 + reflCoeff zL zR) / (1 - reflCoeff zL zR)
        ∧ segEnergy zL zR
              (evolve zL zR (n + 1 + k) (spikeState A n))
              (k + 1) = segEnergy zL zR (spikeState A n) (n + 1) :=
  _root_.LeanPool.CoupledWaveReflection.capstone_coupled_wave_reflection
