/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.ColdFrontEvolution.Attainment
public import LeanPool.ColdFrontEvolution.Basic
public import LeanPool.ColdFrontEvolution.Measured

/-! Challenge statements for the cold-front evolution results. -/

open LeanPool.ColdFrontEvolution

challenge_pair

public theorem specialization_impedance_challenge :
    ∀ (rhoL rhoD vL vD c q a d : Rat),
      rhoL ≠ 0 → vL ≠ 0 → c = rhoD / rhoL → q = vD / vL →
      (rhoD * vD) / (rhoL * vL) = c * q
        ∧ frontOutLight c q a d
            = ((c * q - 1) * a + 2 * d) / (1 + c * q)
        ∧ frontOutDense c q a d
            = (2 * (c * q) * a + (1 - c * q) * d) / (1 + c * q)
        ∧ evolvedRatio c q
            = LeanPool.BounceInterface.rFromZRatio (c * q) := specialization_impedance

public theorem front_evolution_linear_reversible_challenge :
    ∀ {c q : Rat}, 1 + c * q ≠ 0 →
      ∀ (s u : LeanPool.CoupledWaveReflection.WaveState)
        (k : Rat) (t : Nat),
      frontEvolve c q t
          (LeanPool.CoupledWaveReflection.addState s u)
        = LeanPool.CoupledWaveReflection.addState
            (frontEvolve c q t s) (frontEvolve c q t u)
        ∧ frontEvolve c q t
            (LeanPool.CoupledWaveReflection.scaleState k s)
          = LeanPool.CoupledWaveReflection.scaleState k
              (frontEvolve c q t s)
        ∧ frontEvolve c q t
            LeanPool.CoupledWaveReflection.zeroState
          = LeanPool.CoupledWaveReflection.zeroState
        ∧ LeanPool.CoupledWaveReflection.invStep 1 (c * q)
            (frontStep c q s) = s
        ∧ frontStep c q
            (LeanPool.CoupledWaveReflection.invStep 1 (c * q) s)
          = s
        ∧ frontInvEvolve c q t (frontEvolve c q t s) = s := front_evolution_linear_reversible

public theorem front_finite_propagation_challenge :
    ∀ (c q : Rat)
      (s : LeanPool.CoupledWaveReflection.WaveState) {N : Nat},
      LeanPool.CoupledWaveReflection.BoundedSupport s N →
      ∀ t : Nat,
      LeanPool.CoupledWaveReflection.BoundedSupport
          (frontEvolve c q t s) (N + t)
        ∧ (∀ i, (frontEvolve c q t s).lr i = s.lr (i + t))
        ∧ (∀ j, (frontEvolve c q t s).rl j = s.rl (j + t))
        ∧ (∀ m i, (frontEvolve c q (m + 1 + i) s).ll i
            = frontOutLight c q (s.lr m) (s.rl m))
        ∧ (∀ m j, (frontEvolve c q (m + 1 + j) s).rr j
            = frontOutDense c q (s.lr m) (s.rl m))
        ∧ ((∀ i, i < t → s.lr i = 0)
            → (∀ i, i < t → s.rl i = 0)
            → (∀ i, s.ll i = 0) → (∀ i, s.rr i = 0)
            → (∀ i, (frontEvolve c q t s).ll i = 0)
              ∧ ∀ j, (frontEvolve c q t s).rr j = 0) := front_finite_propagation

public theorem front_segment_energy_balance_challenge :
    ∀ {c q : Rat}, c * q ≠ 0 → 1 + c * q ≠ 0 →
      ∀ (s : LeanPool.CoupledWaveReflection.WaveState)
        (n : Nat),
      LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
          (frontStep c q s) (n + 1)
        - LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
            s (n + 1)
      = (s.lr (n + 1) * s.lr (n + 1)) / 1
          + (s.rl (n + 1) * s.rl (n + 1)) / (c * q)
          - (s.ll n * s.ll n) / 1
          - (s.rr n * s.rr n) / (c * q)
        ∧ (0 < c * q → 0 ≤ LeanPool.CoupledWaveReflection.segEnergy
            1 (c * q) s n
        ∧ (∀ {N : Nat},
            LeanPool.CoupledWaveReflection.BoundedSupport s N →
            ∀ t : Nat, N + t ≤ n →
            LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
                (frontEvolve c q t s) (n + 1)
              = LeanPool.CoupledWaveReflection.segEnergy
                  1 (c * q) s (n + 1))
        ∧ (∀ {N : Nat},
            LeanPool.CoupledWaveReflection.BoundedSupport s N →
            ∀ k : Nat,
            LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
                s (N + 1 + k)
              = LeanPool.CoupledWaveReflection.segEnergy
                  1 (c * q) s (N + 1))) := front_segment_energy_balance

public theorem front_interface_matching_unique_challenge :
    ∀ {c q : Rat}, 0 < c * q →
      ∀ (a d : Rat)
        (s : LeanPool.CoupledWaveReflection.WaveState),
      a + frontOutLight c q a d = frontOutDense c q a d + d
        ∧ (a - frontOutLight c q a d) / 1
            = (frontOutDense c q a d - d) / (c * q)
        ∧ (∀ b e : Rat, a + b = e + d →
            (a - b) / 1 = (e - d) / (c * q) →
            b = frontOutLight c q a d
              ∧ e = frontOutDense c q a d)
        ∧ s.lr 0 + (frontStep c q s).ll 0
            = (frontStep c q s).rr 0 + s.rl 0
        ∧ (s.lr 0 - (frontStep c q s).ll 0) / 1
            = ((frontStep c q s).rr 0 - s.rl 0) / (c * q) := front_interface_matching_unique

public theorem front_packet_reflection_attainment_challenge :
    ∀ (c q A : Rat) (n k : Nat),
      let state := frontEvolve c q (n + 1 + k) (LeanPool.CoupledWaveReflection.spikeState A n)
      state = LeanPool.CoupledWaveReflection.reflectedState
          (LeanPool.CoupledWaveReflection.reflCoeff 1 (c * q) * A)
          (LeanPool.CoupledWaveReflection.transCoeff 1 (c * q) * A) k
        ∧ evolvedRatio c q = LeanPool.BounceInterface.rFromZRatio (c * q)
        ∧ (0 < c * q →
          (∀ t, t ≤ n →
              frontEvolve c q t (LeanPool.CoupledWaveReflection.spikeState A n) =
                LeanPool.CoupledWaveReflection.spikeState A (n - t))
          ∧ (∀ f : Nat → Rat, ∀ m i : Nat,
              (frontEvolve c q (m + 1 + i) (LeanPool.CoupledWaveReflection.packetState f)).ll i =
                LeanPool.CoupledWaveReflection.reflCoeff 1 (c * q) * f m
              ∧ (frontEvolve c q (m + 1 + i) (LeanPool.CoupledWaveReflection.packetState f)).rr i =
                LeanPool.CoupledWaveReflection.transCoeff 1 (c * q) * f m)
          ∧ LeanPool.CoupledWaveReflection.segEnergy 1 (c * q) state (k + 1) =
              LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
                (LeanPool.CoupledWaveReflection.spikeState A n) (n + 1)
          ∧ (state.ll k) ^ 2 = LeanPool.CoupledWaveReflection.reflCoeff 1 (c * q) ^ 2 * A ^ 2
          ∧ (state.rr k) ^ 2 / (c * q) =
              LeanPool.CoupledWaveReflection.transCoeff 1 (c * q) ^ 2 / (c * q) * A ^ 2
          ∧ LeanPool.CoupledWaveReflection.reflCoeff 1 (c * q) ^ 2 +
              LeanPool.CoupledWaveReflection.transCoeff 1 (c * q) ^ 2 / (c * q) = 1
          ∧ ∀ N : Nat, k < N →
              LeanPool.CoupledWaveReflection.segEnergy 1 (c * q) state N = A ^ 2) :=
  front_packet_reflection_attainment

public theorem front_steady_stream_attainment_challenge :
    ∀ {c q : Rat}, 0 < c * q →
      ∀ (a d : Rat) (t i j : Nat),
      frontStep c q
          (LeanPool.CoupledWaveReflection.steadyState
            1 (c * q) a d)
        = LeanPool.CoupledWaveReflection.steadyState
            1 (c * q) a d
        ∧ frontEvolve c q t
            (LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d)
          = LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d
        ∧ LeanPool.CoupledWaveReflection.pressureL
            (LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d) i
          = LeanPool.CoupledWaveReflection.pressureR
              (LeanPool.CoupledWaveReflection.steadyState
                1 (c * q) a d) j
        ∧ LeanPool.CoupledWaveReflection.velocityL 1
            (LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d) i
          = LeanPool.CoupledWaveReflection.velocityR (c * q)
              (LeanPool.CoupledWaveReflection.steadyState
                1 (c * q) a d) j
        ∧ LeanPool.CoupledWaveReflection.fluxL 1
            (LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d) i
          = LeanPool.CoupledWaveReflection.fluxR (c * q)
              (LeanPool.CoupledWaveReflection.steadyState
                1 (c * q) a d) j
        ∧ (LeanPool.CoupledWaveReflection.steadyState
            1 (c * q) a 0).ll 0
          = LeanPool.CoupledWaveReflection.reflCoeff
              1 (c * q) * a
        ∧ (LeanPool.CoupledWaveReflection.steadyState
            1 (c * q) a 0).rr 0
          = LeanPool.CoupledWaveReflection.transCoeff
              1 (c * q) * a := front_steady_stream_attainment

public theorem target_reflection_attainment_challenge :
    ∀ {c q : Rat}, 0 < c * q →
      ∀ (A Y : Rat), ∃ D : Rat,
      D = ((1 + c * q) * Y - (c * q - 1) * A) / 2
        ∧ frontOutLight c q A D = Y
        ∧ (∀ t : Nat,
            (frontEvolve c q t
              (LeanPool.CoupledWaveReflection.steadyState
                1 (c * q) A D)).ll 0 = Y)
        ∧ (Y = 0 → D = -(c * q - 1) * A / 2) := target_reflection_attainment

public theorem reflection_sign_attainment_challenge :
    ∀ {c q : Rat}, 0 < c * q →
      (0 < evolvedRatio c q ↔ 1 < c * q)
        ∧ (evolvedRatio c q < 0 ↔ c * q < 1)
        ∧ (evolvedRatio c q = 0 ↔ c * q = 1) := reflection_sign_attainment

public theorem a3667_evolved_window_challenge :
    ∀ {c q : Rat}, A3667Box c q →
      362 / 1000 < evolvedRatio c q
        ∧ evolvedRatio c q < 566 / 1000
        ∧ 0 < evolvedRatio c q
        ∧ 131 / 1000 < evolvedRatio c q * evolvedRatio c q
        ∧ evolvedRatio c q * evolvedRatio c q < 321 / 1000 := a3667_evolved_window

public theorem rxcj_evolved_window_challenge :
    ∀ {c q : Rat}, RXCJBox c q →
      -56 / 1000 < evolvedRatio c q
        ∧ evolvedRatio c q < 102 / 1000
        ∧ evolvedRatio c q * evolvedRatio c q
            < 2601 / 250000 := rxcj_evolved_window

public theorem rxcj_temperature_witnesses_challenge :
    132 / 100 ≤ 137 / 100 ∧ 137 / 100 ≤ 142 / 100
        ∧ RXCJTempBox (1911 / 1000) (39 / 10)
        ∧ (70 / 100 : Rat) * (70 / 100)
            = (1911 / 1000) / (39 / 10)
        ∧ RXCJBox (137 / 100) (70 / 100)
        ∧ evolvedRatio (137 / 100) (70 / 100) < 0
        ∧ RXCJTempBox (2) (18769 / 5000)
        ∧ (100 / 137 : Rat) * (100 / 137)
            = (2) / (18769 / 5000)
        ∧ RXCJBox (137 / 100) (100 / 137)
        ∧ evolvedRatio (137 / 100) (100 / 137) = 0
        ∧ RXCJTempBox (256 / 125) (16 / 5)
        ∧ (80 / 100 : Rat) * (80 / 100)
            = (256 / 125) / (16 / 5)
        ∧ RXCJBox (137 / 100) (80 / 100)
        ∧ 0 < evolvedRatio (137 / 100) (80 / 100) := rxcj_temperature_witnesses

public theorem evolved_front_ordering_challenge :
    ∀ {cA qA cX qX : Rat},
      A3667Box cA qA → RXCJBox cX qX →
      evolvedRatio cX qX < evolvedRatio cA qA
        ∧ 260 / 1000 < evolvedRatio cA qA - evolvedRatio cX qX
        ∧ evolvedRatio cA qA - evolvedRatio cX qX
            < 622 / 1000 := evolved_front_ordering

public theorem falsification_thresholds_sharp_challenge :
    ∀ {c q eps : Rat}, 0 < c * q →
      -1 < eps → eps < 1 →
      (evolvedRatio c q ≤ eps
          ↔ c * q ≤ (1 + eps) / (1 - eps))
        ∧ (eps ≤ evolvedRatio c q
            ↔ (1 + eps) / (1 - eps) ≤ c * q)
        ∧ ¬ (1 < c * q ∧ evolvedRatio c q ≤ 0)
        ∧ ¬ (c * q < 1 ∧ 0 ≤ evolvedRatio c q)
        ∧ evolvedRatio c q * evolvedRatio c q < 1 := falsification_thresholds_sharp

public theorem capstone_cold_front_evolution_challenge :
    (∀ {c q : Rat}, 0 < c * q → ∀ (A Y : Rat),
        ∃ D : Rat, frontOutLight c q A D = Y)
        ∧ (∀ {c q : Rat}, A3667Box c q →
            362 / 1000 < evolvedRatio c q
              ∧ evolvedRatio c q < 566 / 1000
              ∧ 0 < evolvedRatio c q)
        ∧ (evolvedRatio (137 / 100) (70 / 100) < 0
            ∧ evolvedRatio (137 / 100) (100 / 137) = 0
            ∧ 0 < evolvedRatio (137 / 100) (80 / 100))
        ∧ (∀ {cA qA cX qX : Rat},
            A3667Box cA qA → RXCJBox cX qX →
            evolvedRatio cX qX < evolvedRatio cA qA)
        ∧ (∀ {c q : Rat}, 0 < c * q →
            evolvedRatio c q
              = LeanPool.BounceInterface.rFromZRatio
                  (c * q)) := capstone_cold_front_evolution
