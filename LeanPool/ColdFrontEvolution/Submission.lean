/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.ColdFrontEvolution.Attainment
public import LeanPool.ColdFrontEvolution.Basic
public import LeanPool.ColdFrontEvolution.Evolution
public import LeanPool.ColdFrontEvolution.Interface
public import LeanPool.ColdFrontEvolution.Measured

/-! # Cold-front evolution exercises

Each exercise states one main result of the project
with its full quantified type. -/

open LeanPool.ColdFrontEvolution

challenge_pair

public theorem problem_interface_matching_unique : ∀ {z : Rat} (_hz : 0 < z) (a d x y : Rat),
    a + outLight z a d = outDense z a d + d
      ∧ a - outLight z a d = (outDense z a d - d) / z
      ∧ (a + x = y + d → a - x = (y - d) / z →
        x = outLight z a d ∧ y = outDense z a d) :=
  interface_matching_unique

public theorem problem_evolve_outgoing : ∀ (p : FrontParams)
    (s : FrontState), ∀ t : Nat,
    (∀ k : Nat, k < t →
      (evolve p s t).lightOut k
        = outLight (impedance p)
            (s.lightIn (t - 1 - k))
            (s.denseIn (t - 1 - k))
      ∧ (evolve p s t).denseOut k
        = outDense (impedance p)
            (s.lightIn (t - 1 - k))
            (s.denseIn (t - 1 - k)))
    ∧ (∀ k : Nat, t ≤ k →
      (evolve p s t).lightOut k = s.lightOut (k - t)
      ∧ (evolve p s t).denseOut k
        = s.denseOut (k - t)) :=
  evolve_outgoing

public theorem problem_no_early_signal : ∀ (p : FrontParams) (n : Nat)
    (A : Rat) {t : Nat} (_ht : t ≤ n) (k : Nat), (evolve p (spikeState n A) t).lightOut k = 0
      ∧ (evolve p (spikeState n A) t).denseOut k
        = 0 :=
  no_early_signal

public theorem problem_invEvolve_evolve : ∀ {p : FrontParams}
    (_hz : impedance p + 1 ≠ 0), ∀ (t : Nat)
    (s : FrontState), invEvolve p (evolve p s t) t = s :=
  invEvolve_evolve

public theorem problem_segmentEnergy_step : ∀ {p : FrontParams}
    (_hz : impedance p ≠ 0)
    (_hz1 : impedance p + 1 ≠ 0) (s : FrontState)
    (N : Nat), segmentEnergy p (step p s) (N + 1)
      - segmentEnergy p s (N + 1)
      = (s.lightIn (N + 1) * s.lightIn (N + 1)
          - s.lightOut N * s.lightOut N)
        + ((s.denseIn (N + 1) * s.denseIn (N + 1)
            - s.denseOut N * s.denseOut N)
          / impedance p) :=
  segmentEnergy_step

public theorem problem_packet_reflection_attainment : ∀ (p : FrontParams) (n k : Nat) (A : Rat),
    (∀ i : Nat,
      (evolve p (spikeState n A) (n + 1 + k)).lightOut i
        = if i = k then reflectCoeff (impedance p) * A
          else 0)
    ∧ (∀ j : Nat,
      (evolve p (spikeState n A) (n + 1 + k)).denseOut j
        = if j = k then transmitCoeff (impedance p) * A
          else 0)
    ∧ (∀ i : Nat,
      (evolve p (spikeState n A) (n + 1 + k)).lightIn i
        = 0)
    ∧ (∀ j : Nat,
      (evolve p (spikeState n A) (n + 1 + k)).denseIn j
        = 0) :=
  packet_reflection_attainment

public theorem problem_packet_energy_split : ∀ {p : FrontParams} (_hz : 0 < impedance p)
      (n k : Nat) (A : Rat),
    (evolve p (spikeState n A) (n + 1 + k)).lightOut k
        * (evolve p (spikeState n A)
            (n + 1 + k)).lightOut k
      = reflectCoeff (impedance p)
          * reflectCoeff (impedance p) * (A * A)
    ∧ ((evolve p (spikeState n A) (n + 1 + k)).denseOut k
        * (evolve p (spikeState n A)
            (n + 1 + k)).denseOut k) / impedance p
      = (transmitCoeff (impedance p)
          * transmitCoeff (impedance p) / impedance p)
        * (A * A)
    ∧ reflectCoeff (impedance p)
          * reflectCoeff (impedance p)
        + transmitCoeff (impedance p)
          * transmitCoeff (impedance p) / impedance p
        = 1
    ∧ ∀ N : Nat, k < N → n < N →
      segmentEnergy p
          (evolve p (spikeState n A) (n + 1 + k)) N
        = A * A :=
  packet_energy_split

public theorem problem_steady_stream_attainment : ∀ {p : FrontParams} (_hz : 0 < impedance p)
      (A D : Rat) (t : Nat),
    evolve p (steadyState (impedance p) A D) t
        = steadyState (impedance p) A D
    ∧ pressureLight (steadyState (impedance p) A D) 0
        = pressureDense (steadyState (impedance p) A D) 0
    ∧ velocityLight (steadyState (impedance p) A D) 0
        = velocityDense (impedance p)
            (steadyState (impedance p) A D) 0
    ∧ fluxLight (steadyState (impedance p) A D) 0
        = fluxDense (impedance p)
            (steadyState (impedance p) A D) 0 :=
  steady_stream_attainment

public theorem problem_target_reflection_attainment : ∀ {z : Rat} (_hz : 0 < z) (A Y : Rat),
    ∃ D : Rat,
      D = ((z + 1) * Y - (z - 1) * A) / 2
      ∧ outLight z A D = Y
      ∧ ∀ p : FrontParams, impedance p = z →
        ∀ t : Nat,
        (evolve p (steadyState z A D) t).lightOut 0 = Y :=
  target_reflection_attainment

public theorem problem_reflection_sign_attainment : ∀ {p : FrontParams} (_hz : 0 < impedance p)
      (n k : Nat) {A : Rat} (_hA : 0 < A),
    (0 < (evolve p (spikeState n A)
          (n + 1 + k)).lightOut k
      ↔ 1 < impedance p)
    ∧ ((evolve p (spikeState n A)
          (n + 1 + k)).lightOut k < 0
      ↔ impedance p < 1)
    ∧ ((evolve p (spikeState n A)
          (n + 1 + k)).lightOut k = 0
      ↔ impedance p = 1) :=
  reflection_sign_attainment

public theorem problem_a3667_evolved_window : ∀ {c q : Rat} (_h : A3667Box c q),
    362 / 1000 < evolvedRatio c q
      ∧ evolvedRatio c q < 566 / 1000
      ∧ 0 < evolvedRatio c q
      ∧ 131 / 1000 < evolvedRatio c q * evolvedRatio c q
      ∧ evolvedRatio c q * evolvedRatio c q
        < 321 / 1000 :=
  a3667_evolved_window

public theorem problem_rxcj_evolved_sign_open : RXCJBox (137 / 100) (70 / 100)
      ∧ RXCJBox (137 / 100) (100 / 137) ∧ RXCJBox (137 / 100) (80 / 100)
      ∧ evolvedRatio (137 / 100) (70 / 100) < 0
      ∧ evolvedRatio (137 / 100) (100 / 137) = 0
      ∧ 0 < evolvedRatio (137 / 100) (80 / 100)
      ∧ IsRxcjTemperaturePair (70 / 100) (1911 / 1000) (39 / 10)
      ∧ IsRxcjTemperaturePair (100 / 137) 2 (18769 / 5000)
      ∧ IsRxcjTemperaturePair (80 / 100) (256 / 125) (16 / 5) :=
  rxcj_evolved_sign_open

public theorem problem_evolved_front_ordering : ∀ {cA qA cX qX : Rat} (_hA : A3667Box cA qA)
      (_hX : RXCJBox cX qX),
    evolvedRatio cX qX < evolvedRatio cA qA
      ∧ 260 / 1000
        < evolvedRatio cA qA - evolvedRatio cX qX
      ∧ evolvedRatio cA qA - evolvedRatio cX qX
        < 622 / 1000 :=
  evolved_front_ordering

public theorem problem_falsification_thresholds_sharp : ∀ {z eps : Rat} (_hz : 0 < z)
      (_h1 : -1 < eps) (_h2 : eps < 1),
    (reflectCoeff z ≤ eps
        ↔ z ≤ (1 + eps) / (1 - eps))
    ∧ (eps ≤ reflectCoeff z
        ↔ (1 + eps) / (1 - eps) ≤ z)
    ∧ ¬ (1 < z ∧ reflectCoeff z ≤ 0)
    ∧ ¬ (z < 1 ∧ 0 ≤ reflectCoeff z)
    ∧ reflectCoeff z * reflectCoeff z < 1 :=
  falsification_thresholds_sharp

public theorem problem_capstone_cold_front_evolution : (∀ z : Rat, 0 < z → ∀ a d x y : Rat,
      a + x = y + d → a - x = (y - d) / z →
      x = outLight z a d ∧ y = outDense z a d)
    ∧ (∀ (p : FrontParams) (n k : Nat) (A : Rat),
      (evolve p (spikeState n A)
          (n + 1 + k)).lightOut k
        = reflectCoeff (impedance p) * A
      ∧ (evolve p (spikeState n A)
          (n + 1 + k)).denseOut k
        = transmitCoeff (impedance p) * A)
    ∧ (∀ (p : FrontParams) (n : Nat) (A : Rat)
        (t k : Nat), t ≤ n →
      (evolve p (spikeState n A) t).lightOut k = 0)
    ∧ (∀ {c q : Rat}, A3667Box c q →
      362 / 1000 < evolvedRatio c q
        ∧ evolvedRatio c q < 566 / 1000
        ∧ 0 < evolvedRatio c q)
    ∧ (evolvedRatio (137 / 100) (70 / 100) < 0
      ∧ evolvedRatio (137 / 100) (100 / 137) = 0
      ∧ 0 < evolvedRatio (137 / 100) (80 / 100))
    ∧ (∀ {cA qA cX qX : Rat}, A3667Box cA qA →
        RXCJBox cX qX →
      evolvedRatio cX qX < evolvedRatio cA qA) :=
  capstone_cold_front_evolution
