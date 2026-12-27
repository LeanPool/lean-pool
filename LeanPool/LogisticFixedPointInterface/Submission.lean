/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.LogisticFixedPointInterface.Attainment
public import LeanPool.LogisticFixedPointInterface.Basic
public import LeanPool.LogisticFixedPointInterface.Evolution
public import LeanPool.LogisticFixedPointInterface.Falsification
public import LeanPool.LogisticFixedPointInterface.Interval
public import LeanPool.LogisticFixedPointInterface.Regimes

open LeanPool.LogisticFixedPointInterface

challenge_pair

public theorem logistic_profile_exact_challenge :
    ∀ {R H sigma : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    0 < effR R H sigma
      ∧ effR R H sigma ≤ R
      ∧ xStar R H sigma = 1 - 1 / effR R H sigma
      ∧ xStar R H sigma = sharpFixed R - sigma / (R * H)
      ∧ logistic (effR R H sigma) (xStar R H sigma)
        = xStar R H sigma
      ∧ logistic (effR R H sigma) 0 = 0
      ∧ multOf R H sigma = 2 - effR R H sigma
      ∧ recSigmaR R H (effR R H sigma) = sigma
      ∧ recSigmaX R H (xStar R H sigma) = sigma
      ∧ recSigmaMult R H (multOf R H sigma) = sigma
      ∧ xStar R H sigma ≤ sharpFixed R
      ∧ xStar R H sigma < 1
      ∧ sharpMult R ≤ multOf R H sigma
      ∧ multOf R H sigma < 2
      ∧ (1 - xStar R H sigma) * (2 - multOf R H sigma) = 1 := logistic_profile_exact

public theorem regime_exact_challenge :
    ∀ {R H sigma : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    ((1 < effR R H sigma ∧ effR R H sigma < 3)
      ↔ sigma3 R H < sigma ∧ sigma < sigma1 R H)
      ∧ (effR R H sigma < 1 ↔ sigma1 R H < sigma)
      ∧ (3 < effR R H sigma ↔ sigma < sigma3 R H)
      ∧ (effR R H sigma = 3 ↔ sigma = sigma3 R H)
      ∧ (effR R H sigma = 1 ↔ sigma = sigma1 R H)
      ∧ (Rat.abs (multOf R H sigma) < 1
        ↔ sigma3 R H < sigma ∧ sigma < sigma1 R H)
      ∧ (multOf R H sigma < -1 ↔ sigma < sigma3 R H)
      ∧ (1 < multOf R H sigma ↔ sigma1 R H < sigma)
      ∧ (0 < xStar R H sigma ↔ sigma < sigma1 R H)
      ∧ (xStar R H sigma = 0 ↔ sigma = sigma1 R H)
      ∧ (xStar R H sigma < 0 ↔ sigma1 R H < sigma)
      ∧ (R ≤ 1 → ¬ (1 < effR R H sigma
          ∧ effR R H sigma < 3) ∧ xStar R H sigma ≤ 0)
      ∧ (R ≤ 3 → ¬ 3 < effR R H sigma)
      ∧ (3 < R → 0 < sigma3 R H ∧ sigma3 R H < sigma1 R H) := regime_exact

public theorem width_stabilizes_then_extinguishes_challenge :
    ∀ {R H : Rat}
    (_hR : 0 < R) (_hH : 0 < H) ,
    (3 < R → 0 < sigma3 R H ∧ sigma3 R H < sigma1 R H
      ∧ (∀ sigma : Rat, 0 ≤ sigma → sigma < sigma3 R H →
          3 < effR R H sigma ∧ multOf R H sigma < -1)
      ∧ effR R H (sigma3 R H) = 3
      ∧ xStar R H (sigma3 R H) = 2 / 3
      ∧ multOf R H (sigma3 R H) = -1
      ∧ (∀ sigma : Rat, sigma3 R H < sigma →
          sigma < sigma1 R H →
          1 < effR R H sigma ∧ effR R H sigma < 3
            ∧ Rat.abs (multOf R H sigma) < 1
            ∧ 0 < xStar R H sigma ∧ xStar R H sigma < 2 / 3)
      ∧ effR R H (sigma1 R H) = 1
      ∧ xStar R H (sigma1 R H) = 0
      ∧ multOf R H (sigma1 R H) = 1
      ∧ (∀ sigma : Rat, sigma1 R H < sigma →
          effR R H sigma < 1 ∧ xStar R H sigma < 0
            ∧ 1 < multOf R H sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ sigma < sigma3 R H)
      ∧ (∃ sigma : Rat, sigma3 R H < sigma
          ∧ sigma < sigma1 R H)
      ∧ (∃ sigma : Rat, sigma1 R H < sigma))
      ∧ (1 < R → R ≤ 3 → sigma3 R H ≤ 0 ∧ 0 < sigma1 R H
        ∧ (∀ sigma : Rat, 0 ≤ sigma →
            ¬ 3 < effR R H sigma)
        ∧ (1 < R → R < 3 → 1 < effR R H 0
            ∧ effR R H 0 < 3)
        ∧ (R = 3 → effR R H 0 = 3 ∧ multOf R H 0 = -1)
        ∧ (∀ sigma : Rat, sigma1 R H < sigma →
            effR R H sigma < 1 ∧ xStar R H sigma < 0))
      ∧ (R ≤ 1 → sigma1 R H ≤ 0
        ∧ (∀ sigma : Rat, 0 ≤ sigma →
            effR R H sigma ≤ 1 ∧ xStar R H sigma ≤ 0
              ∧ ¬ (1 < effR R H sigma
                ∧ effR R H sigma < 3))) := width_stabilizes_then_extinguishes

public theorem cross_readout_consistency_challenge :
    ∀ {R1 H1 R2 H2 sigma : Rat}
    (_hR1 : 0 < R1) (_hH1 : 0 < H1) (_hR2 : 0 < R2)
    (_hH2 : 0 < H2) (_hs : 0 ≤ sigma) ,
    recSigmaX R1 H1 (xStar R1 H1 sigma)
      = recSigmaX R2 H2 (xStar R2 H2 sigma)
      ∧ recSigmaMult R1 H1 (multOf R1 H1 sigma)
        = recSigmaMult R2 H2 (multOf R2 H2 sigma)
      ∧ recSigmaR R1 H1 (effR R1 H1 sigma)
        = recSigmaR R2 H2 (effR R2 H2 sigma)
      ∧ (1 - xStar R1 H1 sigma) * (2 - multOf R1 H1 sigma)
        = (1 - xStar R2 H2 sigma) * (2 - multOf R2 H2 sigma)
      ∧ (1 - xStar R1 H1 sigma) * (2 - multOf R1 H1 sigma)
        = 1
      ∧ rOfX (xStar R1 H1 sigma) = effR R1 H1 sigma
      ∧ rOfMult (multOf R1 H1 sigma) = effR R1 H1 sigma
      ∧ xStar R1 H1 sigma
        = 1 - 1 / (2 - multOf R1 H1 sigma)
      ∧ multOf R1 H1 sigma
        = 2 - 1 / (1 - xStar R1 H1 sigma) := cross_readout_consistency

public theorem width_identification_challenge :
    ∀ {R H sigma x t m : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hx : x < 1) (_ht : 0 < t) (_hm : m < 2) ,
    recSigmaX R H (xStar R H sigma) = sigma
      ∧ xStar R H (recSigmaX R H x) = x
      ∧ recSigmaR R H (effR R H sigma) = sigma
      ∧ effR R H (recSigmaR R H t) = t
      ∧ recSigmaMult R H (multOf R H sigma) = sigma
      ∧ multOf R H (recSigmaMult R H m) = m
      ∧ (0 ≤ recSigmaX R H x ↔ x ≤ sharpFixed R)
      ∧ (0 ≤ recSigmaR R H t ↔ t ≤ R)
      ∧ (0 ≤ recSigmaMult R H m ↔ sharpMult R ≤ m)
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (xStar R H a = xStar R H b ↔ a = b))
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (multOf R H a = multOf R H b ↔ a = b))
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (effR R H a = effR R H b ↔ a = b)) := width_identification

public theorem monotonicity_exact_challenge :
    ∀ {R H sigma x y t u m n : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hxy : x < y) (_ht : 0 < t) (_htu : t < u)
    (_hmn : m < n) (_hn : n < 2) ,
    (∀ a b : Rat, 0 ≤ a → a < b →
        effR R H b < effR R H a)
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          xStar R H b < xStar R H a)
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          multOf R H a < multOf R H b)
      ∧ recSigmaX R H y < recSigmaX R H x
      ∧ recSigmaR R H u < recSigmaR R H t
      ∧ recSigmaMult R H m < recSigmaMult R H n
      ∧ effR R H sigma ≤ R
      ∧ xStar R H sigma ≤ sharpFixed R
      ∧ sharpMult R ≤ multOf R H sigma := monotonicity_exact

public theorem interval_readout_bounds_challenge :
    ∀ {R H sigma lo hi : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hlo : 0 < lo) (_hle : lo ≤ hi) (_hhi1 : hi < 1)
    (_hfeas : lo ≤ sharpFixed R)
    (_hmem : lo ≤ xStar R H sigma
      ∧ xStar R H sigma ≤ hi) ,
    recLo R H hi ≤ recHi R H lo
      ∧ recLo R H hi ≤ sigma ∧ sigma ≤ recHi R H lo
      ∧ 0 ≤ recLo R H hi
      ∧ (recLo R H hi = 0
          ∨ recLo R H hi = recSigmaX R H hi)
      ∧ (hi ≤ sharpFixed R →
          recHi R H lo - recLo R H hi = H * R * (hi - lo))
      ∧ (sharpFixed R < hi → recLo R H hi = 0)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 < t
          ∧ t ≤ sharpFixed R
          ∧ recSigmaX R H t = recLo R H hi)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 < t
          ∧ t ≤ sharpFixed R
          ∧ recSigmaX R H t = recHi R H lo)
      ∧ (∀ w : Rat, recLo R H hi ≤ w → w ≤ recHi R H lo →
          ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 ≤ w
            ∧ recSigmaX R H t = w ∧ t = xStar R H w)
      ∧ lo ≤ sharpFixed R ∧ 0 < lo ∧ hi < 1 := interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {R H sigma a b : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_ha : 0 ≤ a)
    (_h1 : a ≤ sigma) (_h2 : sigma ≤ b) ,
    effR R H b ≤ effR R H sigma
      ∧ effR R H sigma ≤ effR R H a
      ∧ xStar R H b ≤ xStar R H sigma
      ∧ xStar R H sigma ≤ xStar R H a
      ∧ multOf R H a ≤ multOf R H sigma
      ∧ multOf R H sigma ≤ multOf R H b
      ∧ (b < sigma3 R H → 3 < effR R H sigma
          ∧ multOf R H sigma < -1)
      ∧ (sigma3 R H < a → b < sigma1 R H →
          1 < effR R H sigma ∧ effR R H sigma < 3
            ∧ Rat.abs (multOf R H sigma) < 1)
      ∧ (sigma1 R H < a → effR R H sigma < 1
          ∧ xStar R H sigma < 0) := interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {R1 H1 R2 H2 sigma
    lo1 hi1 lo2 hi2 : Rat}
    (_hR1 : 0 < R1) (_hH1 : 0 < H1) (_hR2 : 0 < R2)
    (_hH2 : 0 < H2) (_hs : 0 ≤ sigma)
    (_hmem1 : lo1 ≤ xStar R1 H1 sigma
      ∧ xStar R1 H1 sigma ≤ hi1)
    (_hmem2 : lo2 ≤ xStar R2 H2 sigma
      ∧ xStar R2 H2 sigma ≤ hi2) ,
    recLo R1 H1 hi1 ≤ sigma ∧ sigma ≤ recHi R1 H1 lo1
      ∧ recLo R2 H2 hi2 ≤ sigma ∧ sigma ≤ recHi R2 H2 lo2
      ∧ recLo R1 H1 hi1 ≤ recHi R2 H2 lo2
      ∧ recLo R2 H2 hi2 ≤ recHi R1 H1 lo1
      ∧ ¬ recHi R1 H1 lo1 < recLo R2 H2 hi2
      ∧ ¬ recHi R2 H2 lo2 < recLo R1 H1 hi1 := interval_common_width

public theorem orbit_evolution_exact_challenge :
    ∀ {R H sigma : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    (∀ x : Rat,
        logistic (effR R H sigma) x - xStar R H sigma
          = multOf R H sigma * (x - xStar R H sigma)
            - effR R H sigma * (x - xStar R H sigma) ^ 2
        ∧ logistic (effR R H sigma) x - xStar R H sigma
          = (x - xStar R H sigma)
            * (multOf R H sigma
              - effR R H sigma * (x - xStar R H sigma)))
      ∧ (sigma1 R H < sigma → ∀ x0 : Rat, 0 ≤ x0 →
          x0 ≤ 1 → (∀ n : Nat,
            0 ≤ orbit (effR R H sigma) x0 n
              ∧ orbit (effR R H sigma) x0 n ≤ 1
              ∧ orbit (effR R H sigma) x0 n
                ≤ effR R H sigma ^ n * x0)
          ∧ (∀ eps : Rat, 0 < eps →
              ∃ n : Nat, orbit (effR R H sigma) x0 n ≤ eps))
      ∧ (sigma3 R H < sigma → sigma < sigma1 R H →
          ∀ x0 delta : Rat, 0 ≤ delta →
            Rat.abs (multOf R H sigma)
                + effR R H sigma * delta < 1 →
            Rat.abs (x0 - xStar R H sigma) ≤ delta →
            (∀ n : Nat,
              Rat.abs (orbit (effR R H sigma) x0 n
                  - xStar R H sigma)
                ≤ (Rat.abs (multOf R H sigma)
                    + effR R H sigma * delta) ^ n
                  * Rat.abs (x0 - xStar R H sigma)
              ∧ Rat.abs (orbit (effR R H sigma) x0 n
                  - xStar R H sigma) ≤ delta)
            ∧ (∀ eps : Rat, 0 < eps → ∃ n : Nat,
                Rat.abs (orbit (effR R H sigma) x0 n
                  - xStar R H sigma) ≤ eps))
      ∧ (sigma < sigma3 R H → ∀ x0 delta : Rat,
          0 < delta →
          effR R H sigma * delta
            ≤ (effR R H sigma - 3) / 2 →
          Rat.abs (x0 - xStar R H sigma) ≤ delta →
          x0 ≠ xStar R H sigma →
          ∃ n : Nat, delta
            < Rat.abs (orbit (effR R H sigma) x0 n
                - xStar R H sigma))
      ∧ (∀ n : Nat, orbit (effR R H sigma)
            (xStar R H sigma) n = xStar R H sigma) := orbit_evolution_exact

public theorem width_ramp_evolution_challenge :
    ∀ {R H s0 d : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs0 : 0 ≤ s0)
    (_hd : 0 < d) ,
    (∀ n : Nat, widthRamp s0 d n < widthRamp s0 d (n + 1))
      ∧ (∀ n : Nat, 0 ≤ widthRamp s0 d n →
          effR R H (widthRamp s0 d (n + 1))
            < effR R H (widthRamp s0 d n)
          ∧ xStar R H (widthRamp s0 d (n + 1))
            < xStar R H (widthRamp s0 d n)
          ∧ multOf R H (widthRamp s0 d n)
            < multOf R H (widthRamp s0 d (n + 1)))
      ∧ (∃ n3 n1 : Nat, n3 ≤ n1
          ∧ sigma3 R H < widthRamp s0 d n3
          ∧ sigma1 R H < widthRamp s0 d n1
          ∧ (∀ m : Nat, n3 ≤ m →
              sigma3 R H < widthRamp s0 d m)
          ∧ (∀ m : Nat, n1 ≤ m →
              sigma1 R H < widthRamp s0 d m))
      ∧ (∀ n : Nat, widthRamp s0 d n < sigma3 R H →
          3 < effR R H (widthRamp s0 d n)
            ∧ multOf R H (widthRamp s0 d n) < -1)
      ∧ (∀ n : Nat, sigma3 R H < widthRamp s0 d n →
          widthRamp s0 d n < sigma1 R H →
          1 < effR R H (widthRamp s0 d n)
            ∧ effR R H (widthRamp s0 d n) < 3
            ∧ Rat.abs (multOf R H (widthRamp s0 d n)) < 1)
      ∧ (∀ n : Nat, sigma1 R H < widthRamp s0 d n →
          effR R H (widthRamp s0 d n) < 1
            ∧ xStar R H (widthRamp s0 d n) < 0)
      ∧ (∃ n : Nat, sigma1 R H < widthRamp s0 d n) := width_ramp_evolution

public theorem width_ramp_tracks_fixed_point_challenge :
    ∀ {R H s0 d x0 radius rate : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs0 : 0 ≤ s0) (_hd : 0 ≤ d)
    (_hrate0 : 0 ≤ rate) (_hrate1 : rate < 1)
    (_hinitial : Rat.abs (x0 - xStar R H s0) ≤ radius)
    (_hdrift : rate * radius + d / (R * H) ≤ radius) (n : Nat)
    (_hcontract : ∀ k < n, Rat.abs (multOf R H (widthRamp s0 d k)) +
      effR R H (widthRamp s0 d k) * radius ≤ rate),
    Rat.abs (rampOrbit R H s0 d x0 n - xStar R H (widthRamp s0 d n)) ≤ radius ∧
      Rat.abs (rampOrbit R H s0 d x0 n - xStar R H (widthRamp s0 d n)) ≤
        rate ^ n * Rat.abs (x0 - xStar R H s0) +
          (1 - rate ^ n) * (d / (R * H) / (1 - rate)) := width_ramp_tracks_fixed_point

public theorem invariant_and_accumulation_challenge :
    ∀ {R H sigma s0 d
    bound : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hs0 : 0 ≤ s0) (_hd : 0 < d) ,
    (∀ x : Rat, 0 ≤ x → x ≤ 1 →
        logistic (effR R H sigma) x ≤ effR R H sigma / 4
        ∧ (effR R H sigma ≤ 4 →
            0 ≤ logistic (effR R H sigma) x
              ∧ logistic (effR R H sigma) x ≤ 1))
      ∧ logistic (effR R H sigma) (1 / 2)
        = effR R H sigma / 4
      ∧ (effR R H sigma ≤ 4 ↔ H * (R - 4) / 4 ≤ sigma)
      ∧ (4 < effR R H sigma →
          1 < logistic (effR R H sigma) (1 / 2))
      ∧ (effR R H sigma ≤ 4 → ∀ x0 : Rat, 0 ≤ x0 →
          x0 ≤ 1 → ∀ n : Nat,
            0 ≤ orbit (effR R H sigma) x0 n
              ∧ orbit (effR R H sigma) x0 n ≤ 1)
      ∧ (∀ n : Nat, accumWidth s0 d n
          = n * s0 + d * ((n : Rat) ^ 2 - n) / 2)
      ∧ (∃ n : Nat, bound < widthRamp s0 d n)
      ∧ (∃ n : Nat, bound < accumWidth s0 d n) := invariant_and_accumulation

public theorem tolerance_attainment_challenge :
    ∀ {R H eps bound : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_he : 0 < eps) ,
    (∃ sigma : Rat, 0 ≤ sigma ∧ effR R H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ Rat.abs (multOf R H sigma - 2) < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ xStar R H sigma < bound)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ sharpFixed R - xStar R H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ R - effR R H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ multOf R H sigma - sharpMult R < eps) := tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {R H sigma : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    effR R H sigma ≠ 0
      ∧ xStar R H sigma ≠ 1
      ∧ multOf R H sigma ≠ 2
      ∧ (effR R H sigma = R ↔ sigma = 0)
      ∧ (xStar R H sigma = sharpFixed R ↔ sigma = 0)
      ∧ (multOf R H sigma = sharpMult R ↔ sigma = 0)
      ∧ 0 < effR R H sigma
      ∧ xStar R H sigma < 1
      ∧ multOf R H sigma < 2 := finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {R H t x m : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_ht0 : 0 < t)
    (_htR : t ≤ R) (_hx0 : 0 < x) (_hxsharp : x ≤ sharpFixed R)
    (_hm1 : sharpMult R ≤ m) (_hm2 : m < 2) ,
    (∃ sigma : Rat, (0 ≤ sigma ∧ effR R H sigma = t)
        ∧ ∀ b : Rat, 0 ≤ b → effR R H b = t → b = sigma)
      ∧ (∃ sigma : Rat, (0 ≤ sigma ∧ xStar R H sigma = x)
          ∧ ∀ b : Rat, 0 ≤ b → xStar R H b = x → b = sigma)
      ∧ (∃ sigma : Rat, (0 ≤ sigma ∧ multOf R H sigma = m)
          ∧ ∀ b : Rat, 0 ≤ b → multOf R H b = m → b = sigma)
      ∧ 0 < x ∧ x ≤ sharpFixed R := driven_attainment

public theorem width_regimes_challenge :
    ∀ {R H : Rat} (_hR : 0 < R)
    (_hH : 0 < H) ,
    effR R H 0 = R
      ∧ xStar R H 0 = sharpFixed R
      ∧ multOf R H 0 = sharpMult R
      ∧ effR R H H = R / 2
      ∧ xStar R H H = 1 - 2 / R
      ∧ multOf R H H = 2 - R / 2
      ∧ effR R H (2 * H) = R / 3
      ∧ xStar R H (2 * H) = 1 - 3 / R
      ∧ multOf R H (2 * H) = 2 - R / 3
      ∧ (1 < R → effR R H (sigma1 R H) = 1
          ∧ xStar R H (sigma1 R H) = 0
          ∧ multOf R H (sigma1 R H) = 1)
      ∧ (3 < R → effR R H (sigma3 R H) = 3
          ∧ xStar R H (sigma3 R H) = 2 / 3
          ∧ multOf R H (sigma3 R H) = -1)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          effR R H sigma ≤ R ∧ xStar R H sigma ≤ sharpFixed R
            ∧ sharpMult R ≤ multOf R H sigma) := width_regimes

public theorem scaling_regimes_challenge :
    ∀ {R H sigma k x : Rat}
    (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hk : 0 < k) ,
    effR R (k * H) (k * sigma) = effR R H sigma
      ∧ xStar R (k * H) (k * sigma) = xStar R H sigma
      ∧ multOf R (k * H) (k * sigma) = multOf R H sigma
      ∧ sigma3 R (k * H) = k * sigma3 R H
      ∧ sigma1 R (k * H) = k * sigma1 R H
      ∧ recSigmaX R (k * H) x = k * recSigmaX R H x
      ∧ effR (k * R) H sigma = k * effR R H sigma
      ∧ xStar (k * R) H sigma
        = 1 - 1 / (k * effR R H sigma)
      ∧ multOf (k * R) H sigma = 2 - k * effR R H sigma
      ∧ effR R (k * H) sigma
        = k * R * H / (k * H + sigma) := scaling_regimes

public theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ R H sigma : Rat,
        0 < R → 0 < H → 0 ≤ sigma →
        f (xStar R H sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ R H sigma : Rat,
          0 < R → 0 < H → 0 ≤ sigma →
          f (multOf R H sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ R H sigma : Rat,
          0 < R → 0 < H → 0 ≤ sigma →
          f (effR R H sigma) = sigma) := degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {R H sigma : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    (∀ x : Rat, sharpFixed R < x → ∀ b : Rat, 0 ≤ b →
        xStar R H b ≠ x)
      ∧ (∀ x : Rat, 1 ≤ x → ∀ b : Rat, 0 ≤ b →
          xStar R H b ≠ x)
      ∧ (∀ m : Rat, m < sharpMult R → ∀ b : Rat, 0 ≤ b →
          multOf R H b ≠ m)
      ∧ (∀ m : Rat, 2 ≤ m → ∀ b : Rat, 0 ≤ b →
          multOf R H b ≠ m)
      ∧ (∀ t : Rat, R < t → ∀ b : Rat, 0 ≤ b →
          effR R H b ≠ t)
      ∧ (∀ t : Rat, t ≤ 0 → ∀ b : Rat, 0 ≤ b →
          effR R H b ≠ t)
      ∧ (∀ x m : Rat, (1 - x) * (2 - m) ≠ 1 →
          ∀ b : Rat, 0 ≤ b →
            ¬ (xStar R H b = x ∧ multOf R H b = m))
      ∧ (∀ R2 H2 y : Rat, 0 < R2 → 0 < H2 →
          recSigmaX R2 H2 y ≠ sigma →
          xStar R2 H2 sigma ≠ y)
      ∧ (∀ R2 H2 lo1 hi1 lo2 hi2 : Rat,
          0 < R2 → 0 < H2 →
          recHi R H lo1 < recLo R2 H2 hi2 →
          ¬ (lo1 ≤ xStar R H sigma ∧ xStar R H sigma ≤ hi1
            ∧ lo2 ≤ xStar R2 H2 sigma
            ∧ xStar R2 H2 sigma ≤ hi2)) := falsification_kill_criteria

public theorem capstone_logistic_fixed_point_interface_challenge :
    ∀ {R H sigma : Rat}
    (_hR : 3 < R) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    0 < sigma3 R H ∧ sigma3 R H < sigma1 R H
      ∧ (sigma < sigma3 R H → 3 < effR R H sigma
          ∧ multOf R H sigma < -1)
      ∧ (sigma3 R H < sigma → sigma < sigma1 R H →
          1 < effR R H sigma ∧ effR R H sigma < 3
            ∧ Rat.abs (multOf R H sigma) < 1
            ∧ 0 < xStar R H sigma)
      ∧ (sigma1 R H < sigma → effR R H sigma < 1
          ∧ xStar R H sigma < 0 ∧ 1 < multOf R H sigma)
      ∧ recSigmaX R H (xStar R H sigma) = sigma
      ∧ (1 - xStar R H sigma) * (2 - multOf R H sigma) = 1
      ∧ (¬ ∃ f : Rat → Rat, ∀ R' H' sigma' : Rat,
          0 < R' → 0 < H' → 0 ≤ sigma' →
          f (xStar R' H' sigma') = sigma') := capstone_logistic_fixed_point_interface
