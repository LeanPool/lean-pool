/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.RossbyWaveInterface.Attainment
public import LeanPool.RossbyWaveInterface.Basic
public import LeanPool.RossbyWaveInterface.Evolution
public import LeanPool.RossbyWaveInterface.Falsification
public import LeanPool.RossbyWaveInterface.Interval
public import LeanPool.RossbyWaveInterface.Regimes

open LeanPool.RossbyWaveInterface

challenge_pair

theorem dispersion_profile_exact_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    phaseSpeed B k l mu sigma < 0
      ∧ omega B k l mu sigma < 0
      ∧ omega B k l mu sigma
        = k * phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu 0
        < phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu sigma
          * denom k l mu sigma = -B
      ∧ omega B k l mu sigma * omega B k l mu sigma
        ≤ B * B / (4 * transverse l mu sigma)
      ∧ phaseSpeed B k l mu sigma
          < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
          < -phaseSpeed B k l mu sigma
      ∧ recSigmaSq B (phaseSpeed B k l mu sigma)
          k l mu = sigma * sigma
      ∧ recBeta (phaseSpeed B k l mu sigma)
          k l mu sigma = B := sorry

theorem phase_group_sign_exact_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    phaseSpeed B k l mu sigma < 0
      ∧ omega B k l mu sigma < 0
      ∧ (0 < groupVel B k l mu sigma
        ↔ sigma * sigma < thresholdSq k l mu)
      ∧ (groupVel B k l mu sigma = 0
        ↔ sigma * sigma = thresholdSq k l mu)
      ∧ (groupVel B k l mu sigma < 0
        ↔ thresholdSq k l mu < sigma * sigma)
      ∧ (omega B k l mu sigma = 0 ↔ k = 0)
      ∧ phaseSpeed B k l mu sigma
          < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
          < -phaseSpeed B k l mu sigma := sorry

theorem group_reversal_threshold_challenge :
    ∀ {B k l mu s1 s2 : Rat} (hB : 0 < B) (hmu : 0 ≤ mu) (hs1 : 0 < s1) (hs2 : 0 < s2) (h1 : s1 * s1 < thresholdSq k l mu) (h2 : thresholdSq k l mu < s2 * s2) ,
    0 < groupVel B k l mu s1
      ∧ groupVel B k l mu s2 < 0
      ∧ phaseSpeed B k l mu s1 < 0
      ∧ phaseSpeed B k l mu s2 < 0
      ∧ s1 < s2
      ∧ phaseSpeed B k l mu s1
        < phaseSpeed B k l mu s2 := sorry

theorem cross_readout_consistency_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    recSigmaSq B (phaseSpeed B k l mu sigma) k l mu
        = sigma * sigma
      ∧ recBeta (phaseSpeed B k l mu sigma)
          k l mu sigma = B
      ∧ (∀ k2 : Rat,
          recSigmaSq B (phaseSpeed B k2 l mu sigma)
              k2 l mu
            = recSigmaSq B (phaseSpeed B k l mu sigma)
              k l mu)
      ∧ (∀ k2 : Rat,
          -B / phaseSpeed B k l mu sigma
              - (-B / phaseSpeed B k2 l mu sigma)
            = k * k - k2 * k2)
      ∧ (∀ B2 : Rat, B2 ≠ 0 →
          phaseSpeed B2 k l mu sigma
              / phaseSpeed B k l mu sigma
            = B2 / B)
      ∧ omega B k l mu sigma
        = k * phaseSpeed B k l mu sigma := sorry

theorem width_identification_challenge :
    ∀ {B k l mu s1 s2 : Rat} (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu) (hs1 : 0 < s1) (hs2 : 0 < s2) ,
    (phaseSpeed B k l mu s1
        = phaseSpeed B k l mu s2 → s1 = s2)
      ∧ (omega B k l mu s1 = omega B k l mu s2
        → s1 = s2)
      ∧ (s1 < s2 → phaseSpeed B k l mu s1
          < phaseSpeed B k l mu s2)
      ∧ recSigmaSq B (phaseSpeed B k l mu s1) k l mu
          = s1 * s1
      ∧ recSigmaSq B (phaseSpeed B k l mu s2) k l mu
          = s2 * s2
      ∧ (s1 * s1 < thresholdSq k l mu
          → thresholdSq k l mu < s2 * s2
          → 0 < groupVel B k l mu s1
            ∧ groupVel B k l mu s2 < 0) := sorry

theorem monotonicity_exact_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    (∀ s1 s2 : Rat, 0 < s1 → s1 < s2
        → phaseSpeed B k l mu s1
          < phaseSpeed B k l mu s2)
      ∧ (∀ mu1 mu2 : Rat, 0 ≤ mu1 → mu1 < mu2
          → phaseSpeed B k l mu1 sigma
            < phaseSpeed B k l mu2 sigma)
      ∧ (∀ B1 B2 : Rat, B1 < B2
          → phaseSpeed B2 k l mu sigma
            < phaseSpeed B1 k l mu sigma)
      ∧ (∀ k1 k2 : Rat, k1 * k1 < k2 * k2
          → phaseSpeed B k1 l mu sigma
            < phaseSpeed B k2 l mu sigma)
      ∧ (∀ l1 l2 : Rat, l1 * l1 < l2 * l2
          → phaseSpeed B k l1 mu sigma
            < phaseSpeed B k l2 mu sigma)
      ∧ (∀ c1 c2 : Rat, c2 < 0 → c1 < c2
          → recSigmaSq B c1 k l mu
            < recSigmaSq B c2 k l mu) := sorry

theorem interval_readout_bounds_challenge :
    ∀ {B k l mu sigma clo chi : Rat} (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma) (hchi : chi < 0) (hlo : clo ≤ phaseSpeed B k l mu sigma) (hhi : phaseSpeed B k l mu sigma ≤ chi) ,
    recSigmaSq B clo k l mu ≤ sigma * sigma
      ∧ sigma * sigma ≤ recSigmaSq B chi k l mu
      ∧ recSigmaSq B chi k l mu
          - recSigmaSq B clo k l mu
        = -B / chi + B / clo
      ∧ recSigmaSq B (phaseSpeed B k l mu sigma)
          k l mu = sigma * sigma
      ∧ -chi * denom k l mu sigma ≤ B
      ∧ B ≤ -clo * denom k l mu sigma := sorry

theorem interval_width_bounds_challenge :
    ∀ {B k l mu s1 sigma s2 : Rat} (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu) (hs1 : 0 < s1) (h1 : s1 ≤ sigma) (h2 : sigma ≤ s2) ,
    phaseSpeed B k l mu s1
        ≤ phaseSpeed B k l mu sigma
      ∧ phaseSpeed B k l mu sigma
        ≤ phaseSpeed B k l mu s2
      ∧ phaseSpeed B k l mu s1
        < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
        < -phaseSpeed B k l mu s1
      ∧ k * phaseSpeed B k l mu s1
        ≤ omega B k l mu sigma
      ∧ omega B k l mu sigma
        ≤ k * phaseSpeed B k l mu s2
      ∧ (s2 * s2 < thresholdSq k l mu
          → ∀ s : Rat, s1 ≤ s → s ≤ s2
            → 0 < groupVel B k l mu s)
      ∧ (thresholdSq k l mu < s1 * s1
          → ∀ s : Rat, s1 ≤ s → s ≤ s2
            → groupVel B k l mu s < 0) := sorry

theorem interval_common_width_challenge :
    ∀ {B k1 k2 l mu sigma clo1 chi1 clo2 chi2 : Rat} (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma) (hchi1 : chi1 < 0) (hchi2 : chi2 < 0) (hlo1 : clo1 ≤ phaseSpeed B k1 l mu sigma) (hhi1 : phaseSpeed B k1 l mu sigma ≤ chi1) (hlo2 : clo2 ≤ phaseSpeed B k2 l mu sigma) (hhi2 : phaseSpeed B k2 l mu sigma ≤ chi2) ,
    recSigmaSq B clo1 k1 l mu
        ≤ recSigmaSq B chi2 k2 l mu
      ∧ recSigmaSq B clo2 k2 l mu
        ≤ recSigmaSq B chi1 k1 l mu
      ∧ ¬ recSigmaSq B chi1 k1 l mu
          < recSigmaSq B clo2 k2 l mu
      ∧ ¬ recSigmaSq B chi2 k2 l mu
          < recSigmaSq B clo1 k1 l mu
      ∧ recSigmaSq B (phaseSpeed B k1 l mu sigma)
          k1 l mu = sigma * sigma
      ∧ recSigmaSq B (phaseSpeed B k2 l mu sigma)
          k2 l mu = sigma * sigma := sorry

theorem phase_packet_evolution_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    phaseAccum B k l mu sigma 0 = 0
      ∧ (∀ n : Nat, phaseAccum B k l mu sigma (n + 1)
          = phaseAccum B k l mu sigma n
            + omega B k l mu sigma)
      ∧ packetDisp B k l mu sigma 0 = 0
      ∧ (∀ n : Nat, packetDisp B k l mu sigma (n + 1)
          = packetDisp B k l mu sigma n
            + groupVel B k l mu sigma)
      ∧ (∀ n : Nat, 0 < n
          → phaseAccum B k l mu sigma n < 0)
      ∧ (∀ target : Rat, ∃ n : Nat,
          phaseAccum B k l mu sigma n < target)
      ∧ (sigma * sigma < thresholdSq k l mu
          → ∀ n : Nat, 0 < n
            → 0 < packetDisp B k l mu sigma n)
      ∧ (thresholdSq k l mu < sigma * sigma
          → ∀ n : Nat, 0 < n
            → packetDisp B k l mu sigma n < 0) := sorry

theorem threshold_crossing_evolution_challenge :
    ∀ {B k l mu s0 d : Rat} (hB : 0 < B) (hmu : 0 ≤ mu) (hs0 : 0 < s0) (hd : 0 < d) ,
    (∃ n : Nat,
        groupVel B k l mu (widthRamp s0 d n) < 0
        ∧ ∀ m : Nat, n ≤ m
            → groupVel B k l mu (widthRamp s0 d m) < 0)
      ∧ (∀ m : Nat,
          phaseSpeed B k l mu (widthRamp s0 d m) < 0)
      ∧ (∀ n : Nat,
          phaseSpeed B k l mu (widthRamp s0 d n)
            < phaseSpeed B k l mu
              (widthRamp s0 d (n + 1)))
      ∧ (∃ n : Nat,
          0 < groupVel B (waveRamp k d n) l mu s0
          ∧ ∀ m : Nat, n ≤ m
              → 0 < groupVel B (waveRamp k d m) l mu s0) := sorry

theorem accumulation_exact_challenge :
    ∀ {B d k l mu sigma : Rat} (hB : 0 < B) (hd : 0 ≤ d) (hk : 0 < k) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    (∀ n : Nat, betaRampAccum B d k l mu sigma n
        = -((n : Rat) * B
            + d * ((n : Rat) * ((n : Rat) - 1) / 2)) * k
          / denom k l mu sigma)
      ∧ (∀ n : Nat,
          betaRampAccum B d k l mu sigma (n + 1)
              - betaRampAccum B d k l mu sigma n
            = omega (B + (n : Rat) * d) k l mu sigma)
      ∧ (∀ n : Nat, 0 < n
          → betaRampAccum B d k l mu sigma n < 0)
      ∧ (∀ m n : Nat,
          phaseAccum B k l mu sigma (m + n)
            = phaseAccum B k l mu sigma m
              + phaseAccum B k l mu sigma n)
      ∧ (∀ m n : Nat,
          packetDisp B k l mu sigma (m + n)
            = packetDisp B k l mu sigma m
              + packetDisp B k l mu sigma n)
      ∧ betaRampAccum B d k l mu sigma 0 = 0 := sorry

theorem tolerance_attainment_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    (∀ eps : Rat, 0 < eps
        → ∃ s : Rat, 0 < s
          ∧ -eps < phaseSpeed B k l mu s
          ∧ -eps < groupVel B k l mu s
          ∧ groupVel B k l mu s < eps)
      ∧ (∀ eps : Rat, 0 < eps
          → ∃ s : Rat, 0 < s
            ∧ phaseSpeed B k l mu s
                - phaseSpeed B k l mu 0 < eps)
      ∧ (∀ target : Rat, ∃ n : Nat,
          phaseAccum B k l mu sigma n < target)
      ∧ (∀ eps : Rat, 0 < eps
          → ∃ s : Rat, 0 < s
            ∧ phaseSpeed B k l mu s < 0) := sorry

theorem finite_arrival_obstruction_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    phaseSpeed B k l mu sigma ≠ 0
      ∧ phaseSpeed B k l mu sigma
          ≠ phaseSpeed B k l mu 0
      ∧ groupVel B k l mu sigma
          ≠ phaseSpeed B k l mu sigma
      ∧ groupVel B k l mu sigma
          ≠ -phaseSpeed B k l mu sigma
      ∧ (omega B k l mu sigma = 0 ↔ k = 0)
      ∧ (groupVel B k l mu sigma = 0
          ↔ sigma * sigma = thresholdSq k l mu)
      ∧ (omega B k l mu sigma * omega B k l mu sigma
            = B * B / (4 * transverse l mu sigma)
          ↔ k * k = transverse l mu sigma) := sorry

theorem driven_attainment_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    (∀ c : Rat, c < 0
        → ∃ B2 : Rat, 0 < B2
          ∧ phaseSpeed B2 k l mu sigma = c
          ∧ ∀ B3 : Rat,
              phaseSpeed B3 k l mu sigma = c
              → B3 = B2)
      ∧ (∀ c : Rat, c < 0
          → 0 ≤ -B / c - k * k - l * l - sigma * sigma
          → ∃ mu2 : Rat, 0 ≤ mu2
            ∧ phaseSpeed B k l mu2 sigma = c
            ∧ ∀ mu3 : Rat, 0 ≤ mu3
                → phaseSpeed B k l mu3 sigma = c
                → mu3 = mu2)
      ∧ (0 ≤ k * k - l * l - sigma * sigma
          → ∃ mu2 : Rat, 0 ≤ mu2
            ∧ groupVel B k l mu2 sigma = 0
            ∧ ∀ mu3 : Rat, 0 ≤ mu3
                → groupVel B k l mu3 sigma = 0
                → mu3 = mu2)
      ∧ recSigmaSq B (phaseSpeed B k l mu sigma)
          k l mu = sigma * sigma := sorry

theorem width_regimes_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hk : k ≠ 0) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    phaseSpeed B k l mu 0
        = -B / sharpDenom k l mu
      ∧ (0 < groupVel B k l mu 0
          ↔ l * l + mu < k * k)
      ∧ (sigma * sigma = sharpDenom k l mu
          → phaseSpeed B k l mu sigma
            = phaseSpeed B k l mu 0 / 2)
      ∧ omega B 0 l mu sigma = 0
      ∧ groupVel B 0 l mu sigma < 0
      ∧ groupVel B 0 l mu sigma
          = phaseSpeed B 0 l mu sigma
      ∧ groupVel B k 0 0 0 = -phaseSpeed B k 0 0 0
      ∧ -phaseSpeed B k l mu sigma
          ≤ B / (sigma * sigma)
      ∧ phaseSpeed B k l mu (-sigma)
          = phaseSpeed B k l mu sigma
      ∧ omega B (-k) l mu sigma
          = -omega B k l mu sigma := sorry

theorem scaling_regimes_challenge :
    ∀ {B t k l mu sigma : Rat} (ht : 0 < t) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    denom (t * k) (t * l) (t * t * mu) (t * sigma)
        = t * t * denom k l mu sigma
      ∧ phaseSpeed B (t * k) (t * l) (t * t * mu)
            (t * sigma)
          = phaseSpeed B k l mu sigma / (t * t)
      ∧ omega B (t * k) (t * l) (t * t * mu)
            (t * sigma)
          = omega B k l mu sigma / t
      ∧ groupVel B (t * k) (t * l) (t * t * mu)
            (t * sigma)
          = groupVel B k l mu sigma / (t * t)
      ∧ phaseSpeed (t * B) k l mu sigma
          = t * phaseSpeed B k l mu sigma
      ∧ thresholdSq (t * k) (t * l) (t * t * mu)
          = t * t * thresholdSq k l mu
      ∧ transverse (t * l) (t * t * mu) (t * sigma)
          = t * t * transverse l mu sigma
      ∧ (∀ c : Rat, c ≠ 0
          → recSigmaSq B (c / (t * t))
              (t * k) (t * l) (t * t * mu)
            = t * t * recSigmaSq B c k l mu) := sorry

theorem degeneracy_obstruction_challenge :
    (∀ f : Rat → Rat,
        ¬ ∀ B k l mu sigma : Rat, 0 < B → 0 ≤ mu
            → 0 < sigma
            → f (phaseSpeed B k l mu sigma) = sigma)
      ∧ (∀ f : Rat → Rat,
          ¬ ∀ B k l mu sigma : Rat, 0 < B → 0 ≤ mu
              → 0 < sigma
              → f (omega B k l mu sigma) = sigma)
      ∧ (∀ f : Rat → Rat,
          ¬ ∀ B k l mu sigma : Rat, 0 < B → 0 ≤ mu
              → 0 < sigma
              → f (groupVel B k l mu sigma) = B)
      ∧ (∀ B k l mu sigma : Rat,
          phaseSpeed B k l mu (-sigma)
              = phaseSpeed B k l mu sigma
            ∧ groupVel B k l mu (-sigma)
              = groupVel B k l mu sigma) := sorry

theorem falsification_kill_criteria_challenge :
    ∀ {B k l mu sigma : Rat} (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu) (hs : 0 < sigma) ,
    ¬ 0 ≤ phaseSpeed B k l mu sigma
      ∧ ¬ groupVel B k l mu sigma
          ≤ phaseSpeed B k l mu sigma
      ∧ ¬ -phaseSpeed B k l mu sigma
          ≤ groupVel B k l mu sigma
      ∧ ¬ 0 ≤ omega B k l mu sigma
      ∧ (thresholdSq k l mu ≤ sigma * sigma
          → ¬ 0 < groupVel B k l mu sigma)
      ∧ (sigma * sigma ≤ thresholdSq k l mu
          → ¬ groupVel B k l mu sigma < 0)
      ∧ (∀ k3 c3 : Rat,
          recSigmaSq B c3 k3 l mu ≠ sigma * sigma
          → c3 ≠ phaseSpeed B k3 l mu sigma) := sorry

theorem capstone_rossby_wave_interface_challenge :
    ∀ {B k l mu sigma d : Rat} (hB : 0 < B) (hk : 0 < k) (hmu : 0 ≤ mu) (hs : 0 < sigma) (hd : 0 < d) ,
    phaseSpeed B k l mu sigma < 0
      ∧ omega B k l mu sigma
        = k * phaseSpeed B k l mu sigma
      ∧ recSigmaSq B (phaseSpeed B k l mu sigma)
          k l mu = sigma * sigma
      ∧ (0 < groupVel B k l mu sigma
          ↔ sigma * sigma < thresholdSq k l mu)
      ∧ (groupVel B k l mu sigma < 0
          ↔ thresholdSq k l mu < sigma * sigma)
      ∧ phaseSpeed B k l mu sigma
          < groupVel B k l mu sigma
      ∧ groupVel B k l mu sigma
          < -phaseSpeed B k l mu sigma
      ∧ (∃ n : Nat,
          groupVel B k l mu (widthRamp sigma d n) < 0
          ∧ ∀ m : Nat, n ≤ m
              → groupVel B k l mu (widthRamp sigma d m)
                < 0)
      ∧ (∀ f : Rat → Rat,
          ¬ ∀ B2 k2 l2 mu2 s2 : Rat, 0 < B2 → 0 ≤ mu2
              → 0 < s2
              → f (phaseSpeed B2 k2 l2 mu2 s2) = s2) := sorry
