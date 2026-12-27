/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/


module

meta import LeanPoolLinters.Challenge

public import LeanPool.FabryPerotInterface.Attainment
public import LeanPool.FabryPerotInterface.Basic
public import LeanPool.FabryPerotInterface.Evolution
public import LeanPool.FabryPerotInterface.Falsification
public import LeanPool.FabryPerotInterface.Interval
public import LeanPool.FabryPerotInterface.Regimes

open LeanPool.FabryPerotInterface

challenge_pair

public section

public theorem airy_profile_exact_challenge :
    ∀ {F H sigma s : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hv : 0 ≤ s) (_hv1 : s ≤ 1) ,
    0 < transmit F H sigma s
      ∧ transmit F H sigma s ≤ 1
      ∧ transmit F H sigma 0 = 1
      ∧ trough F H sigma = 1 / (1 + effF F H sigma)
      ∧ contrast F H sigma
        = (1 - trough F H sigma) / (1 + trough F H sigma)
      ∧ recSigma F H 1 (trough F H sigma) = sigma
      ∧ transmit F H sigma (halfS F H sigma) = 1 / 2
      ∧ invTrans F H sigma s = 1 / transmit F H sigma s
      ∧ trough F H sigma ≤ transmit F H sigma s := airy_profile_exact

public theorem peak_trough_regime_exact_challenge :
    ∀ {F H sigma : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    (∀ s : Rat, 0 ≤ s →
      (transmit F H sigma s = 1 ↔ s = 0))
      ∧ trough F H sigma < 1
      ∧ ((∃ s : Rat, 0 ≤ s ∧ s ≤ 1
          ∧ transmit F H sigma s = 1 / 2)
        ↔ sigma ≤ critSigma F H)
      ∧ (trough F H sigma ≤ 1 / 2
        ↔ sigma ≤ critSigma F H)
      ∧ (1 / 2 < trough F H sigma
        ↔ critSigma F H < sigma)
      ∧ (halfS F H sigma ≤ 1 ↔ sigma ≤ critSigma F H) := peak_trough_regime_exact

public theorem width_raises_trough_challenge :
    ∀ {F H sigma s : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 < sigma)
    (_hv : 0 < s) ,
    transmit F H sigma 0 = transmit F H 0 0
      ∧ trough F H 0 < trough F H sigma
      ∧ contrast F H sigma < contrast F H 0
      ∧ effF F H sigma < F
      ∧ sharpTrans F s < transmit F H sigma s
      ∧ (critSigma F H < sigma ∨ sigma ≤ critSigma F H) := width_raises_trough

public theorem cross_readout_consistency_challenge :
    ∀ {F1 H1 F2 H2 sigma s v : Rat}
    (_hF1 : 0 < F1) (_hH1 : 0 < H1) (_hF2 : 0 < F2)
    (_hH2 : 0 < H2) (_hs : 0 ≤ sigma) (_hv : 0 < s)
    (_hw : 0 < v) ,
    recSigma F1 H1 1 (trough F1 H1 sigma) = sigma
      ∧ recSigma F2 H2 1 (trough F2 H2 sigma) = sigma
      ∧ recSigma F1 H1 s (transmit F1 H1 sigma s)
        = recSigma F1 H1 v (transmit F1 H1 sigma v)
      ∧ coeffOf s (transmit F1 H1 sigma s)
        = coeffOf v (transmit F1 H1 sigma v)
      ∧ coeffOf s (transmit F1 H1 sigma s)
        = effF F1 H1 sigma := cross_readout_consistency

public theorem width_identification_challenge :
    ∀ {F H sigma t s : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hv : 0 < s) (_ht0 : 0 < t) (_ht1 : t < 1) ,
    recSigma F H 1 (trough F H sigma) = sigma
      ∧ trough F H (recSigma F H 1 t) = t
      ∧ transmit F H (recSigma F H s t) s = t
      ∧ (0 ≤ recSigma F H s t ↔ sharpTrans F s ≤ t)
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (transmit F H a s = transmit F H b s ↔ a = b))
      ∧ (∀ a b : Rat, 0 ≤ a → 0 ≤ b →
          (trough F H a = trough F H b ↔ a = b)) := width_identification

public theorem monotonicity_exact_challenge :
    ∀ {F H sigma s v t u : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hv : 0 ≤ s) (_hw : s < v) (_ht0 : 0 < t)
    (_ht1 : t < 1) (_hu1 : u < 1) (_htu : t < u)
    (_hsp : 0 < s) ,
    transmit F H sigma v < transmit F H sigma s
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          transmit F H a s < transmit F H b s)
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          contrast F H b < contrast F H a)
      ∧ (∀ a b : Rat, 0 ≤ a → a < b →
          halfS F H a < halfS F H b)
      ∧ recSigma F H s t < recSigma F H s u
      ∧ effF F H sigma ≤ F := monotonicity_exact

public theorem interval_readout_bounds_challenge :
    ∀ {F H sigma lo hi : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hlo : 0 < lo) (_hlohi : lo ≤ hi) (_hhi1 : hi < 1)
    (_hfeas : 1 / (1 + F) ≤ hi)
    (_hmem : lo ≤ trough F H sigma
      ∧ trough F H sigma ≤ hi) ,
    recLo F H lo ≤ recHi F H hi
      ∧ recLo F H lo ≤ sigma ∧ sigma ≤ recHi F H hi
      ∧ (1 / (1 + F) ≤ lo →
          recHi F H hi - recLo F H lo
            = H * F * (hi / (1 - hi) - lo / (1 - lo)))
      ∧ (lo ≤ 1 / (1 + F) → recLo F H lo = 0)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 1 / (1 + F) ≤ t
          ∧ t < 1 ∧ recSigma F H 1 t = recLo F H lo)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 1 / (1 + F) ≤ t
          ∧ t < 1 ∧ recSigma F H 1 t = recHi F H hi)
      ∧ (∀ w : Rat, recLo F H lo ≤ w → w ≤ recHi F H hi →
          ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 1 / (1 + F) ≤ t
            ∧ t < 1 ∧ recSigma F H 1 t = w) := interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {F H sigma a b s : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_ha : 0 ≤ a)
    (_hlo : a ≤ sigma) (_hhi : sigma ≤ b) (_hv : 0 ≤ s) ,
    effF F H b ≤ effF F H sigma
      ∧ effF F H sigma ≤ effF F H a
      ∧ trough F H a ≤ trough F H sigma
      ∧ trough F H sigma ≤ trough F H b
      ∧ contrast F H b ≤ contrast F H sigma
      ∧ contrast F H sigma ≤ contrast F H a
      ∧ transmit F H a s ≤ transmit F H sigma s
      ∧ transmit F H sigma s ≤ transmit F H b s
      ∧ halfS F H a ≤ halfS F H sigma
      ∧ halfS F H sigma ≤ halfS F H b := interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {F1 H1 F2 H2 sigma lo1 hi1 lo2 hi2 : Rat}
    (_hF1 : 0 < F1) (_hH1 : 0 < H1) (_hF2 : 0 < F2)
    (_hH2 : 0 < H2) (_hs : 0 ≤ sigma)
    (_hlo1 : 0 < lo1) (_hhi1 : hi1 < 1) (_hle1 : lo1 ≤ hi1)
    (_hlo2 : 0 < lo2) (_hhi2 : hi2 < 1) (_hle2 : lo2 ≤ hi2)
    (_hmem1 : lo1 ≤ trough F1 H1 sigma
      ∧ trough F1 H1 sigma ≤ hi1)
    (_hmem2 : lo2 ≤ trough F2 H2 sigma
      ∧ trough F2 H2 sigma ≤ hi2) ,
    recLo F1 H1 lo1 ≤ sigma ∧ sigma ≤ recHi F1 H1 hi1
      ∧ recLo F2 H2 lo2 ≤ sigma ∧ sigma ≤ recHi F2 H2 hi2
      ∧ recLo F1 H1 lo1 ≤ recHi F2 H2 hi2
      ∧ recLo F2 H2 lo2 ≤ recHi F1 H1 hi1
      ∧ ¬ (recHi F1 H1 hi1 < recLo F2 H2 lo2)
      ∧ ¬ (recHi F2 H2 hi2 < recLo F1 H1 lo1) := interval_common_width

public theorem width_ramp_evolution_challenge :
    ∀ {F H s0 d : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs0 : 0 ≤ s0)
    (_hd : 0 < d) ,
    (∀ n : Nat, trough F H (widthRamp s0 d n)
        < trough F H (widthRamp s0 d (n + 1)))
      ∧ (∀ n : Nat, contrast F H (widthRamp s0 d (n + 1))
          < contrast F H (widthRamp s0 d n))
      ∧ (∀ n : Nat, transmit F H (widthRamp s0 d n) 0 = 1)
      ∧ (∃ n : Nat, critSigma F H < widthRamp s0 d n
          ∧ ∀ m : Nat, n ≤ m →
            critSigma F H < widthRamp s0 d m
            ∧ 1 / 2 < trough F H (widthRamp s0 d m))
      ∧ (∀ n : Nat, widthRamp s0 d n ≤ critSigma F H →
          trough F H (widthRamp s0 d n) ≤ 1 / 2) := width_ramp_evolution

public theorem phase_ramp_evolution_challenge :
    ∀ {F H sigma s0 d : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hs0 : 0 ≤ s0) (_hd : 0 < d) ,
    (∀ n : Nat, transmit F H sigma (phaseRamp s0 d (n + 1))
        < transmit F H sigma (phaseRamp s0 d n))
      ∧ (∃ n : Nat, halfS F H sigma < phaseRamp s0 d n
          ∧ ∀ m : Nat, n ≤ m →
            transmit F H sigma (phaseRamp s0 d m) < 1 / 2)
      ∧ (critSigma F H < sigma → ∀ s : Rat, 0 ≤ s →
          s ≤ 1 → 1 / 2 < transmit F H sigma s)
      ∧ (∀ n : Nat, phaseRamp s0 d n < halfS F H sigma →
          halfS F H sigma < phaseRamp s0 d (n + 1) →
          1 / 2 < transmit F H sigma (phaseRamp s0 d n)
          ∧ transmit F H sigma (phaseRamp s0 d (n + 1))
            < 1 / 2
          ∧ transmit F H sigma (phaseRamp s0 d n) ≠ 1 / 2
          ∧ transmit F H sigma (phaseRamp s0 d (n + 1))
            ≠ 1 / 2)
      ∧ (∀ n : Nat, phaseRamp s0 d n = halfS F H sigma →
          transmit F H sigma (phaseRamp s0 d n) = 1 / 2)
      ∧ (∀ s : Rat, 0 ≤ s → s ≤ 1 →
          transmit F H sigma s < 1 / 2 →
          sigma < critSigma F H) := phase_ramp_evolution

public theorem accumulation_exact_challenge :
    ∀ {F H sigma s0 d bound : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hs0 : 0 ≤ s0) (_hd : 0 < d) ,
    (∀ n : Nat, accumInv F H sigma s0 d n
        = n * (1 + effF F H sigma * s0)
          + effF F H sigma * d
            * ((n : Rat) * (n - 1) / 2))
      ∧ (∀ n : Nat, accumWidth s0 d n
          = n * s0 + d * ((n : Rat) * (n - 1) / 2))
      ∧ (∀ n : Nat, accumDiff F H sigma s0 d n
          = transmit F H sigma (phaseRamp s0 d n)
            - transmit F H sigma s0)
      ∧ (∃ n : Nat, bound < accumInv F H sigma s0 d n)
      ∧ (∃ n : Nat, bound < widthRamp s0 d n) := accumulation_exact

public theorem tolerance_attainment_challenge :
    ∀ {F H eps bound : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_heps : 0 < eps) ,
    (∃ sigma : Rat, 0 ≤ sigma
        ∧ 1 - trough F H sigma < eps
        ∧ contrast F H sigma < eps)
      ∧ (∃ sigma : Rat, 0 < sigma
          ∧ F - effF F H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ bound < halfS F H sigma) := tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {F H sigma s : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hv : 0 < s) ,
    trough F H sigma < 1
      ∧ transmit F H sigma s < 1
      ∧ transmit F H sigma 0 = 1
      ∧ 0 < contrast F H sigma
      ∧ 0 < effF F H sigma
      ∧ (transmit F H sigma s = sharpTrans F s
          ↔ sigma = 0)
      ∧ (trough F H sigma = trough F H 0 ↔ sigma = 0)
      ∧ (contrast F H sigma = contrast F H 0
          ↔ sigma = 0) := finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {F H t c u m : Rat}
    (_hF : 0 < F) (_hH : 0 < H)
    (_ht0 : 0 < t) (_ht1 : t < 1) (_htfeas : 1 / (1 + F) ≤ t)
    (_hc0 : 0 < c) (_hc1 : c ≤ F / (2 + F))
    (_hu : 1 / F ≤ u) (_hm0 : -1 < m) (_hm1 : m ≤ F - 1) ,
    (∃ sigma : Rat, 0 ≤ sigma ∧ trough F H sigma = t
        ∧ ∀ b : Rat, 0 ≤ b → trough F H b = t → b = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ contrast F H sigma = c
          ∧ ∀ b : Rat, 0 ≤ b → contrast F H b = c
            → b = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ halfS F H sigma = u
          ∧ ∀ b : Rat, 0 ≤ b → halfS F H b = u → b = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ halfMargin F H sigma = m
          ∧ ∀ b : Rat, 0 ≤ b → halfMargin F H b = m
            → b = sigma) := driven_attainment

public theorem width_regimes_challenge :
    ∀ {F H sigma : Rat} (_hF : 0 < F)
    (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    effF F H 0 = F
      ∧ trough F H 0 = 1 / (1 + F)
      ∧ contrast F H 0 = F / (2 + F)
      ∧ halfS F H 0 = 1 / F
      ∧ effF F H H = F / 2
      ∧ trough F H H = 2 / (2 + F)
      ∧ contrast F H H = F / (4 + F)
      ∧ halfS F H H = 2 / F
      ∧ effF F H (2 * H) = F / 3
      ∧ trough F H (2 * H) = 3 / (3 + F)
      ∧ (0 ≤ critSigma F H →
          trough F H (critSigma F H) = 1 / 2
          ∧ effF F H (critSigma F H) = 1)
      ∧ 1 / (1 + F) ≤ trough F H sigma
      ∧ 1 / F ≤ halfS F H sigma := width_regimes

public theorem scaling_regimes_challenge :
    ∀ {F H sigma s k t : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma)
    (_hv : 0 ≤ s) (_hk : 0 < k) ,
    effF F (k * H) (k * sigma) = effF F H sigma
      ∧ transmit F (k * H) (k * sigma) s
        = transmit F H sigma s
      ∧ trough F (k * H) (k * sigma) = trough F H sigma
      ∧ contrast F (k * H) (k * sigma) = contrast F H sigma
      ∧ critSigma F (k * H) = k * critSigma F H
      ∧ recSigma F (k * H) s t = k * recSigma F H s t
      ∧ effF (k * F) H sigma = k * effF F H sigma
      ∧ transmit (k * F) H sigma (s / k)
        = transmit F H sigma s
      ∧ halfS F (k * H) (k * sigma) = halfS F H sigma := scaling_regimes

public theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
        0 < F → 0 < H → 0 ≤ sigma →
        f (transmit F H sigma 0) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
          0 < F → 0 < H → 0 ≤ sigma →
          f (trough F H sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
          0 < F → 0 < H → 0 ≤ sigma →
          f (contrast F H sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
          0 < F → 0 < H → 0 ≤ sigma →
          f (halfS F H sigma) = sigma) := degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {F H sigma p t : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 ≤ sigma) ,
    (p ≠ 1 → ∀ b : Rat, 0 ≤ b →
        transmit F H b 0 ≠ p)
      ∧ (t < 1 / (1 + F) → ∀ b : Rat, 0 ≤ b →
          trough F H b ≠ t)
      ∧ (1 ≤ t → ∀ b : Rat, 0 ≤ b → trough F H b ≠ t)
      ∧ (critSigma F H < sigma → ∀ s : Rat, 0 ≤ s →
          s ≤ 1 → transmit F H sigma s ≠ 1 / 2)
      ∧ (∀ v u : Rat, 0 < v → 0 < u → u < 1 →
          u ≠ transmit F H sigma v →
          recSigma F H v u ≠ sigma)
      ∧ (∀ F2 H2 lo1 hi1 lo2 hi2 : Rat,
          0 < F2 → 0 < H2 → 0 < lo1 → hi1 < 1 →
          lo1 ≤ hi1 → 0 < lo2 → hi2 < 1 → lo2 ≤ hi2 →
          recHi F H hi1 < recLo F2 H2 lo2 →
          ¬ (lo1 ≤ trough F H sigma
            ∧ trough F H sigma ≤ hi1
            ∧ lo2 ≤ trough F2 H2 sigma
            ∧ trough F2 H2 sigma ≤ hi2)) := falsification_kill_criteria

public theorem capstone_fabry_perot_interface_challenge :
    ∀ {F H sigma s : Rat}
    (_hF : 0 < F) (_hH : 0 < H) (_hs : 0 < sigma)
    (_hv : 0 < s) (_hv1 : s ≤ 1) ,
    transmit F H sigma 0 = 1
      ∧ trough F H 0 < trough F H sigma
      ∧ contrast F H sigma < contrast F H 0
      ∧ sharpTrans F s < transmit F H sigma s
      ∧ ((∃ v : Rat, 0 ≤ v ∧ v ≤ 1
            ∧ transmit F H sigma v = 1 / 2)
          ↔ sigma ≤ critSigma F H)
      ∧ recSigma F H 1 (trough F H sigma) = sigma
      ∧ (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
          0 < F → 0 < H → 0 ≤ sigma →
          f (transmit F H sigma 0) = sigma) := capstone_fabry_perot_interface
