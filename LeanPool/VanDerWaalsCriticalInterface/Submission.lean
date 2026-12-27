/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.VanDerWaalsCriticalInterface.Attainment
public import LeanPool.VanDerWaalsCriticalInterface.Basic
public import LeanPool.VanDerWaalsCriticalInterface.Evolution
public import LeanPool.VanDerWaalsCriticalInterface.Falsification
public import LeanPool.VanDerWaalsCriticalInterface.Interval
public import LeanPool.VanDerWaalsCriticalInterface.Regimes

open LeanPool.VanDerWaalsCriticalInterface

challenge_pair

public section

public theorem vdw_profile_exact_challenge :
    ∀ {a b R T V sigma : Rat} (_ha : 0 < a)
    (_hb : 0 < b) (_hR : 0 < R) (_hT : 0 < T) (_hs : 0 ≤ sigma)
    (_hV : b + sigma < V) ,
    0 < critV b sigma
      ∧ 0 < critP a b sigma
      ∧ 0 < critT a b R sigma
      ∧ sharpV b ≤ critV b sigma
      ∧ critP a b sigma ≤ sharpP a b
      ∧ critT a b R sigma ≤ sharpT a b R
      ∧ critP a b sigma * critV b sigma
          / (R * critT a b R sigma) = 3 / 8
      ∧ redP a b R T V sigma
          = redLaw (redT a b R T sigma) (redV b V sigma)
      ∧ recSigmaV b (critV b sigma) = sigma
      ∧ recSigmaT a b R (critT a b R sigma) = sigma
      ∧ a / (27 * critP a b sigma) = (b + sigma) ^ 2 := vdw_profile_exact

public theorem critical_temperature_regime_exact_challenge :
    ∀ {a b R T sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hR : 0 < R) (_hT : 0 < T)
    (_hs : 0 ≤ sigma) ,
    (T < critT a b R sigma ↔ sigma < critSigma a b R T)
      ∧ (T = critT a b R sigma ↔ sigma = critSigma a b R T)
      ∧ (critT a b R sigma < T ↔ critSigma a b R T < sigma)
      ∧ (0 < margin a b R T sigma ↔ T < critT a b R sigma)
      ∧ (0 < critSigma a b R T ↔ T < sharpT a b R)
      ∧ (redT a b R T sigma < 1 ↔ T < critT a b R sigma) := critical_temperature_regime_exact

public theorem critical_temperature_crossing_challenge :
    ∀ {a b R T : Rat} (_ha : 0 < a)
    (_hb : 0 < b) (_hR : 0 < R) (_hT : 0 < T)
    (_hsharp : T < sharpT a b R) ,
    0 < critSigma a b R T
      ∧ T < critT a b R 0
      ∧ margin a b R T (critSigma a b R T) = 0
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          sigma < critSigma a b R T → T < critT a b R sigma)
      ∧ (∀ sigma : Rat, critSigma a b R T < sigma →
          critT a b R sigma < T)
      ∧ critP a b (critSigma a b R T)
          * critV b (critSigma a b R T)
          / (R * critT a b R (critSigma a b R T)) = 3 / 8 := critical_temperature_crossing

public theorem cross_readout_consistency_challenge :
    ∀ {a b R a2 b2 R2 sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hR : 0 < R) (_ha2 : 0 < a2)
    (_hb2 : 0 < b2) (_hR2 : 0 < R2) (_hs : 0 ≤ sigma) ,
    recSigmaV b (critV b sigma) = sigma
      ∧ recSigmaV b2 (critV b2 sigma) = sigma
      ∧ recSigmaT a b R (critT a b R sigma) = sigma
      ∧ recSigmaT a2 b2 R2 (critT a2 b2 R2 sigma) = sigma
      ∧ critP a b sigma * critV b sigma
          / (R * critT a b R sigma) = 3 / 8
      ∧ critP a2 b2 sigma * critV b2 sigma
          / (R2 * critT a2 b2 R2 sigma) = 3 / 8
      ∧ critT a b R sigma * (b + sigma) = 8 * a / (27 * R)
      ∧ critP a b sigma * (critV b sigma) ^ 2 = a / 3
      ∧ spinBound 1 = 1 := cross_readout_consistency

public theorem width_identification_challenge :
    ∀ {a b R T V : Rat} (_ha : 0 < a)
    (_hb : 0 < b) (_hR : 0 < R) (_hT : 0 < T) ,
    (∀ s1 s2 : Rat, critV b s1 = critV b s2 → s1 = s2)
      ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → 0 ≤ s2 →
          critT a b R s1 = critT a b R s2 → s1 = s2)
      ∧ (∀ sigma : Rat, recSigmaV b (critV b sigma) = sigma)
      ∧ (∀ v : Rat, critV b (recSigmaV b v) = v)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          recSigmaT a b R (critT a b R sigma) = sigma)
      ∧ (∀ t : Rat, 0 < t →
          critT a b R (recSigmaT a b R t) = t)
      ∧ (∀ sigma : Rat, 0 ≤ sigma → critT a b R sigma = T →
          sigma = critSigma a b R T)
      ∧ (∀ s1 s2 : Rat, b + s1 < V → b + s2 < V →
          pressure a b R T V s1 = pressure a b R T V s2 →
          s1 = s2) := width_identification

public theorem monotonicity_exact_challenge :
    ∀ {a b R T V : Rat} (_ha : 0 < a)
    (_hb : 0 < b) (_hR : 0 < R) (_hT : 0 < T) ,
    (∀ s1 s2 : Rat, s1 < s2 → critV b s1 < critV b s2)
      ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → s1 < s2 →
          critP a b s2 < critP a b s1)
      ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → s1 < s2 →
          critT a b R s2 < critT a b R s1)
      ∧ (∀ s1 s2 : Rat, s1 < s2 → b + s2 < V →
          pressure a b R T V s1 < pressure a b R T V s2)
      ∧ (∀ t1 t2 : Rat, 0 < t1 → t1 < t2 →
          recSigmaT a b R t2 < recSigmaT a b R t1)
      ∧ (∀ v1 v2 : Rat, v1 < v2 →
          recSigmaV b v1 < recSigmaV b v2) := monotonicity_exact

public theorem interval_readout_bounds_challenge :
    ∀ {a b R lo hi sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hR : 0 < R) (_hs : 0 ≤ sigma)
    (_hlo : 0 < lo) (_h1 : lo ≤ critT a b R sigma)
    (_h2 : critT a b R sigma ≤ hi) ,
    loBoundT a b R hi ≤ sigma
      ∧ sigma ≤ recSigmaT a b R lo
      ∧ 0 ≤ loBoundT a b R hi
      ∧ (sharpT a b R ≤ hi → loBoundT a b R hi = 0)
      ∧ (hi ≤ sharpT a b R →
          recSigmaT a b R lo - loBoundT a b R hi
            = 8 * a * (hi - lo) / (27 * R * lo * hi))
      ∧ (∀ w : Rat, loBoundT a b R hi ≤ w →
          w ≤ recSigmaT a b R lo →
          lo ≤ critT a b R w ∧ critT a b R w ≤ hi
            ∧ 0 ≤ w) := interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {a b R T V slo shi sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hR : 0 < R) (_hT : 0 < T)
    (_hlo : 0 ≤ slo) (_h1 : slo ≤ sigma) (_h2 : sigma ≤ shi)
    (_hV : b + shi < V) ,
    critV b slo ≤ critV b sigma
      ∧ critV b sigma ≤ critV b shi
      ∧ critP a b shi ≤ critP a b sigma
      ∧ critP a b sigma ≤ critP a b slo
      ∧ critT a b R shi ≤ critT a b R sigma
      ∧ critT a b R sigma ≤ critT a b R slo
      ∧ margin a b R T shi ≤ margin a b R T sigma
      ∧ margin a b R T sigma ≤ margin a b R T slo
      ∧ pressure a b R T V slo ≤ pressure a b R T V sigma
      ∧ pressure a b R T V sigma ≤ pressure a b R T V shi := interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {a b R a2 b2 R2 lo1 hi1 lo2 hi2 sigma : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hR : 0 < R) (_ha2 : 0 < a2)
    (_hb2 : 0 < b2) (_hR2 : 0 < R2) (_hs : 0 ≤ sigma)
    (_hlo1 : 0 < lo1) (_h1 : lo1 ≤ critT a b R sigma)
    (_h2 : critT a b R sigma ≤ hi1)
    (_hlo2 : 0 < lo2) (_h3 : lo2 ≤ critT a2 b2 R2 sigma)
    (_h4 : critT a2 b2 R2 sigma ≤ hi2) ,
    loBoundT a b R hi1 ≤ recSigmaT a2 b2 R2 lo2
      ∧ loBoundT a2 b2 R2 hi2 ≤ recSigmaT a b R lo1
      ∧ loBoundT a b R hi1 ≤ sigma
      ∧ sigma ≤ recSigmaT a b R lo1
      ∧ loBoundT a2 b2 R2 hi2 ≤ sigma
      ∧ sigma ≤ recSigmaT a2 b2 R2 lo2 := interval_common_width

public theorem width_ramp_evolution_challenge :
    ∀ {a b R T s0 d : Rat} (_ha : 0 < a)
    (_hb : 0 < b) (_hR : 0 < R) (_hT : 0 < T) (_hs0 : 0 ≤ s0)
    (_hd : 0 < d) ,
    (∀ n : Nat, critT a b R (sigmaRamp s0 d (n + 1))
        < critT a b R (sigmaRamp s0 d n))
      ∧ (∀ n : Nat, critV b (sigmaRamp s0 d n)
          < critV b (sigmaRamp s0 d (n + 1)))
      ∧ (∃ n : Nat, critSigma a b R T < sigmaRamp s0 d n)
      ∧ (∀ m n : Nat, m ≤ n →
          critSigma a b R T < sigmaRamp s0 d m →
          critSigma a b R T < sigmaRamp s0 d n
            ∧ critT a b R (sigmaRamp s0 d n) < T)
      ∧ (∀ n : Nat, sigmaRamp s0 d n < critSigma a b R T →
          T < critT a b R (sigmaRamp s0 d n)) := width_ramp_evolution

public theorem temperature_and_spinodal_evolution_challenge :
    ∀ {a b R sigma T0 d Tr0 Vr : Rat} (_ha : 0 < a) (_hb : 0 < b)
    (_hR : 0 < R) (_hs : 0 ≤ sigma) (_hd : 0 < d)
    (_hVr : 1 / 3 < Vr) ,
    (∃ n : Nat, critT a b R sigma < tempRamp T0 d n)
      ∧ (∀ m n : Nat, m ≤ n →
          critT a b R sigma < tempRamp T0 d m →
          critT a b R sigma < tempRamp T0 d n)
      ∧ (∀ n : Nat, margin a b R (tempRamp T0 d (n + 1)) sigma
          = margin a b R (tempRamp T0 d n) sigma - d)
      ∧ (∃ n : Nat, spinBound Vr < tempRamp Tr0 d n)
      ∧ (∀ n : Nat, spinBound Vr ≤ tempRamp Tr0 d n →
          redSlope (tempRamp Tr0 d n) Vr ≤ 0)
      ∧ (∀ n : Nat, tempRamp Tr0 d n < spinBound Vr →
          0 < redSlope (tempRamp Tr0 d n) Vr) := temperature_and_spinodal_evolution

public theorem accumulation_exact_challenge :
    ∀ {s0 d x : Rat} (_hs0 : 0 ≤ s0)
    (_hd : 0 < d) ,
    accumSigma s0 d 0 = 0
      ∧ (∀ n : Nat, accumSigma s0 d (n + 1)
          = accumSigma s0 d n + sigmaRamp s0 d n)
      ∧ (∀ n : Nat, accumSigma s0 d n
          = n * s0 + d * n * (n - 1) / 2)
      ∧ (∃ n : Nat, x < accumSigma s0 d n)
      ∧ (∃ n : Nat, x < sigmaRamp s0 d n)
      ∧ (∀ m n : Nat, m ≤ n →
          sigmaRamp s0 d m ≤ sigmaRamp s0 d n) := accumulation_exact

public theorem tolerance_attainment_challenge :
    ∀ {a b R eps x : Rat} (_ha : 0 < a)
    (_hb : 0 < b) (_hR : 0 < R) (_heps : 0 < eps) ,
    (∃ sigma : Rat, 0 ≤ sigma ∧ critT a b R sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ critP a b sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ x < critV b sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
          ∧ sharpT a b R - eps < critT a b R sigma) := tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {a b R : Rat} (_ha : 0 < a)
    (_hb : 0 < b) (_hR : 0 < R) ,
    (∀ sigma : Rat, 0 ≤ sigma → 0 < critT a b R sigma)
      ∧ (∀ sigma : Rat, 0 ≤ sigma → 0 < critP a b sigma)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          (critT a b R sigma = sharpT a b R ↔ sigma = 0))
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          (critP a b sigma = sharpP a b ↔ sigma = 0))
      ∧ (∀ sigma : Rat, (critV b sigma = sharpV b ↔ sigma = 0))
      ∧ (∀ sigma : Rat, 0 < sigma →
          critT a b R sigma < sharpT a b R
            ∧ critP a b sigma < sharpP a b
            ∧ sharpV b < critV b sigma) := finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {a b R T V v t p : Rat} (_ha : 0 < a)
    (_hb : 0 < b) (_hR : 0 < R) (_hT : 0 < T) (_hV : b < V)
    (_hv : 3 * b ≤ v) (_ht : 0 < t) (_htle : t ≤ sharpT a b R)
    (_hp : pressure a b R T V 0 ≤ p) ,
    (∃ sigma : Rat, 0 ≤ sigma ∧ critV b sigma = v
        ∧ ∀ s2 : Rat, 0 ≤ s2 → critV b s2 = v → s2 = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ critT a b R sigma = t
          ∧ ∀ s2 : Rat, 0 ≤ s2 → critT a b R s2 = t
            → s2 = sigma)
      ∧ (∃ sigma : Rat, 0 ≤ sigma ∧ b + sigma < V
          ∧ pressure a b R T V sigma = p
          ∧ ∀ s2 : Rat, b + s2 < V →
              pressure a b R T V s2 = p → s2 = sigma) := driven_attainment

public theorem width_regimes_challenge :
    ∀ {a b R T : Rat} (_ha : 0 < a) (_hb : 0 < b)
    (_hR : 0 < R) (_hT : 0 < T) ,
    critV b 0 = sharpV b
      ∧ critP a b 0 = sharpP a b
      ∧ critT a b R 0 = sharpT a b R
      ∧ critV b b = 6 * b
      ∧ critP a b b = sharpP a b / 4
      ∧ critT a b R b = sharpT a b R / 2
      ∧ critV b (2 * b) = 9 * b
      ∧ critP a b (2 * b) = sharpP a b / 9
      ∧ critT a b R (2 * b) = sharpT a b R / 3
      ∧ margin a b R T (critSigma a b R T) = 0
      ∧ T = critT a b R (critSigma a b R T) := width_regimes

public theorem scaling_regimes_challenge :
    ∀ {a b R T V sigma k v t : Rat}
    (_hk : 0 < k) ,
    critV (k * b) (k * sigma) = k * critV b sigma
      ∧ critT (k ^ 2 * a) (k * b) R (k * sigma)
          = k * critT a b R sigma
      ∧ critP (k ^ 2 * a) (k * b) (k * sigma)
          = critP a b sigma
      ∧ pressure (k ^ 2 * a) (k * b) R (k * T) (k * V)
            (k * sigma)
          = pressure a b R T V sigma
      ∧ recSigmaV (k * b) (k * v) = k * recSigmaV b v
      ∧ recSigmaT (k ^ 2 * a) (k * b) R (k * t)
          = k * recSigmaT a b R t := scaling_regimes

public theorem degeneracy_obstruction_challenge :
    (¬ ∃ f : Rat → Rat, ∀ b sigma : Rat,
        f (critV b sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ a b R sigma : Rat, 0 < a → 0 < b → 0 < R →
            0 ≤ sigma → f (critT a b R sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat,
          ∀ a b sigma : Rat, 0 < a → 0 < b → 0 ≤ sigma →
            f (critP a b sigma) = sigma) := degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {a b R a2 b2 R2 t v p lo1 hi1 lo2 hi2 : Rat} (_ha : 0 < a)
    (_hb : 0 < b) (_hR : 0 < R) (_ha2 : 0 < a2) (_hb2 : 0 < b2)
    (_hR2 : 0 < R2) (_hlo1 : 0 < lo1) (_hlo2 : 0 < lo2) ,
    (sharpT a b R < t →
        ∀ sigma : Rat, 0 ≤ sigma → critT a b R sigma ≠ t)
      ∧ (v < 3 * b →
          ∀ sigma : Rat, 0 ≤ sigma → critV b sigma ≠ v)
      ∧ (sharpP a b < p →
          ∀ sigma : Rat, 0 ≤ sigma → critP a b sigma ≠ p)
      ∧ (∀ sigma : Rat, 0 ≤ sigma →
          critP a b sigma * critV b sigma
            / (R * critT a b R sigma) = 3 / 8)
      ∧ (recSigmaT a b R lo1 < loBoundT a2 b2 R2 hi2 →
          ∀ sigma : Rat, 0 ≤ sigma →
            ¬ (lo1 ≤ critT a b R sigma
              ∧ critT a b R sigma ≤ hi1
              ∧ lo2 ≤ critT a2 b2 R2 sigma
              ∧ critT a2 b2 R2 sigma ≤ hi2))
      ∧ (∀ t1 t2 sigma : Rat, 0 ≤ sigma →
          critT a b R sigma = t1 →
          critT a2 b2 R2 sigma = t2 →
          recSigmaT a b R t1 = recSigmaT a2 b2 R2 t2) := falsification_kill_criteria

public theorem capstone_van_der_waals_critical_interface_challenge :
    ∀ {a b R T V sigma : Rat} (_ha : 0 < a) (_hb : 0 < b)
    (_hR : 0 < R) (_hT : 0 < T) (_hs : 0 ≤ sigma)
    (_hV : b + sigma < V) (_hsharp : T < sharpT a b R) ,
    0 < critSigma a b R T
      ∧ critP a b sigma * critV b sigma
          / (R * critT a b R sigma) = 3 / 8
      ∧ redP a b R T V sigma
          = redLaw (redT a b R T sigma) (redV b V sigma)
      ∧ recSigmaV b (critV b sigma) = sigma
      ∧ recSigmaT a b R (critT a b R sigma) = sigma
      ∧ (T < critT a b R sigma ↔ sigma < critSigma a b R T)
      ∧ (critT a b R sigma < T ↔ critSigma a b R T < sigma)
      ∧ spinBound 1 = 1
      ∧ (¬ ∃ f : Rat → Rat, ∀ b sigma : Rat,
          f (critV b sigma) = sigma) := capstone_van_der_waals_critical_interface

public theorem positive_isotherm_slope_iff_challenge :
    ∀ {a b R T sigma : Rat} (_ha : 0 < a) (_hb : 0 < b) (_hR : 0 < R)
    (_hT : 0 < T) (_hs : 0 ≤ sigma),
    (∃ volume : Rat, 1 / 3 < volume ∧ 0 < redSlope (redT a b R T sigma) volume) ↔
      sigma < critSigma a b R T := positive_isotherm_slope_iff

public theorem common_width_exists_iff_challenge :
    ∀ {a b R a2 b2 R2 lo1 hi1 lo2 hi2 : Rat}
    (_ha : 0 < a) (_hb : 0 < b) (_hR : 0 < R) (_ha2 : 0 < a2)
    (_hb2 : 0 < b2) (_hR2 : 0 < R2)
    (_hlo1 : 0 < lo1) (_hhi1 : 0 < hi1) (_hlo2 : 0 < lo2) (_hhi2 : 0 < hi2),
    (∃ sigma : Rat, 0 ≤ sigma ∧ lo1 ≤ critT a b R sigma ∧ critT a b R sigma ≤ hi1 ∧
      lo2 ≤ critT a2 b2 R2 sigma ∧ critT a2 b2 R2 sigma ≤ hi2) ↔
    max (loBoundT a b R hi1) (loBoundT a2 b2 R2 hi2) ≤
      min (recSigmaT a b R lo1) (recSigmaT a2 b2 R2 lo2) := common_width_exists_iff

public theorem critical_pressure_attained_iff_challenge :
    ∀ {a b target : Rat} (_ha : 0 < a) (_hb : 0 < b) (_htarget : 0 < target),
    (∃ sigma : Rat, 0 ≤ sigma ∧ critP a b sigma = target) ↔
      ∃ excludedVolume : Rat, b ≤ excludedVolume ∧
        excludedVolume ^ 2 = a / (27 * target) := critical_pressure_attained_iff
