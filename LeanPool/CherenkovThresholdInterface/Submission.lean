/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.CherenkovThresholdInterface.Attainment
public import LeanPool.CherenkovThresholdInterface.Basic
public import LeanPool.CherenkovThresholdInterface.Evolution
public import LeanPool.CherenkovThresholdInterface.Falsification
public import LeanPool.CherenkovThresholdInterface.Interval
public import LeanPool.CherenkovThresholdInterface.LayerBalance
public import LeanPool.CherenkovThresholdInterface.Regimes

/-! # Cherenkov threshold interface exercises -/

open LeanPool.CherenkovThresholdInterface
open scoped BigOperators

challenge_pair

public theorem profile_exact_challenge :
    ∀ {H sigma e beta : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta)
      (_hb1 : beta < 1),
    0 < soft H sigma
    ∧ soft H sigma < 1
    ∧ 0 < hesitance H sigma
    ∧ hesitance H sigma < 1
    ∧ soft H sigma + hesitance H sigma = 1
    ∧ 0 < excess H sigma e
    ∧ excess H sigma e < e
    ∧ 1 < refIndex H sigma e
    ∧ refIndex H sigma e < sharpIndex e
    ∧ 0 < thresh H sigma e
    ∧ thresh H sigma e < 1
    ∧ sharpThresh e < thresh H sigma e
    ∧ 0 < load H sigma e beta
    ∧ beta < load H sigma e beta
    ∧ load H sigma e beta < sharpLoad e beta
    ∧ load H sigma e beta < refIndex H sigma e
    ∧ 0 < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < 1
    ∧ yieldF H sigma e beta < sharpYield e beta
    ∧ margin H sigma e beta < sharpMargin e beta :=
  profile_exact

public theorem threshold_regime_exact_challenge :
    ∀ {H sigma e beta : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta)
      (_hb1 : beta < 1),
    (1 < load H sigma e beta ↔ thresh H sigma e < beta)
    ∧ (load H sigma e beta = 1 ↔ beta = thresh H sigma e)
    ∧ (load H sigma e beta < 1 ↔ beta < thresh H sigma e)
    ∧ (0 < margin H sigma e beta ↔ 1 < load H sigma e beta)
    ∧ (0 < yieldF H sigma e beta ↔ 1 < load H sigma e beta)
    ∧ (coneSq H sigma e beta < 1 ↔ 1 < load H sigma e beta)
    ∧ (sigma < critWidth H e beta ↔ 1 < load H sigma e beta)
    ∧ (sigma = critWidth H e beta ↔ load H sigma e beta = 1)
    ∧ (critWidth H e beta < sigma ↔ load H sigma e beta < 1)
    ∧ (0 < critWidth H e beta ↔ 1 < sharpLoad e beta)
    ∧ (critWidth H e beta = 0 ↔ sharpLoad e beta = 1)
    ∧ (critWidth H e beta < 0 ↔ sharpLoad e beta < 1) :=
  threshold_regime_exact

public theorem width_elimination_exact_challenge :
    ∀ {H sigma e beta : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta),
    refIndex H sigma e = 1 + excess H sigma e
    ∧ thresh H sigma e = (H + sigma) / (H + sigma + e * H)
    ∧ load H sigma e beta = beta * (H + sigma + e * H) / (H + sigma)
    ∧ excess H sigma e = e * H / (H + sigma)
    ∧ coneSq H sigma e beta + yieldF H sigma e beta = 1
    ∧ coneSq H sigma e beta * (load H sigma e beta * load H sigma e
      beta) = 1
    ∧ yieldF H sigma e beta = margin H sigma e beta * (load H sigma e
      beta + 1) / (load H sigma e beta * load H sigma e beta)
    ∧ load H sigma e beta * thresh H sigma e = beta
    ∧ excess H sigma e = (1 - thresh H sigma e) / thresh H sigma e
    ∧ refIndex H sigma e = 1 / thresh H sigma e
    ∧ soft H sigma = excess H sigma e / e
    ∧ sigma = H * hesitance H sigma / soft H sigma
    ∧ margin H sigma e beta = (beta * (H + sigma + e * H) - (H + sigma))
      / (H + sigma)
    ∧ coneSq H sigma e beta = thresh H sigma e * thresh H sigma e /
      (beta * beta) :=
  width_elimination_exact

public theorem cone_yield_exact_challenge :
    ∀ {H sigma e beta : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta),
    coneSq H sigma e beta + yieldF H sigma e beta = 1
    ∧ 0 < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < 1
    ∧ (0 < yieldF H sigma e beta ↔ 1 < load H sigma e beta)
    ∧ (yieldF H sigma e beta = 0 ↔ load H sigma e beta = 1)
    ∧ (yieldF H sigma e beta < 0 ↔ load H sigma e beta < 1)
    ∧ (coneSq H sigma e beta < 1 ↔ 1 < load H sigma e beta)
    ∧ (coneSq H sigma e beta = 1 ↔ load H sigma e beta = 1)
    ∧ (1 < coneSq H sigma e beta ↔ load H sigma e beta < 1)
    ∧ sharpConeSq e beta < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < sharpYield e beta
    ∧ yieldF H sigma e beta = (load H sigma e beta * load H sigma e beta
      - 1) / (load H sigma e beta * load H sigma e beta)
    ∧ sharpConeSq e beta + sharpYield e beta = 1
    ∧ 0 ≤ emittedYield H sigma e beta
    ∧ (load H sigma e beta ≤ 1 →
      emittedYield H sigma e beta = 0 ∧ emittedConeSq H sigma e beta = none)
    ∧ (1 < load H sigma e beta → emittedYield H sigma e beta = yieldF H sigma e beta ∧
      emittedConeSq H sigma e beta = some (coneSq H sigma e beta)) :=
  cone_yield_exact

public theorem cross_readout_consistency_challenge :
    ∀ {H sigma e beta : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta),
    recWidth H e (thresh H sigma e) = sigma
    ∧ recWidthLoad H e beta (load H sigma e beta) = sigma
    ∧ recWidth H e (thresh H sigma e) = recWidthLoad H e beta (load H
      sigma e beta)
    ∧ thresh H sigma e = beta / load H sigma e beta
    ∧ load H sigma e beta = beta / thresh H sigma e
    ∧ excess H sigma e = load H sigma e beta / beta - 1
    ∧ coneSq H sigma e beta = thresh H sigma e * thresh H sigma e /
      (beta * beta)
    ∧ thresh H (recWidth H e (thresh H sigma e)) e = thresh H sigma e
    ∧ load H (recWidthLoad H e beta (load H sigma e beta)) e beta = load
      H sigma e beta :=
  cross_readout_consistency

public theorem width_identification_challenge :
    ∀ {H s1 s2 e beta : Rat} (_hH : 0 < H) (_hs1 : 0 < s1)
      (_hs2 : 0 < s2) (_he : 0 < e)
      (_hb : 0 < beta),
    (thresh H s1 e = thresh H s2 e → s1 = s2)
    ∧ (load H s1 e beta = load H s2 e beta → s1 = s2)
    ∧ (coneSq H s1 e beta = coneSq H s2 e beta → s1 = s2)
    ∧ (yieldF H s1 e beta = yieldF H s2 e beta → s1 = s2)
    ∧ (refIndex H s1 e = refIndex H s2 e → s1 = s2)
    ∧ (margin H s1 e beta = margin H s2 e beta → s1 = s2)
    ∧ (s1 < s2 → thresh H s1 e < thresh H s2 e)
    ∧ (s1 < s2 → load H s2 e beta < load H s1 e beta)
    ∧ (s1 < s2 → coneSq H s1 e beta < coneSq H s2 e beta)
    ∧ (s1 < s2 → yieldF H s2 e beta < yieldF H s1 e beta)
    ∧ (s1 < s2 → margin H s2 e beta < margin H s1 e beta)
    ∧ (0 < emittedYield H s1 e beta →
      emittedYield H s1 e beta = emittedYield H s2 e beta → s1 = s2) :=
  width_identification

public theorem monotonicity_exact_challenge :
    ∀ {H1 H2 sigma e beta : Rat} (_hH1 : 0 < H1) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta)
      (_h : H1 < H2),
    soft H1 sigma < soft H2 sigma
    ∧ hesitance H2 sigma < hesitance H1 sigma
    ∧ excess H1 sigma e < excess H2 sigma e
    ∧ refIndex H1 sigma e < refIndex H2 sigma e
    ∧ thresh H2 sigma e < thresh H1 sigma e
    ∧ load H1 sigma e beta < load H2 sigma e beta
    ∧ coneSq H2 sigma e beta < coneSq H1 sigma e beta
    ∧ yieldF H1 sigma e beta < yieldF H2 sigma e beta
    ∧ (∀ s1 s2 : Rat, 0 < s1 → s1 < s2 → thresh H1 s1 e < thresh H1 s2
      e)
    ∧ (∀ b1 b2 : Rat, 0 < b1 → b1 < b2 → yieldF H1 sigma e b1 < yieldF
      H1 sigma e b2)
    ∧ (∀ t1 t2 : Rat, t1 < t2 → t2 < 1 → recWidth H1 e t1 < recWidth H1
      e t2)
    ∧ (∀ e1 e2 : Rat, 0 < e1 → e1 < e2 → thresh H1 sigma e2 < thresh H1
      sigma e1) :=
  monotonicity_exact

public theorem interval_readout_bounds_challenge :
    ∀ {H sigma e t1 t2 : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hsharp : sharpThresh e ≤ t1)
      (_h1 : t1 ≤ thresh H sigma e) (_h2 : thresh H sigma e ≤ t2)
      (_ht2 : t2 < 1),
    recWidth H e t1 ≤ sigma
    ∧ sigma ≤ recWidth H e t2
    ∧ recWidth H e t2 - recWidth H e t1 = H * e * (t2 - t1) / ((1 - t1)
      * (1 - t2))
    ∧ (∃ s : Rat, 0 ≤ s
    ∧ thresh H s e = t1
    ∧ recWidth H e t1 = s)
    ∧ (∃ s : Rat, 0 ≤ s
    ∧ thresh H s e = t2
    ∧ recWidth H e t2 = s) :=
  interval_readout_bounds

public theorem interval_width_bounds_challenge :
    ∀ {H s1 s2 e beta : Rat} (_hH : 0 < H) (_hs1 : 0 < s1)
      (_he : 0 < e) (_hb : 0 < beta),
    (∀ sigma : Rat, s1 ≤ sigma → sigma ≤ s2 → thresh H s1 e ≤ thresh H
      sigma e
    ∧ thresh H sigma e ≤ thresh H s2 e
    ∧ load H s2 e beta ≤ load H sigma e beta
    ∧ load H sigma e beta ≤ load H s1 e beta
    ∧ coneSq H s1 e beta ≤ coneSq H sigma e beta
    ∧ coneSq H sigma e beta ≤ coneSq H s2 e beta
    ∧ yieldF H s2 e beta ≤ yieldF H sigma e beta
    ∧ yieldF H sigma e beta ≤ yieldF H s1 e beta
    ∧ margin H s2 e beta ≤ margin H sigma e beta
    ∧ margin H sigma e beta ≤ margin H s1 e beta
    ∧ refIndex H s2 e ≤ refIndex H sigma e
    ∧ refIndex H sigma e ≤ refIndex H s1 e) :=
  interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {H1 H2 sigma e1 e2 t1 t2 u1 u2 : Rat} (_hH1 : 0 < H1) (_hH2 : 0 < H2)
      (_hs : 0 < sigma) (_he1 : 0 < e1)
      (_he2 : 0 < e2) (_h1 : t1 ≤ thresh H1 sigma e1)
      (_h2 : thresh H1 sigma e1 ≤ t2) (_ht2 : t2 < 1)
      (_h3 : u1 ≤ thresh H2 sigma e2) (_h4 : thresh H2 sigma e2 ≤ u2)
      (_hu2 : u2 < 1),
    recWidth H1 e1 t1 ≤ sigma
    ∧ sigma ≤ recWidth H1 e1 t2
    ∧ recWidth H2 e2 u1 ≤ sigma
    ∧ sigma ≤ recWidth H2 e2 u2
    ∧ ¬ (recWidth H1 e1 t2 < recWidth H2 e2 u1)
    ∧ ¬ (recWidth H2 e2 u2 < recWidth H1 e1 t1) :=
  interval_common_width

public theorem ramp_evolution_challenge :
    ∀ {H sigma e beta b0 s0 d : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta)
      (_hb1 : beta < 1) (_hb0 : 0 < b0)
      (_hb01 : b0 < 1) (_hs0 : 0 < s0)
      (_hd : 0 < d),
    (∃ N : Nat, ∀ n : Nat, N ≤ n → thresh H sigma e < betaRamp b0 n
    ∧ betaRamp b0 n < 1
    ∧ 1 < load H sigma e (betaRamp b0 n)
    ∧ 0 < emittedYield H sigma e (betaRamp b0 n)
    ∧ emittedConeSq H sigma e (betaRamp b0 n) = some (coneSq H sigma e (betaRamp b0 n)))
    ∧ (∃ N : Nat, ∀ n : Nat, N ≤ n → critWidth H e beta < widthRamp s0 d
      n
    ∧ load H (widthRamp s0 d n) e beta < 1
    ∧ yieldF H (widthRamp s0 d n) e beta < 0
    ∧ margin H (widthRamp s0 d n) e beta < 0
    ∧ emittedYield H (widthRamp s0 d n) e beta = 0
    ∧ emittedConeSq H (widthRamp s0 d n) e beta = none
    ∧ accumEmittedWidth H e beta s0 d n = accumEmittedWidth H e beta s0 d N)
    ∧ (∀ n : Nat, betaRamp b0 n < betaRamp b0 (n + 1))
    ∧ (∀ n : Nat, widthRamp s0 d n < widthRamp s0 d (n + 1))
    ∧ (∀ n : Nat, betaRamp b0 (n + 1) - betaRamp b0 n = (1 - b0) / (((n
      : Rat) + 1) * ((n : Rat) + 2)))
    ∧ (∀ n : Nat, widthRamp s0 d (n + 1) - widthRamp s0 d n = d) :=
  ramp_evolution

public theorem accumulation_exact_challenge :
    ∀ {H sigma e beta b0 d : Rat} {n : Nat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta),
    accumLoadLin H sigma e b0 d n = refIndex H sigma e * ((n : Rat) * b0
      + d * ((n : Rat) * ((n : Rat) - 1) / 2))
    ∧ accumMarginLin H sigma e b0 d n = refIndex H sigma e * ((n : Rat)
      * b0 + d * ((n : Rat) * ((n : Rat) - 1) / 2)) - n
    ∧ accumYieldConst H sigma e beta n = n * yieldF H sigma e beta
    ∧ accumMarginConst H sigma e beta n = n * margin H sigma e beta
    ∧ accumMarginLin H sigma e b0 d n = accumLoadLin H sigma e b0 d n -
      n
    ∧ accumYieldConst H sigma e beta (n + 1) - accumYieldConst H sigma e
      beta n = yieldF H sigma e beta
    ∧ accumMarginLin H sigma e b0 d (n + 1) - accumMarginLin H sigma e
      b0 d n = margin H sigma e (betaLinRamp b0 d n)
    ∧ 0 < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < 1
    ∧ accumEmittedConst H sigma e beta n = n * emittedYield H sigma e beta
    ∧ (load H sigma e beta ≤ 1 → accumEmittedConst H sigma e beta n = 0) :=
  accumulation_exact

public theorem tolerance_attainment_challenge :
    ∀ {H e beta eps : Rat} (_hH : 0 < H) (_he : 0 < e)
      (_hb : 0 < beta) (_hb1 : beta < 1)
      (_heps : 0 < eps),
    (∃ sigma : Rat, 0 < sigma
    ∧ excess H sigma e < eps)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ 1 - eps < thresh H sigma e
    ∧ thresh H sigma e < 1)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ load H sigma e beta - beta < eps
    ∧ beta < load H sigma e beta)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ sharpThresh e < thresh H sigma e
    ∧ thresh H sigma e < sharpThresh e + eps)
    ∧ (∃ N : Nat, ∀ n : Nat, N ≤ n → 1 - betaRamp beta n < eps) :=
  tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {H sigma e beta : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta)
      (_hb1 : beta < 1),
    thresh H sigma e ≠ 1
    ∧ thresh H sigma e ≠ sharpThresh e
    ∧ load H sigma e beta ≠ beta
    ∧ yieldF H sigma e beta ≠ sharpYield e beta
    ∧ coneSq H sigma e beta ≠ 0
    ∧ excess H sigma e ≠ 0
    ∧ soft H sigma ≠ 1
    ∧ (∀ n : Nat, betaRamp beta n ≠ 1)
    ∧ (margin H sigma e beta = 0 ↔ sigma = critWidth H e beta)
    ∧ yieldF H sigma e beta < 1
    ∧ sharpThresh e < thresh H sigma e :=
  finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {H e beta t L m x : Rat} (_hH : 0 < H) (_he : 0 < e)
      (_hb : 0 < beta) (_ht1 : sharpThresh e < t)
      (_ht2 : t < 1) (_hL1 : beta < L)
      (_hL2 : L < sharpLoad e beta) (_hm1 : beta - 1 < m)
      (_hm2 : m < sharpMargin e beta) (_hx1 : 0 < x)
      (_hx2 : x < e),
    (∃ sigma : Rat, 0 < sigma
    ∧ thresh H sigma e = t
    ∧ ∀ s : Rat, 0 < s → thresh H s e = t → s = sigma)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ load H sigma e beta = L
    ∧ ∀ s : Rat, 0 < s → load H s e beta = L → s = sigma)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ margin H sigma e beta = m
    ∧ ∀ s : Rat, 0 < s → margin H s e beta = m → s = sigma)
    ∧ (∃ sigma : Rat, 0 < sigma
    ∧ excess H sigma e = x
    ∧ ∀ s : Rat, 0 < s → excess H s e = x → s = sigma) :=
  driven_attainment

public theorem width_regimes_challenge :
    ∀ {H e beta : Rat} (_hH : 0 < H) (_he : 0 < e) (_hb1 : beta < 1)
      (_hsharp : 1 < sharpLoad e beta),
    soft H 0 = 1
    ∧ hesitance H 0 = 0
    ∧ excess H 0 e = e
    ∧ thresh H 0 e = sharpThresh e
    ∧ load H 0 e beta = sharpLoad e beta
    ∧ yieldF H 0 e beta = sharpYield e beta
    ∧ soft H H = 1 / 2
    ∧ excess H H e = e / 2
    ∧ thresh H H e = 2 / (2 + e)
    ∧ load H H e beta = beta * (1 + e / 2)
    ∧ soft H (2 * H) = 1 / 3
    ∧ excess H (2 * H) e = e / 3
    ∧ thresh H (2 * H) e = 3 / (3 + e)
    ∧ load H (critWidth H e beta) e beta = 1
    ∧ thresh H (critWidth H e beta) e = beta
    ∧ coneSq H (critWidth H e beta) e beta = 1
    ∧ yieldF H (critWidth H e beta) e beta = 0
    ∧ margin H (critWidth H e beta) e beta = 0 :=
  width_regimes

public theorem scaling_regimes_challenge :
    ∀ {k H sigma e beta t L : Rat} (_hk : 0 < k) (_hH : 0 < H)
      (_hs : 0 < sigma) (_he : 0 < e)
      (_hb : 0 < beta),
    soft (k * H) (k * sigma) = soft H sigma
    ∧ hesitance (k * H) (k * sigma) = hesitance H sigma
    ∧ excess (k * H) (k * sigma) e = excess H sigma e
    ∧ refIndex (k * H) (k * sigma) e = refIndex H sigma e
    ∧ thresh (k * H) (k * sigma) e = thresh H sigma e
    ∧ load (k * H) (k * sigma) e beta = load H sigma e beta
    ∧ coneSq (k * H) (k * sigma) e beta = coneSq H sigma e beta
    ∧ yieldF (k * H) (k * sigma) e beta = yieldF H sigma e beta
    ∧ margin (k * H) (k * sigma) e beta = margin H sigma e beta
    ∧ critWidth (k * H) e beta = k * critWidth H e beta
    ∧ recWidth (k * H) e t = k * recWidth H e t
    ∧ recWidthLoad (k * H) e beta L = k * recWidthLoad H e beta L
    ∧ 0 < thresh (k * H) (k * sigma) e
    ∧ thresh (k * H) (k * sigma) e < 1
    ∧ 0 < load (k * H) (k * sigma) e beta :=
  scaling_regimes

public theorem degeneracy_obstruction_challenge :
    ∀ {H sigma e beta : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta),
    (¬ ∃ f : Rat -> Rat, ∀ H' s' : Rat, 0 < H' → 0 < s' → f (thresh H'
      s' e) = s')
    ∧ (¬ ∃ f : Rat -> Rat, ∀ H' s' : Rat, 0 < H' → 0 < s' → f (load H'
      s' e beta) = s')
    ∧ (¬ ∃ f : Rat -> Rat, ∀ H' s' : Rat, 0 < H' → 0 < s' → f (coneSq H'
      s' e beta) = s')
    ∧ (¬ ∃ f : Rat -> Rat, ∀ H' s' : Rat, 0 < H' → 0 < s' → f (yieldF H'
      s' e beta) = s')
    ∧ thresh (2 * H) (2 * sigma) e = thresh H sigma e
    ∧ load (2 * H) (2 * sigma) e beta = load H sigma e beta
    ∧ coneSq (2 * H) (2 * sigma) e beta = coneSq H sigma e beta
    ∧ yieldF (2 * H) (2 * sigma) e beta = yieldF H sigma e beta
    ∧ 0 < thresh H sigma e
    ∧ 0 < load H sigma e beta :=
  degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {H sigma e beta : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta),
    (∀ c y : Rat, c + y ≠ 1 → ¬ ∃ H' s' e' b' : Rat, 0 < H'
    ∧ 0 < s'
    ∧ 0 < e'
    ∧ 0 < b'
    ∧ coneSq H' s' e' b' = c
    ∧ yieldF H' s' e' b' = y)
    ∧ (∀ L y : Rat, L ≤ 1 → 0 < y → ¬ ∃ H' s' e' b' : Rat, 0 < H'
    ∧ 0 < s'
    ∧ 0 < e'
    ∧ 0 < b'
    ∧ load H' s' e' b' = L
    ∧ yieldF H' s' e' b' = y)
    ∧ (∀ t : Rat, 1 ≤ t → ¬ ∃ H' s' e' : Rat, 0 < H'
    ∧ 0 < s'
    ∧ 0 < e'
    ∧ thresh H' s' e' = t)
    ∧ (∀ t : Rat, t ≤ sharpThresh e → ¬ ∃ s' : Rat, 0 < s'
    ∧ thresh H s' e = t)
    ∧ (∀ t : Rat, recWidth H e t ≠ sigma → thresh H sigma e ≠ t)
    ∧ (∀ L : Rat, recWidthLoad H e beta L ≠ sigma → load H sigma e beta
      ≠ L)
    ∧ (load H sigma e beta ≤ 1 → yieldF H sigma e beta ≤ 0)
    ∧ (beta ≤ thresh H sigma e → load H sigma e beta ≤ 1) :=
  falsification_kill_criteria

public theorem capstone_cherenkov_threshold_interface_challenge :
    ∀ {H sigma e beta : Rat} (_hH : 0 < H) (_hs : 0 < sigma)
      (_he : 0 < e) (_hb : 0 < beta)
      (_hb1 : beta < 1),
    0 < soft H sigma
    ∧ soft H sigma < 1
    ∧ soft H sigma + hesitance H sigma = 1
    ∧ 0 < excess H sigma e
    ∧ excess H sigma e < e
    ∧ sharpThresh e < thresh H sigma e
    ∧ thresh H sigma e < 1
    ∧ beta < load H sigma e beta
    ∧ load H sigma e beta < sharpLoad e beta
    ∧ sharpConeSq e beta < coneSq H sigma e beta
    ∧ yieldF H sigma e beta < sharpYield e beta
    ∧ coneSq H sigma e beta + yieldF H sigma e beta = 1
    ∧ (sigma < critWidth H e beta ↔ 1 < load H sigma e beta)
    ∧ (critWidth H e beta < sigma ↔ load H sigma e beta < 1)
    ∧ (critWidth H e beta < sigma → 1 < sharpLoad e beta → yieldF H
      sigma e beta < 0
    ∧ 0 < sharpYield e beta
    ∧ emittedYield H sigma e beta = 0
    ∧ emittedConeSq H sigma e beta = none
    ∧ 0 < emittedYield H 0 e beta)
    ∧ recWidth H e (thresh H sigma e) = sigma
    ∧ recWidthLoad H e beta (load H sigma e beta) = sigma
    ∧ (0 < yieldF H sigma e beta ↔ 1 < load H sigma e beta)
    ∧ margin H sigma e beta < sharpMargin e beta
    ∧ (load H sigma e beta ≤ 1 →
      emittedYield H sigma e beta = 0 ∧ emittedConeSq H sigma e beta = none)
    ∧ (1 < load H sigma e beta →
      emittedYield H sigma e beta = yieldF H sigma e beta ∧
      emittedConeSq H sigma e beta = some (coneSq H sigma e beta)) :=
  capstone_cherenkov_threshold_interface

public theorem layer_balance_zero_challenge :
    ∀ {ι : Type _} {layers : Finset ι} {width : ι → Rat}
      {H e indexExcess : Rat} (_hH : 0 < H) (_hwidth : ∀ i ∈ layers, 0 ≤ width i),
    layerBalance layers width (fun _ => 0) H e indexExcess ↔
      indexExcess = excess H (∑ i ∈ layers, width i) e :=
  LeanPool.CherenkovThresholdInterface.layer_balance_zero

public theorem layer_excess_range_challenge :
    ∀ {ι : Type _} (layers : Finset ι) (width budget : ι → Rat)
      {H e indexExcess : Rat} (_hH : 0 < H)
      (_hwidth : ∀ i ∈ layers, 0 ≤ width i) (_hbudget : ∀ i ∈ layers, 0 ≤ budget i),
    (∃ r : ι → Rat, (∀ i ∈ layers, -budget i ≤ r i ∧ r i ≤ budget i) ∧
      layerBalance layers width r H e indexExcess) ↔
    (H * e - ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i) ≤ indexExcess ∧
      indexExcess ≤ (H * e + ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i) :=
  LeanPool.CherenkovThresholdInterface.layer_excess_range

public theorem layer_threshold_range_challenge :
    ∀ {ι : Type _} (layers : Finset ι) (width budget : ι → Rat)
      {H e t : Rat} (_hH : 0 < H)
      (_hwidth : ∀ i ∈ layers, 0 ≤ width i) (_hbudget : ∀ i ∈ layers, 0 ≤ budget i)
      (_total_budget : (∑ i ∈ layers, budget i) ≤ H * e),
    (∃ x : Rat, 0 ≤ x ∧ t = 1 / (1 + x) ∧
      ∃ r : ι → Rat, (∀ i ∈ layers, -budget i ≤ r i ∧ r i ≤ budget i) ∧
        layerBalance layers width r H e x) ↔
    1 / (1 + (H * e + ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i)) ≤ t ∧
      t ≤ 1 / (1 + (H * e - ∑ i ∈ layers, budget i) / (H + ∑ i ∈ layers, width i)) :=
  LeanPool.CherenkovThresholdInterface.layer_threshold_range
