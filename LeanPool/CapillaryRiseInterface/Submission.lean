/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.CapillaryRiseInterface.Attainment
public import LeanPool.CapillaryRiseInterface.Basic
public import LeanPool.CapillaryRiseInterface.Evolution
public import LeanPool.CapillaryRiseInterface.Falsification
public import LeanPool.CapillaryRiseInterface.Interval
public import LeanPool.CapillaryRiseInterface.Regimes

/-! # Capillary column exercises -/

open LeanPool.CapillaryRiseInterface
open LeanPool.PreparedStability

challenge_pair

public theorem capillary_profile_exact_challenge :
    ∀ {A sigma D : Rat} (_hA : 0 < A) (_hs : 0 < sigma) (_hD : 0 < D)
    (_hlt : sigma < critWidth A D), 0 < eqHeight A sigma ∧ 0 < critWidth
    A D ∧ D < eqHeight A sigma ∧ 0 < heightMargin A sigma D ∧ sigma *
    eqHeight A sigma = A ∧ recoveredDrive sigma (eqHeight A sigma) = A ∧
    widthOf A (eqHeight A sigma) = sigma ∧ imbalance A sigma (eqHeight A
    sigma) = 0 :=
  capillary_profile_exact

public theorem derived_height_law_challenge :
    ∀ {A sigma h lam : Rat} (_hs : sigma ≠ 0), (sigma * h = A ↔ h =
    eqHeight A sigma) ∧ imbalance A sigma h = sigma * (eqHeight A sigma
    - h) ∧ columnStep A sigma lam (eqHeight A sigma) = eqHeight A sigma
    ∧ columnStep A sigma lam h - eqHeight A sigma = (1 - lam) * (h -
    eqHeight A sigma) ∧ imbalance A sigma (columnStep A sigma lam h) =
    (1 - lam) * imbalance A sigma h ∧ columnStep A sigma 1 h = eqHeight
    A sigma :=
  derived_height_law

public theorem threshold_regime_exact_challenge :
    ∀ {A sigma D : Rat} (_hA : 0 < A) (_hs : 0 < sigma) (_hD : 0 < D),
    (D < eqHeight A sigma ↔ sigma < critWidth A D) ∧ (eqHeight A sigma <
    D ↔ critWidth A D < sigma) ∧ (eqHeight A sigma = D ↔ sigma =
    critWidth A D) ∧ (0 < heightMargin A sigma D ↔ sigma < critWidth A
    D) ∧ (heightMargin A sigma D < 0 ↔ critWidth A D < sigma) ∧ eqHeight
    A (critWidth A D) = D :=
  threshold_regime_exact

public theorem width_flips_rise_challenge :
    ∀ {A D s1 s2 : Rat} (_hA : 0 < A) (_hD : 0 < D) (_h1 : 0 < s1)
    (_hlt1 : s1 < critWidth A D) (_hlt2 : critWidth A D < s2), D <
    eqHeight A s1 ∧ eqHeight A s2 < D ∧ 0 < heightMargin A s1 D ∧
    heightMargin A s2 D < 0 ∧ eqHeight A (critWidth A D) = D ∧
    heightMargin A (critWidth A D) D = 0 ∧ s1 * eqHeight A s1 = A ∧ s2 *
    eqHeight A s2 = A :=
  width_flips_rise

public theorem cross_readout_consistency_challenge :
    ∀ {A1 A2 sigma D : Rat} (_hA1 : 0 < A1) (_hA2 : 0 < A2) (_hs : 0 <
    sigma) (_hD : 0 < D) (_hlt : A1 < A2), eqHeight A1 sigma < eqHeight
    A2 sigma ∧ critWidth A1 D < critWidth A2 D ∧ sigma * eqHeight A1
    sigma = A1 ∧ sigma * eqHeight A2 sigma = A2 ∧ widthOf A1 (eqHeight
    A1 sigma) = sigma ∧ widthOf A2 (eqHeight A2 sigma) = sigma ∧
    recoveredDrive sigma (eqHeight A1 sigma) / A1 = 1 ∧ recoveredDrive
    sigma (eqHeight A2 sigma) / A2 = 1 :=
  cross_readout_consistency

public theorem width_identification_challenge :
    ∀ {A sigma h1 h2 D : Rat} (_hA : 0 < A) (_hs : 0 < sigma) (_hD : 0 <
    D) (_hh1 : h1 ≠ 0) (_hh2 : h2 ≠ 0), (recoveredDrive sigma h1 =
    recoveredDrive sigma h2 → h1 = h2) ∧ (widthOf A h1 = widthOf A h2 →
    h1 = h2) ∧ widthOf A (eqHeight A sigma) = sigma ∧ eqHeight A
    (widthOf A h1) = h1 ∧ (eqHeight A sigma = D ↔ sigma = critWidth A D)
    ∧ (sigma * h1 = A ↔ h1 = eqHeight A sigma) :=
  width_identification

public theorem interval_readout_bounds_challenge :
    ∀ {A lo hi h w : Rat} (_hA : 0 < A) (_hlo : 0 < lo) (_hlohi : lo ≤
    hi) (_h1 : lo ≤ h) (_h2 : h ≤ hi) (_hw1 : A / hi ≤ w) (_hw2 : w ≤ A
    / lo), (A / hi ≤ widthOf A h ∧ widthOf A h ≤ A / lo) ∧ (∃ h' : Rat,
    lo ≤ h' ∧ h' ≤ hi ∧ widthOf A h' = w) ∧ widthOf A hi = A / hi ∧
    widthOf A lo = A / lo :=
  interval_readout_bounds

public theorem interval_unbounded_width_challenge :
    ∀ {A lo hi w : Rat} (_hA : 0 < A) (_hlo : lo ≤ 0) (_hhi : 0 < hi)
    (_hw : A / hi ≤ w), ∃ h : Rat, lo ≤ h ∧ h ≤ hi ∧ 0 < h ∧
    widthOf A h = w :=
  interval_unbounded_width

public theorem interval_width_bounds_challenge :
    ∀ {A slo shi sigma D : Rat} (_hA : 0 < A) (_hslo : 0 < slo) (_h1 :
    slo ≤ sigma) (_h2 : sigma ≤ shi) (_hD : 0 < D), (A / shi ≤ eqHeight
    A sigma ∧ eqHeight A sigma ≤ A / slo) ∧ (A / shi - D ≤ heightMargin
    A sigma D ∧ heightMargin A sigma D ≤ A / slo - D) ∧ (shi < critWidth
    A D → D < eqHeight A sigma) ∧ (critWidth A D < slo → eqHeight A
    sigma < D) :=
  interval_width_bounds

public theorem interval_common_width_challenge :
    ∀ {A1 A2 lo1 hi1 lo2 hi2 s : Rat} (_hA1 : 0 < A1) (_hA2 : 0 < A2)
    (_hs : 0 < s) (_h1 : lo1 ≤ s) (_h2 : s ≤ hi1) (_h3 : lo2 ≤ s) (_h4 :
    s ≤ hi2), (lo1 ≤ hi2 ∧ lo2 ≤ hi1) ∧ eqHeight A1 s / eqHeight A2 s =
    A1 / A2 ∧ widthOf A1 (eqHeight A1 s) = s ∧ widthOf A2 (eqHeight A2
    s) = s ∧ (hi1 < lo2 → False) :=
  interval_common_width

public theorem column_evolution_challenge :
    ∀ {A sigma lam h0 : Rat} (_hs : sigma ≠ 0), (∀ n : Nat, columnAt A
    sigma lam h0 n - eqHeight A sigma = (1 - lam) ^ n * (h0 - eqHeight A
    sigma)) ∧ (∀ n : Nat, imbalance A sigma (columnAt A sigma lam h0 n)
    = (1 - lam) ^ n * imbalance A sigma h0) ∧ (∀ n : Nat, columnAt A
    sigma lam (eqHeight A sigma) n = eqHeight A sigma) ∧ (∀ n : Nat,
    columnAt A sigma 0 h0 n = h0) ∧ (∀ n : Nat, 1 ≤ n → columnAt A sigma
    1 h0 n = eqHeight A sigma) ∧ (∀ n : Nat, columnAt A sigma lam h0 n =
    (relaxIter lam n (h0, 2 * eqHeight A sigma - h0)).1) ∧ (∀ n : Nat,
    columnAt A sigma 2 h0 (n + 2) = columnAt A sigma 2 h0 n) ∧ columnAt A
    sigma 2 h0 1 = 2 * eqHeight A sigma - h0 :=
  column_evolution

public theorem direction_evolution_challenge :
    ∀ {A sigma lam h0 D s0 d : Rat} (_hs : 0 < sigma),
    (0 ≤ lam → lam ≤ 1 → ∀ n : Nat, h0 ≤ eqHeight A sigma →
      h0 ≤ columnAt A sigma lam h0 n ∧ columnAt A sigma lam h0 n ≤ eqHeight A sigma) ∧
    (0 ≤ lam → lam ≤ 1 → ∀ n : Nat, eqHeight A sigma ≤ h0 →
      eqHeight A sigma ≤ columnAt A sigma lam h0 n ∧ columnAt A sigma lam h0 n ≤ h0) ∧
    (0 < d → ∃ n : Nat, critWidth A D < rampWidth s0 d n) ∧
    (0 ≤ d → ∀ m n : Nat, m ≤ n → critWidth A D < rampWidth s0 d m →
      critWidth A D < rampWidth s0 d n) ∧
    (1 < lam → h0 < eqHeight A sigma → eqHeight A sigma < columnStep A sigma lam h0) ∧
    (lam < 0 → h0 < eqHeight A sigma → columnStep A sigma lam h0 < h0) ∧
    (0 < A → 0 < D → 0 < d → ∃ n : Nat, 0 < rampWidth s0 d n ∧
      critWidth A D < rampWidth s0 d n ∧ eqHeight A (rampWidth s0 d n) < D ∧
      ∀ m : Nat, n ≤ m → eqHeight A (rampWidth s0 d m) < D) :=
  direction_evolution

public theorem widening_column_eventual_retreat_challenge :
    ∀ {A s0 d lam h0 : Rat}
    (_hA : 0 < A) (_hs0 : 0 < s0) (_hd : 0 < d) (_hlam : 0 < lam) (_hle : lam ≤ 1)
    (_hh0 : 0 ≤ h0),
    (∀ n : Nat, eqHeight A (rampWidth s0 d n) ≤ rampColumnAt A s0 d lam h0 n →
      eqHeight A (rampWidth s0 d (n + 1)) < rampColumnAt A s0 d lam h0 (n + 1)) ∧
    ∃ n : Nat, ∀ k : Nat, n ≤ k →
      eqHeight A (rampWidth s0 d k) < rampColumnAt A s0 d lam h0 k ∧
        rampColumnAt A s0 d lam h0 (k + 1) < rampColumnAt A s0 d lam h0 k :=
  widening_column_eventual_retreat

public theorem accumulation_exact_challenge :
    ∀ {A sigma lam h0 : Rat} (_hs : sigma ≠ 0) (_hlam : lam ≠ 0), (∀ n :
    Nat, accHeight A sigma lam h0 n = n * eqHeight A sigma + (h0 -
    eqHeight A sigma) * (1 - (1 - lam) ^ n) / lam) ∧ (∀ n : Nat,
    accImbalance A sigma lam h0 n = imbalance A sigma h0 * (1 - (1 -
    lam) ^ n) / lam) ∧ (∀ n : Nat, accHeight A sigma lam h0 (n + 1) =
    accHeight A sigma lam h0 n + columnAt A sigma lam h0 n) ∧ (∀ n :
    Nat, accImbalance A sigma lam h0 (n + 1) = accImbalance A sigma lam
    h0 n + imbalance A sigma (columnAt A sigma lam h0 n)) ∧ (∀ n : Nat,
    geomSum (1 - lam) n = (1 - (1 - lam) ^ n) / lam) ∧ (∀ n : Nat,
    accHeight A sigma lam h0 n = n * eqHeight A sigma + (h0 - eqHeight A
    sigma) * geomSum (1 - lam) n) ∧ (∀ n : Nat, accImbalance A sigma lam
    h0 n = imbalance A sigma h0 * geomSum (1 - lam) n) :=
  accumulation_exact

public theorem tolerance_attainment_challenge :
    ∀ {A sigma h D B eps : Rat} (_hA : 0 < A) (_hs : sigma ≠ 0) (_heps :
    0 < eps), (∃ s : Rat, 0 < s ∧ B < eqHeight A s) ∧ (∃ s : Rat, 0 < s
    ∧ eqHeight A s < eps) ∧ (∃ s : Rat, 0 < s ∧ B < heightMargin A s D)
    ∧ (∃ lam : Rat, columnStep A sigma lam h = eqHeight A sigma) :=
  tolerance_attainment

public theorem finite_arrival_obstruction_challenge :
    ∀ {A sigma lam h0 : Rat} (_hs : sigma ≠ 0), (∀ n : Nat, 1 ≤ n →
    (columnAt A sigma lam h0 n = eqHeight A sigma ↔ lam = 1 ∨ h0 =
    eqHeight A sigma)) ∧ (lam ≠ 1 → h0 ≠ eqHeight A sigma → ∀ n : Nat, 1
    ≤ n → columnAt A sigma lam h0 n ≠ eqHeight A sigma) ∧ columnAt A
    sigma lam h0 0 = h0 :=
  finite_arrival_obstruction

public theorem driven_attainment_challenge :
    ∀ {A sigma D t m : Rat} (_hA : 0 < A) (_hs : sigma ≠ 0) (_ht : 0 <
    t) (_hm : 0 < D + m), (∃ s : Rat, (0 < s ∧ eqHeight A s = t) ∧ ∀ s'
    : Rat, 0 < s' → eqHeight A s' = t → s' = s) ∧ (∃ s : Rat, (0 < s ∧
    heightMargin A s D = m) ∧ ∀ s' : Rat, 0 < s' → heightMargin A s' D =
    m → s' = s) ∧ (∃ A' : Rat, eqHeight A' sigma = t) :=
  driven_attainment

public theorem admissible_regimes_challenge :
    ∀ {A sigma D h : Rat} (_hs : sigma ≠ 0),
    (0 < A → 0 < sigma → 0 < eqHeight A sigma) ∧
    (A = 0 → eqHeight A sigma = 0) ∧
    (A < 0 → 0 < sigma → eqHeight A sigma < 0) ∧
    (0 < D → A ≤ 0 → 0 < sigma → eqHeight A sigma < D) ∧
    (0 < A → 0 < sigma → D ≤ 0 → D < eqHeight A sigma) ∧
    (A ≠ 0 → ¬ (0 : Rat) * h = A) ∧ ((0 : Rat) * h = 0) ∧
    (sigma < 0 → 0 < A → eqHeight A sigma < 0) :=
  admissible_regimes

public theorem scaling_regimes_challenge :
    ∀ {c A sigma D lam h : Rat} (_hc : c ≠ 0) (_hs : sigma ≠ 0) (_hD : D
    ≠ 0), eqHeight (c * A) (c * sigma) = eqHeight A sigma ∧ eqHeight (c
    * A) sigma = c * eqHeight A sigma ∧ eqHeight A (c * sigma) =
    eqHeight A sigma / c ∧ critWidth (c * A) D = c * critWidth A D ∧
    critWidth (c * A) (c * D) = critWidth A D ∧ columnStep (c * A) (c *
    sigma) lam h = columnStep A sigma lam h ∧ eqHeight A (sigma / 2) = 2
    * eqHeight A sigma ∧ eqHeight A (2 * sigma) = eqHeight A sigma / 2
    :=
  scaling_regimes

public theorem degeneracy_obstruction_challenge :
    ∀ {A sigma : Rat} (_hA : 0 < A) (_hs : 0 < sigma), (¬ ∃ f : Rat →
    Rat, ∀ A' s : Rat, 0 < A' → 0 < s → f (eqHeight A' s) = s) ∧ (¬ ∃ f
    : Rat → Rat, ∀ A' D : Rat, 0 < A' → 0 < D → f (critWidth A' D) = A')
    ∧ (¬ ∃ f : Rat → Rat, ∀ A' s D : Rat, 0 < A' → 0 < s → 0 < D → f
    (heightMargin A' s D) = s) ∧ eqHeight 2 2 = eqHeight 4 4 :=
  degeneracy_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {A sigma D h lo1 hi1 lo2 hi2 s : Rat}
    (_hs : 0 < sigma) (_hD : 0 < D),
    (0 < A → ¬ eqHeight A sigma ≤ 0) ∧
    (critWidth A D < sigma → ¬ D < eqHeight A sigma) ∧
    (sigma < critWidth A D → ¬ eqHeight A sigma < D) ∧
    (recoveredDrive sigma h ≠ A → h ≠ eqHeight A sigma) ∧
    (hi1 < lo2 → ¬ (lo1 ≤ s ∧ s ≤ hi1 ∧ lo2 ≤ s ∧ s ≤ hi2)) ∧
    (A ≤ 0 → ¬ D < eqHeight A sigma) :=
  falsification_kill_criteria

public theorem capstone_capillary_rise_challenge :
    ∀ {A sigma D lam h0 : Rat} (_hA : 0 < A) (_hs : 0 < sigma) (_hD : 0
    < D) (_hlt : sigma < critWidth A D), sigma * eqHeight A sigma = A ∧
    D < eqHeight A sigma ∧ eqHeight A (critWidth A D) = D ∧ (∀ n : Nat,
    columnAt A sigma lam h0 n - eqHeight A sigma = (1 - lam) ^ n * (h0 -
    eqHeight A sigma)) ∧ (∀ n : Nat, 1 ≤ n → columnAt A sigma 1 h0 n =
    eqHeight A sigma) ∧ eqHeight (2 * A) (2 * sigma) = eqHeight A sigma
    ∧ eqHeight 2 2 = eqHeight 4 4 :=
  capstone_capillary_rise
