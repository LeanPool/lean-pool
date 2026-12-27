/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.CasimirInterfaceGap.Attainment
public import LeanPool.CasimirInterfaceGap.Basic
public import LeanPool.CasimirInterfaceGap.Evolution
public import LeanPool.CasimirInterfaceGap.Falsification
public import LeanPool.CasimirInterfaceGap.Regimes

open LeanPool.CasimirInterfaceGap

challenge_pair


theorem pressure_falloff_suppression_challenge :
    ∀
    {k d d2 s2 : Rat} (hk : 0 < k) (hd : 0 < d)
    (hs : 0 < s2) (hgap : d < d2),
    0 < pressure k d s2
    ∧ pressure k d2 s2 < pressure k d s2
    ∧ pressure k d s2 < pressure k d 0
    ∧ pressure k d s2
    = sharpPressure k d * suppression d s2
    ∧ suppression d s2 = pow4 (d / (d + s2))
    ∧ suppression d s2 < 1
    ∧ pressure k d s2 < sharpPressure k d
    ∧ pressure k d 0 = sharpPressure k d := pressure_falloff_suppression

theorem gap_ratio_softening_challenge :
    ∀
    {k d1 d2 sigma : Rat} (hk : 0 < k) (hd1 : 0 < d1)
    (hs : 0 < sigma) (h : d1 < d2),
    pressure k d1 sigma / pressure k d2 sigma
    = pow4 (rootReadout d1 d2 sigma)
    ∧ 1 < rootReadout d1 d2 sigma
    ∧ rootReadout d1 d2 sigma < d2 / d1
    ∧ 1 < pressure k d1 sigma / pressure k d2 sigma
    ∧ pressure k d1 sigma / pressure k d2 sigma
    < pow4 (d2 / d1)
    ∧ pressure k d2 sigma < pressure k d1 sigma := gap_ratio_softening

theorem two_gap_identification_challenge :
    ∀
    {d1 d2 q : Rat} (hd1 : 0 < d1) (_hd2 : 0 < d2)
    (hq : 1 < q) (hpos : 0 ≤ recoveredSigma d1 d2 q),
    rootReadout d1 d2 (recoveredSigma d1 d2 q) = q
    ∧ ∀ sigma : Rat, 0 ≤ sigma →
    rootReadout d1 d2 sigma = q →
    sigma = recoveredSigma d1 d2 q := two_gap_identification

theorem three_gap_consistency_challenge :
    ∀
    {d1 d2 d3 q12 q13 : Rat} (hd1 : 0 < d1)
    (_hd2 : 0 < d2) (_hd3 : 0 < d3)
    (hq12 : q12 ≠ 1) (hq13 : q13 ≠ 1),
    (∃ sigma : Rat, 0 ≤ sigma
    ∧ rootReadout d1 d2 sigma = q12
    ∧ rootReadout d1 d3 sigma = q13)
    ↔ (0 ≤ recoveredSigma d1 d2 q12
    ∧ recoveredSigma d1 d2 q12
    = recoveredSigma d1 d3 q13) := three_gap_consistency

theorem pressure_tolerance_threshold_challenge :
    ∀
    {k sigma eps : Rat} (hk : 0 < k) (hs : 0 ≤ sigma)
    (heps : 0 < eps),
    (∀ d : Rat, 0 < d →
    (pressure k d sigma < eps
    ↔ k < eps * pow4 (effGap d sigma)))
    ∧ (∃ d : Rat, 0 < d ∧ pressure k d sigma < eps)
    ∧ ∀ d : Rat, 0 < d →
    eps * pow4 (effGap d sigma) ≤ k →
    eps ≤ pressure k d sigma := pressure_tolerance_threshold

theorem energy_work_bounds_challenge :
    ∀
    {k d1 d2 sigma : Rat} (hk : 0 < k) (hd1 : 0 < d1)
    (hs : 0 ≤ sigma) (h : d1 < d2),
    energy k d1 sigma < 0
    ∧ energy k d1 sigma < energy k d2 sigma
    ∧ pressure k d2 sigma * (d2 - d1)
    < energy k d2 sigma - energy k d1 sigma
    ∧ energy k d2 sigma - energy k d1 sigma
    < pressure k d1 sigma * (d2 - d1) := energy_work_bounds

theorem evolution_closed_form_challenge :
    ∀
    (k D g d S h sigma : Rat) (n : Nat),
    gapIter D g d n
    = D + powR (1 - g) n * (d - D)
    ∧ widthIter S h sigma n
    = S + powR (1 - h) n * (sigma - S)
    ∧ effGap (gapIter D g d n) (widthIter S h sigma n)
    = (D + S) + powR (1 - g) n * (d - D)
    + powR (1 - h) n * (sigma - S)
    ∧ pressureIter k D g d S h sigma n
    = k / pow4 ((D + S) + powR (1 - g) n * (d - D)
    + powR (1 - h) n * (sigma - S))
    ∧ effGap (gapIter D g d (n + 1))
    (widthIter S g sigma (n + 1)) - (D + S)
    = (1 - g) * (effGap (gapIter D g d n)
    (widthIter S g sigma n) - (D + S)) := evolution_closed_form

theorem evolution_total_deviation_challenge :
    ∀
    (target gain x : Rat) (hg : gain ≠ 0) (n : Nat),
    deviationSum target gain x n
    = (x - target) * geomSum (1 - gain) n
    ∧ geomSum (1 - gain) n
    = (1 - powR (1 - gain) n) / gain
    ∧ deviationSum target gain x n
    = (x - target)
    * ((1 - powR (1 - gain) n) / gain) := evolution_total_deviation

theorem tolerance_attainment_challenge :
    ∀
    {D g d S h sigma eps : Rat}
    (hg0 : 0 < g) (hg2 : g < 2)
    (hh0 : 0 < h) (hh2 : h < 2) (heps : 0 < eps),
    ∃ n : Nat,
    absR (gapIter D g d n - D) < eps
    ∧ absR (widthIter S h sigma n - S) < eps
    ∧ absR (effGap (gapIter D g d n)
    (widthIter S h sigma n) - (D + S))
    < eps + eps := tolerance_attainment

theorem finite_arrival_obstruction_challenge :
    ∀
    {target gain x : Rat} {n : Nat} (hn : 0 < n),
    (relaxIter target gain x n = target
    ↔ gain = 1 ∨ x = target)
    ∧ relaxIter target 1 x 1 = target
    ∧ relaxIter target gain target n = target := finite_arrival_obstruction

theorem driven_attainment_challenge :
    ∀
    {target gain x y d sigma P E : Rat}
    (hd : 0 < d) (hs : 0 ≤ sigma) (hx : x ≠ target),
    (∃ u : Rat, relaxStep target gain x + u = y
    ∧ ∀ u' : Rat, relaxStep target gain x + u' = y
    → u' = u)
    ∧ (∃ k : Rat, pressure k d sigma = P
    ∧ ∀ k' : Rat, pressure k' d sigma = P → k' = k)
    ∧ (∃ s : Rat, effGap d s = E
    ∧ ∀ s' : Rat, effGap d s' = E → s' = s)
    ∧ (∃ g : Rat, relaxStep target g x = y
    ∧ ∀ g' : Rat, relaxStep target g' x = y
    → g' = g) := driven_attainment

theorem gain_regimes_challenge :
    ∀
    {target gain x : Rat} (hx : x ≠ target),
    (gain = 0 → relaxIter target gain x 1 = x)
    ∧ (gain = 1 → relaxIter target gain x 1 = target)
    ∧ (0 < gain → gain < 2 →
    absR (relaxIter target gain x 1 - target)
    < absR (x - target))
    ∧ (gain = 2 →
    relaxIter target gain x 1 - target
    = -(x - target))
    ∧ (gain < 0 ∨ 2 < gain →
    absR (x - target)
    < absR (relaxIter target gain x 1 - target)) := gain_regimes

theorem spring_balance_pullin_challenge :
    ∀
    {c D k d d1 d2 sigma : Rat}
    (hc : 0 < c) (hk : 0 < k) (hd : 0 < d)
    (hd1 : 0 < d1) (hs : 0 ≤ sigma) (h12 : d1 < d2),
    (netForce c D k d sigma = 0
    ↔ c * (D - d) = pressure k d sigma)
    ∧ (D ≤ d → netForce c D k d sigma < 0)
    ∧ (0 < netForce c D k d sigma → d < D)
    ∧ 0 < casimirStiffness k d1 d2 sigma
    ∧ netForce c D k d2 sigma - netForce c D k d1 sigma
    = (casimirStiffness k d1 d2 sigma - c)
    * (d2 - d1)
    ∧ (c < casimirStiffness k d1 d2 sigma →
    netForce c D k d1 sigma
    < netForce c D k d2 sigma)
    ∧ (casimirStiffness k d1 d2 sigma < c →
    netForce c D k d2 sigma
    < netForce c D k d1 sigma) := spring_balance_pullin

theorem width_scaling_regimes_challenge :
    ∀
    {k d d1 d2 s1 s2 t : Rat}
    (hd : 0 < d) (hd1 : 0 < d1) (hs1 : 0 ≤ s1)
    (h : s1 < s2) (h12 : d1 < d2) (ht : 0 < t),
    pressure (pow4 t * k) (t * d) (t * s1)
    = pressure k d s1
    ∧ pressure k (d + s1) 0 = pressure k d s1
    ∧ suppression d s2 < suppression d s1
    ∧ rootReadout d1 d2 s1 - 1
    = (d2 - d1) / effGap d1 s1
    ∧ rootReadout d1 d2 s2 - 1
    < rootReadout d1 d2 s1 - 1 := width_scaling_regimes

theorem single_gap_obstruction_challenge :
        (¬ ∃ f : Rat → Rat → Rat,
    ∀ k d sigma : Rat, 0 < k → 0 < d → 0 ≤ sigma →
    f (pressure k d sigma) d = sigma)
    ∧ (∀ k1 k2 d1 sigma : Rat, 0 < k2 → 0 < d1 →
    0 ≤ sigma →
    pressure k1 d1 sigma / pressure k2 d1 sigma
    = k1 / k2)
    ∧ (∀ d1 d2 sigma : Rat,
    rootReadout d1 d2 sigma
    = effGap d2 sigma / effGap d1 sigma) := single_gap_obstruction

theorem falsification_kill_criteria_challenge :
    ∀
    {c D k d d1 d2 d3 sigma q12 q13 target gain x : Rat}
    (hc : 0 < c) (hk : 0 < k) (hd : 0 < d)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hs : 0 < sigma) (h12 : d1 < d2)
    (hq12 : q12 ≠ 1) (hq13 : q13 ≠ 1)
    (_hg0 : 0 < gain) (hg1 : gain < 1)
    (hx : target < x),
    ¬ (1 ≤ suppression d sigma)
    ∧ ¬ (d2 / d1 ≤ rootReadout d1 d2 sigma)
    ∧ (recoveredSigma d1 d2 q12
    ≠ recoveredSigma d1 d3 q13 →
    ¬ ∃ s : Rat, 0 ≤ s
    ∧ rootReadout d1 d2 s = q12
    ∧ rootReadout d1 d3 s = q13)
    ∧ ¬ (relaxIter target gain x 1 ≤ target)
    ∧ (D ≤ d → netForce c D k d sigma ≠ 0) := falsification_kill_criteria

theorem capstone_casimir_interface_gap_challenge :
    ∀
    {c D k d d1 d2 sigma Dg g S h eps : Rat}
    (hc : 0 < c) (hk : 0 < k) (hd : 0 < d)
    (hd1 : 0 < d1) (hs : 0 < sigma) (h12 : d1 < d2)
    (hg0 : 0 < g) (hg2 : g < 2)
    (hh0 : 0 < h) (hh2 : h < 2) (heps : 0 < eps),
    pressure k d sigma < sharpPressure k d
    ∧ rootReadout d1 d2 sigma < d2 / d1
    ∧ rootReadout d1 d2
    (recoveredSigma d1 d2
    (rootReadout d1 d2 sigma))
    = rootReadout d1 d2 sigma
    ∧ (∃ n : Nat,
    absR (gapIter Dg g d n - Dg) < eps
    ∧ absR (widthIter S h sigma n - S) < eps)
    ∧ (D ≤ d → netForce c D k d sigma < 0) := capstone_casimir_interface_gap
