/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.HubbleInterfaceReadout.Attainment
public import LeanPool.HubbleInterfaceReadout.Basic
public import LeanPool.HubbleInterfaceReadout.Evolution
public import LeanPool.HubbleInterfaceReadout.Falsification
public import LeanPool.HubbleInterfaceReadout.Interval
public import LeanPool.HubbleInterfaceReadout.Observations
public import LeanPool.HubbleInterfaceReadout.Regimes

/-! Exercises for the relaxation law and interval readouts. -/

open LeanPool.HubbleInterfaceReadout

challenge_pair

public theorem discrepancy_inverse_distance_challenge :
    ∀ {H d1 d2 u : Rat} (_h1 : 0 < d1) (_h2 : d1 < d2) (_hu : u ≠ 0),
    discrepancy H d1 u = u / d1
      ∧ discrepancy H d2 u = u / d2
      ∧ absR (discrepancy H d1 u) = absR u / d1
      ∧ absR (discrepancy H d2 u)
        < absR (discrepancy H d1 u)
      ∧ discrepancy H d2 u / discrepancy H d1 u
        = d1 / d2
      ∧ discrepancy H d1 u ≠ discrepancy H d2 u
      ∧ (0 < discrepancy H d1 u
        ↔ 0 < discrepancy H d2 u) := discrepancy_inverse_distance

public theorem two_distance_identification_challenge :
    ∀ {d1 d2 a1 a2 : Rat} (_h1 : 0 < d1) (_h2 : 0 < d2) (_h12 : d1 ≠ d2),
    apparent (recoveredRate d1 d2 a1 a2) d1
        (recoveredOffset d1 d2 a1 a2) = a1
      ∧ apparent (recoveredRate d1 d2 a1 a2) d2
        (recoveredOffset d1 d2 a1 a2) = a2
      ∧ ∀ H u : Rat,
        apparent H d1 u = a1 → apparent H d2 u = a2 →
        H = recoveredRate d1 d2 a1 a2
          ∧ u = recoveredOffset d1 d2 a1 a2 := two_distance_identification

public theorem three_distance_consistency_challenge :
    ∀ {d1 d2 d3 a1 a2 a3 : Rat} (_h1 : 0 < d1) (_h2 : 0 < d2) (_h3 : 0 < d3) (_h12 : d1 ≠ d2)
    (_h13 : d1 ≠ d3),
    (∃ H u : Rat, apparent H d1 u = a1
        ∧ apparent H d2 u = a2
        ∧ apparent H d3 u = a3)
      ↔ (a1 - a2) * (1 / d1 - 1 / d3)
        = (a1 - a3) * (1 / d1 - 1 / d2) := three_distance_consistency

public theorem distance_tolerance_threshold_challenge :
    ∀ {H u eps : Rat} (_heps : 0 < eps),
    (∀ d : Rat, 0 < d →
      (absR (discrepancy H d u) < eps
        ↔ absR u < eps * d))
      ∧ (∃ d : Rat, 0 < d
        ∧ absR (discrepancy H d u) < eps)
      ∧ ∀ d : Rat, 0 < d → u ≠ 0 →
        d ≤ absR u / eps →
        ¬ absR (discrepancy H d u) < eps := distance_tolerance_threshold

public theorem evolution_closed_form_challenge :
    ∀ {H d g u : Rat} (_hd : d ≠ 0) (_hg : g ≠ 0) (n : Nat),
    offsetAt g u n = powR (factor g) n * u
      ∧ discrepancyAt H d g u n
        = powR (factor g) n * u / d
      ∧ apparentAt H d g u n
        = H + powR (factor g) n * u / d
      ∧ discrepancyAt H d g u (n + 1)
        = factor g * discrepancyAt H d g u n
      ∧ sumR (fun k => discrepancyAt H d g u k) n
        = u / d * ((1 - powR (factor g) n) / g) := evolution_closed_form

public theorem evolution_distance_ratio_invariant_challenge :
    ∀ {H d1 d2 g u : Rat} (_h1 : 0 < d1) (_h2 : 0 < d2) (n : Nat),
    d1 * discrepancyAt H d1 g u n = offsetAt g u n
      ∧ d2 * discrepancyAt H d2 g u n = offsetAt g u n
      ∧ apparentAt H d1 g u n - apparentAt H d2 g u n
        = offsetAt g u n * (1 / d1 - 1 / d2)
      ∧ (offsetAt g u n ≠ 0 →
        discrepancyAt H d2 g u n
            / discrepancyAt H d1 g u n = d1 / d2) := evolution_distance_ratio_invariant

public theorem tolerance_attainment_evolution_challenge :
    ∀ {H d g u eps : Rat} (_hd : 0 < d) (_hg0 : 0 < g) (_hg2 : g < 2) (_heps : 0 < eps),
    ∃ n : Nat, absR (discrepancyAt H d g u n) < eps
      ∧ absR (offsetAt g u n) < eps * d := tolerance_attainment_evolution

public theorem finite_arrival_obstruction_challenge :
    ∀ {H d g u : Rat} (_hd : 0 < d),
    (∀ n : Nat, 0 < n →
      (discrepancyAt H d g u n = 0 ↔ g = 1 ∨ u = 0))
      ∧ discrepancyAt H d 1 u 1 = 0
      ∧ (∀ n : Nat, discrepancyAt H d g 0 n = 0)
      ∧ (g ≠ 1 → u ≠ 0 → ∀ n : Nat, 0 < n →
        discrepancyAt H d g u n ≠ 0) := finite_arrival_obstruction

public theorem driven_offset_attainment_challenge :
    ∀ {H d u t : Rat} (_hd : 0 < d),
    discrepancy H d (u + (t * d - u)) = t
      ∧ apparent H d (u + (t * d - u)) = H + t
      ∧ ∀ s : Rat, discrepancy H d (u + s) = t
        → s = t * d - u := driven_offset_attainment

public theorem gain_regimes_challenge :
    ∀ {H d g u : Rat} (_hd : 0 < d) (n : Nat),
    (∀ m : Nat, discrepancyAt H d 0 u m
        = discrepancy H d u)
      ∧ discrepancyAt H d 1 u 1 = 0
      ∧ (0 < g → g < 2 →
        discrepancyAt H d g u n ≠ 0 →
        absR (discrepancyAt H d g u (n + 1))
          < absR (discrepancyAt H d g u n))
      ∧ (1 < g → discrepancyAt H d g u (n + 1)
        = - ((g - 1) * discrepancyAt H d g u n))
      ∧ discrepancyAt H d 2 u (n + 1)
        = - discrepancyAt H d 2 u n
      ∧ absR (discrepancyAt H d 2 u (n + 1))
        = absR (discrepancyAt H d 2 u n)
      ∧ (2 < g → discrepancyAt H d g u n ≠ 0 →
        absR (discrepancyAt H d g u n)
          < absR (discrepancyAt H d g u (n + 1)))
      ∧ (g < 0 → discrepancyAt H d g u n ≠ 0 →
        absR (discrepancyAt H d g u n)
          < absR (discrepancyAt H d g u (n + 1))) := gain_regimes

public theorem channel_discrimination_challenge :
    ∀ {H d u k : Rat} (_hd : 0 < d),
    apparent H d u - apparentChannel H d u k
        = (1 - k) * u / d
      ∧ (apparent H d u - apparentChannel H d u k = 0
        ↔ k = 1 ∨ u = 0)
      ∧ apparentChannel H d u 1 = apparent H d u
      ∧ apparentChannel H d u 0 = H
      ∧ (k < 1 → 0 < u →
        apparentChannel H d u k < apparent H d u) := channel_discrimination

public theorem sigma_identification_challenge :
    ∀ {H d1 d2 c sigma : Rat} (_h1 : 0 < d1) (_h2 : 0 < d2) (_h12 : d1 ≠ d2) (_hc : c ≠ 0),
    recoveredOffset d1 d2 (apparent H d1 (c * sigma))
        (apparent H d2 (c * sigma)) / c = sigma
      ∧ (sigma = 0 ↔ apparent H d1 (c * sigma)
        = apparent H d2 (c * sigma))
      ∧ ∀ t : Rat, t ≠ 0 →
        apparent H d1 ((c * t) * (sigma / t))
          = apparent H d1 (c * sigma) := sigma_identification

public theorem single_distance_obstruction_challenge :
    ∀ {d : Rat} (_hd : 0 < d),
    ∃ H1 u1 H2 u2 : Rat, H1 ≠ H2 ∧ u1 ≠ u2
      ∧ apparent H1 d u1 = apparent H2 d u2
      ∧ ∀ d2 : Rat, d2 ≠ 0 → d2 ≠ d →
        apparent H1 d2 u1 ≠ apparent H2 d2 u2 := single_distance_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {H d1 d2 d3 g u : Rat} (_h1 : 0 < d1) (_h2 : d1 < d2) (_h3 : 0 < d3) (_hg0 : 0 < g)
    (_hg1 : g < 1) (_hu : u ≠ 0) (n : Nat),
    (0 < discrepancy H d1 u
        ↔ 0 < discrepancy H d2 u)
      ∧ discrepancy H d2 u / discrepancy H d1 u
        = d1 / d2
      ∧ (apparent H d1 u - apparent H d2 u)
          * (1 / d1 - 1 / d3)
        = (apparent H d1 u - apparent H d3 u)
          * (1 / d1 - 1 / d2)
      ∧ absR (discrepancyAt H d1 g u (n + 1))
        < absR (discrepancyAt H d1 g u n)
      ∧ (0 < discrepancyAt H d1 g u n
        → 0 < discrepancyAt H d1 g u (n + 1))
      ∧ discrepancyAt H d1 g u (n + 1) ≠ 0 := falsification_kill_criteria

public theorem capstone_hubble_interface_readout_challenge :
    ∀ {H d1 d2 g u k eps : Rat} (_h1 : 0 < d1) (_h2 : d1 < d2) (_hg0 : 0 < g) (_hg2 : g < 2)
    (_hu : 0 < u) (_hk : k < 1) (_heps : 0 < eps),
    absR (discrepancy H d2 u)
        < absR (discrepancy H d1 u)
      ∧ recoveredOffset d1 d2 (apparent H d1 u)
          (apparent H d2 u) = u
      ∧ recoveredRate d1 d2 (apparent H d1 u)
          (apparent H d2 u) = H
      ∧ (∃ n : Nat,
        absR (discrepancyAt H d1 g u n) < eps)
      ∧ apparentChannel H d1 u k < apparent H d1 u := capstone_hubble_interface_readout

public theorem interval_bounds_sharp_challenge :
    ∀ {d1 d2 lo1 hi1 lo2 hi2 : Rat} (_hd1 : 0 < d1) (_hd12 : d1 < d2) (_hw1 : lo1 ≤ hi1)
    (_hw2 : lo2 ≤ hi2),
    (∀ H u : Rat,
      feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
      offsetLo d1 d2 lo1 hi2 ≤ u
        ∧ u ≤ offsetHi d1 d2 hi1 lo2
        ∧ rateLo d1 d2 hi1 lo2 ≤ H
        ∧ H ≤ rateHi d1 d2 lo1 hi2)
      ∧ (∃ H : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H
            (offsetLo d1 d2 lo1 hi2)
          ∧ H = rateHi d1 d2 lo1 hi2)
      ∧ (∃ H : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H
            (offsetHi d1 d2 hi1 lo2)
          ∧ H = rateLo d1 d2 hi1 lo2)
      ∧ (∀ u : Rat, offsetLo d1 d2 lo1 hi2 ≤ u →
        u ≤ offsetHi d1 d2 hi1 lo2 →
        ∃ H : Rat,
          feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u)
      ∧ (∀ H : Rat, rateLo d1 d2 hi1 lo2 ≤ H →
        H ≤ rateHi d1 d2 lo1 hi2 →
        ∃ u : Rat,
          feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u)
      ∧ offsetHi d1 d2 hi1 lo2 - offsetLo d1 d2 lo1 hi2
        = ((hi1 - lo1) + (hi2 - lo2)) / invGap d1 d2
      ∧ rateHi d1 d2 lo1 hi2 - rateLo d1 d2 hi1 lo2
        = ((hi2 - lo2) / d1 + (hi1 - lo1) / d2)
          / invGap d1 d2
      ∧ (∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        u = offsetHi d1 d2 hi1 lo2 →
        apparent H d1 u = hi1 ∧ apparent H d2 u = lo2
          ∧ H = rateLo d1 d2 hi1 lo2)
      ∧ (∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        u = offsetLo d1 d2 lo1 hi2 →
        apparent H d1 u = lo1 ∧ apparent H d2 u = hi2
          ∧ H = rateHi d1 d2 lo1 hi2) := interval_bounds_sharp

public theorem interval_sign_determination_challenge :
    ∀ {d1 d2 lo1 hi1 lo2 hi2 : Rat} (_hd1 : 0 < d1) (_hd12 : d1 < d2) (_hw1 : lo1 ≤ hi1)
    (_hw2 : lo2 ≤ hi2),
    ((∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        0 < u)
      ↔ hi2 < lo1)
      ∧ ((∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        u < 0)
      ↔ hi1 < lo2)
      ∧ ((∃ H : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H 0)
      ↔ lo1 ≤ hi2 ∧ lo2 ≤ hi1)
      ∧ (0 < offsetLo d1 d2 lo1 hi2 ↔ hi2 < lo1)
      ∧ (offsetHi d1 d2 hi1 lo2 < 0 ↔ hi1 < lo2) := interval_sign_determination

public theorem interval_third_distance_between_challenge :
    ∀ {d1 d2 d3 lo1 hi1 lo2 hi2 lo3 hi3 : Rat} (_hd1 : 0 < d1) (_hd13 : d1 < d3)
    (_hd32 : d3 < d2) (_hw1 : lo1 ≤ hi1) (_hw2 : lo2 ≤ hi2) (_hw3 : lo3 ≤ hi3),
    0 < weightNear d1 d2 d3
      ∧ 0 < weightFar d1 d2 d3
      ∧ weightNear d1 d2 d3 + weightFar d1 d2 d3 = 1
      ∧ weightNear d1 d2 d3 < 1
      ∧ weightFar d1 d2 d3 < 1
      ∧ (∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        predLoBetween d1 d2 d3 lo1 lo2
            ≤ apparent H d3 u
          ∧ apparent H d3 u
            ≤ predHiBetween d1 d2 d3 hi1 hi2)
      ∧ predHiBetween d1 d2 d3 hi1 hi2
          - predLoBetween d1 d2 d3 lo1 lo2
        = weightNear d1 d2 d3 * (hi1 - lo1)
          + weightFar d1 d2 d3 * (hi2 - lo2)
      ∧ (∀ W : Rat, hi1 - lo1 ≤ W → hi2 - lo2 ≤ W →
        predHiBetween d1 d2 d3 hi1 hi2
            - predLoBetween d1 d2 d3 lo1 lo2 ≤ W)
      ∧ ((∃ H u : Rat,
          feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u
            ∧ lo3 ≤ apparent H d3 u
            ∧ apparent H d3 u ≤ hi3)
        ↔ predLoBetween d1 d2 d3 lo1 lo2 ≤ hi3
          ∧ lo3 ≤ predHiBetween d1 d2 d3 hi1 hi2) := interval_third_distance_between

public theorem interval_third_distance_beyond_challenge :
    ∀ {d1 d2 d3 lo1 hi1 lo2 hi2 lo3 hi3 : Rat} (_hd1 : 0 < d1) (_hd12 : d1 < d2)
    (_hd23 : d2 < d3) (_hw1 : lo1 ≤ hi1) (_hw2 : lo2 ≤ hi2) (_hw3 : lo3 ≤ hi3),
    weightNear d1 d2 d3 < 0
      ∧ 1 < weightFar d1 d2 d3
      ∧ weightNear d1 d2 d3 + weightFar d1 d2 d3 = 1
      ∧ (∀ H u : Rat,
        feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u →
        predLoBeyond d1 d2 d3 hi1 lo2
            ≤ apparent H d3 u
          ∧ apparent H d3 u
            ≤ predHiBeyond d1 d2 d3 lo1 hi2)
      ∧ predHiBeyond d1 d2 d3 lo1 hi2
          - predLoBeyond d1 d2 d3 hi1 lo2
        = (- weightNear d1 d2 d3) * (hi1 - lo1)
          + weightFar d1 d2 d3 * (hi2 - lo2)
      ∧ (0 < (hi1 - lo1) + (hi2 - lo2) →
        hi2 - lo2
          < predHiBeyond d1 d2 d3 lo1 hi2
            - predLoBeyond d1 d2 d3 hi1 lo2)
      ∧ ((∃ H u : Rat,
          feasibleReadout d1 d2 lo1 hi1 lo2 hi2 H u
            ∧ lo3 ≤ apparent H d3 u
            ∧ apparent H d3 u ≤ hi3)
        ↔ predLoBeyond d1 d2 d3 hi1 lo2 ≤ hi3
          ∧ lo3 ≤ predHiBeyond d1 d2 d3 lo1 hi2) := interval_third_distance_beyond

public theorem interval_separation_uncertainty_challenge :
    ∀ {d1 d2 lo1 hi1 lo2 hi2 : Rat} (_hd1 : 0 < d1) (_hd12 : d1 < d2)
    (_hw : 0 < (hi1 - lo1) + (hi2 - lo2)),
    (∀ d2' : Rat, d2 < d2' →
      ((hi1 - lo1) + (hi2 - lo2)) / invGap d1 d2'
        < ((hi1 - lo1) + (hi2 - lo2)) / invGap d1 d2)
      ∧ ((hi1 - lo1) + (hi2 - lo2))
          / invGap d1 ((d1 + d2) / 2)
        = (1 + d1 / d2)
          * (((hi1 - lo1) + (hi2 - lo2)) / invGap d1 d2)
      ∧ 1 < 1 + d1 / d2 ∧ 1 + d1 / d2 < 2
      ∧ (∀ B : Rat, ∃ d2' : Rat, d1 < d2'
        ∧ B < ((hi1 - lo1) + (hi2 - lo2))
          / invGap d1 d2') := interval_separation_uncertainty

public theorem readout_offset_interval_iff_challenge :
    ∀ {ι : Type*} [Fintype ι] (observations : ι → ReadoutInterval)
      (gain rateLower rateUpper offsetLower offsetUpper offset : Rat)
      (_hd : ∀ i, (observations i).distance ≠ 0),
      (offsetLower ≤ offset ∧ offset ≤ offsetUpper ∧
        FitsAllReadouts observations gain rateLower rateUpper offset) ↔
      FlatConstraintsConsistent (offsetConstraints observations gain rateLower rateUpper) ∧
        offsetLowerBound (offsetConstraints observations gain rateLower rateUpper) offsetLower ≤
          offset ∧
        offset ≤ offsetUpperBound (offsetConstraints observations gain rateLower rateUpper)
          offsetUpper :=
  readout_offset_interval_iff

public theorem readout_joint_feasibility_iff_challenge :
    ∀ {ι : Type*} [Fintype ι] (observations : ι → ReadoutInterval)
      (gain rateLower rateUpper offsetLower offsetUpper : Rat)
      (_hd : ∀ i, (observations i).distance ≠ 0),
      (∃ offset : Rat, offsetLower ≤ offset ∧ offset ≤ offsetUpper ∧
        FitsAllReadouts observations gain rateLower rateUpper offset) ↔
      FlatConstraintsConsistent (offsetConstraints observations gain rateLower rateUpper) ∧
        offsetLowerBound (offsetConstraints observations gain rateLower rateUpper) offsetLower ≤
          offsetUpperBound (offsetConstraints observations gain rateLower rateUpper) offsetUpper :=
  readout_joint_feasibility_iff

public theorem readout_offset_identifiable_iff_challenge :
    ∀ {ι : Type*} [Fintype ι] (observations : ι → ReadoutInterval)
      (gain rateLower rateUpper offsetLower offsetUpper : Rat)
      (_hd : ∀ i, (observations i).distance ≠ 0),
      (∃! offset : Rat, offsetLower ≤ offset ∧ offset ≤ offsetUpper ∧
        FitsAllReadouts observations gain rateLower rateUpper offset) ↔
      FlatConstraintsConsistent (offsetConstraints observations gain rateLower rateUpper) ∧
        offsetLowerBound (offsetConstraints observations gain rateLower rateUpper) offsetLower =
          offsetUpperBound (offsetConstraints observations gain rateLower rateUpper) offsetUpper :=
  readout_offset_identifiable_iff
