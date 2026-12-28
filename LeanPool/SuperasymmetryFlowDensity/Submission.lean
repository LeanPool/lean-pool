/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.SuperasymmetryFlowDensity.Attainment
public import LeanPool.SuperasymmetryFlowDensity.Basic
public import LeanPool.SuperasymmetryFlowDensity.Evolution
public import LeanPool.SuperasymmetryFlowDensity.Falsification
public import LeanPool.SuperasymmetryFlowDensity.Regimes

public import LeanPool.SuperasymmetryFlowDensity.Transport

/-! Exercises for two-sector flux balance and finite-network transport. -/

open scoped BigOperators

open LeanPool.SuperasymmetryFlowDensity

challenge_pair

public theorem balance_characterization_challenge :
    ∀ {x y u v : Rat} (_hx : 0 < x) (_hy : 0 < y)
    (_hu : 0 < u) (_hv : 0 < v),
  (imbalance x y u v = 0 ↔ x * u = y * v)
    ∧ densAsym x y + flowAsym u v
        = 2 * imbalance x y u v
          / ((x + y) * (u + v))
    ∧ (imbalance x y u v = 0
        ↔ densAsym x y = -flowAsym u v)
    ∧ (imbalance x x u v = 0 ↔ u = v)
    ∧ (imbalance x y u v = 0 → (x = y ↔ u = v))
    ∧ (imbalance x y u v = 0 → u ≠ v → x ≠ y)
    ∧ (imbalance x y u v = 0
        → (u < v ↔ y < x) ∧ (v < u ↔ x < y))
    ∧ -1 < densAsym x y ∧ densAsym x y < 1
    ∧ -1 < flowAsym u v ∧ flowAsym u v < 1 := balance_characterization

public theorem equilibrium_state_challenge :
    ∀ {x y u v : Rat} (_hx : 0 < x) (_hy : 0 < y)
    (_hu : 0 < u) (_hv : 0 < v),
  eqX x y u v + eqY x y u v = x + y
    ∧ imbalance (eqX x y u v) (eqY x y u v) u v
        = 0
    ∧ 0 < eqX x y u v ∧ 0 < eqY x y u v
    ∧ eqX x y u v / eqY x y u v = v / u
    ∧ eqY x y u v / eqX x y u v = u / v
    ∧ eqX x y u v - eqY x y u v
        = (x + y) * (v - u) / (u + v)
    ∧ eqX x y u v * u
        = (x + y) * u * v / (u + v)
    ∧ densAsym (eqX x y u v) (eqY x y u v)
        = -flowAsym u v
    ∧ x - eqX x y u v
        = imbalance x y u v / (u + v)
    ∧ y - eqY x y u v
        = -imbalance x y u v / (u + v)
    ∧ (∀ x' y' : Rat, x' + y' = x + y
        → imbalance x' y' u v = 0
        → x' = eqX x y u v
          ∧ y' = eqY x y u v) := equilibrium_state

public theorem step_transfer_challenge :
    ∀ {g x y u v : Rat} (_hu : 0 < u) (_hv : 0 < v),
  (step g u v (x, y)).1
      + (step g u v (x, y)).2 = x + y
    ∧ imbalance (step g u v (x, y)).1
          (step g u v (x, y)).2 u v
        = (1 - g) * imbalance x y u v
    ∧ (step g u v (x, y)).1 - eqX x y u v
        = (1 - g) * (x - eqX x y u v)
    ∧ (step g u v (x, y)).2 - eqY x y u v
        = (1 - g) * (y - eqY x y u v)
    ∧ (step g u v (x, y)).1 - x
        = -g * (x - eqX x y u v)
    ∧ (step g u v (x, y)).2 - y
        = -g * (y - eqY x y u v)
    ∧ ((step g u v (x, y)).1 = x
        ↔ g = 0 ∨ imbalance x y u v = 0)
    ∧ ((step g u v (x, y)).2 = y
        ↔ g = 0 ∨ imbalance x y u v = 0)
    ∧ (imbalance x y u v = 0
        → step g u v (x, y) = (x, y)) := step_transfer

public theorem closed_form_evolution_challenge :
    ∀ {g x y u v : Rat} (_hu : 0 < u) (_hv : 0 < v)
    (n : Nat),
  (evolve g u v (x, y) n).1
      + (evolve g u v (x, y) n).2 = x + y
    ∧ imbalance (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = (1 - g) ^ n * imbalance x y u v
    ∧ (evolve g u v (x, y) n).1
        = eqX x y u v
          + (1 - g) ^ n * (x - eqX x y u v)
    ∧ (evolve g u v (x, y) n).2
        = eqY x y u v
          + (1 - g) ^ n * (y - eqY x y u v)
    ∧ eqX (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = eqX x y u v
    ∧ eqY (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = eqY x y u v := closed_form_evolution

public theorem asymmetry_evolution_challenge :
    ∀ {g x y u v : Rat} (_hx : 0 < x) (_hy : 0 < y)
    (_hu : 0 < u) (_hv : 0 < v) (n : Nat),
  densAsym (evolve g u v (x, y) n).1
      (evolve g u v (x, y) n).2
    + flowAsym u v
    = (1 - g) ^ n
      * (densAsym x y + flowAsym u v)
    ∧ densAsym (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2
        = -flowAsym u v
          + (1 - g) ^ n
            * (densAsym x y + flowAsym u v) := asymmetry_evolution

public theorem dissipation_challenge :
    ∀ {g x y u v : Rat} (_hu : 0 < u) (_hv : 0 < v)
    (n : Nat),
  0 ≤ energy x y u v
    ∧ (energy x y u v = 0
        ↔ imbalance x y u v = 0)
    ∧ energy x y u v
        = (u + v) * ((x - eqX x y u v)
            * (x - eqX x y u v))
    ∧ energy (step g u v (x, y)).1
          (step g u v (x, y)).2 u v
        = (1 - g) * (1 - g) * energy x y u v
    ∧ energy (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = (1 - g) ^ n * (1 - g) ^ n
          * energy x y u v := dissipation

public theorem balance_attainment_challenge :
    ∀ {g x y u v eps : Rat} (_hu : 0 < u)
    (_hv : 0 < v) (_hg0 : 0 < g) (_hg2 : g < 2)
    (_heps : 0 < eps),
  ∃ n : Nat,
    Rat.abs ((evolve g u v (x, y) n).1
        - eqX x y u v) < eps
      ∧ Rat.abs ((evolve g u v (x, y) n).2
          - eqY x y u v) < eps
      ∧ Rat.abs (imbalance
          (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v) < eps := balance_attainment

public theorem finite_arrival_characterization_challenge :
    ∀ {g x y u v : Rat} (_hu : 0 < u) (_hv : 0 < v)
    (n : Nat),
  (imbalance (evolve g u v (x, y) n).1
      (evolve g u v (x, y) n).2 u v = 0
    ↔ imbalance x y u v = 0
      ∨ (g = 1 ∧ n ≠ 0))
    ∧ ((evolve g u v (x, y) n).1 = eqX x y u v
      ↔ x = eqX x y u v ∨ (g = 1 ∧ n ≠ 0)) := finite_arrival_characterization

public theorem driven_attainment_challenge :
    ∀ {g x y u v target : Rat}
    (_hu : 0 < u) (_hv : 0 < v),
  (∀ d : Rat,
    (drivenStep g u v d (x, y)).1
        + (drivenStep g u v d (x, y)).2 = x + y
      ∧ imbalance (drivenStep g u v d (x, y)).1
            (drivenStep g u v d (x, y)).2 u v
          = (1 - g) * imbalance x y u v
            - d * (u + v))
    ∧ (∃ d : Rat,
        imbalance (drivenStep g u v d (x, y)).1
            (drivenStep g u v d (x, y)).2 u v
          = target
          ∧ ∀ d' : Rat,
            imbalance
                (drivenStep g u v d' (x, y)).1
                (drivenStep g u v d' (x, y)).2
                u v = target
              → d' = d)
    ∧ (∃ d : Rat,
        (drivenStep g u v d (x, y)).1
          = eqX x y u v
          ∧ ∀ d' : Rat,
            (drivenStep g u v d' (x, y)).1
                = eqX x y u v
              → d' = d) := driven_attainment

public theorem critical_and_unstable_regimes_challenge :
    ∀ {g x y u v : Rat} (_hu : 0 < u) (_hv : 0 < v)
    (_hi : imbalance x y u v ≠ 0),
  (g = 0 → step g u v (x, y) = (x, y))
    ∧ (0 < g → g < 1
        → 0 < imbalance (step g u v (x, y)).1
              (step g u v (x, y)).2 u v
            * imbalance x y u v
          ∧ Rat.abs (imbalance
              (step g u v (x, y)).1
              (step g u v (x, y)).2 u v)
            < Rat.abs (imbalance x y u v))
    ∧ (g = 1
        → imbalance (step g u v (x, y)).1
            (step g u v (x, y)).2 u v = 0
          ∧ (step g u v (x, y)).1 = eqX x y u v
          ∧ (step g u v (x, y)).2 = eqY x y u v)
    ∧ (1 < g
        → imbalance (step g u v (x, y)).1
              (step g u v (x, y)).2 u v
            * imbalance x y u v < 0)
    ∧ (g = 2
        → Rat.abs (imbalance (step g u v (x, y)).1
            (step g u v (x, y)).2 u v)
          = Rat.abs (imbalance x y u v))
    ∧ (2 < g
        → Rat.abs (imbalance x y u v)
          < Rat.abs (imbalance
              (step g u v (x, y)).1
              (step g u v (x, y)).2 u v)) := critical_and_unstable_regimes

public theorem positivity_and_bounds_challenge :
    ∀ {g x y u v : Rat} (_hu : 0 < u) (_hv : 0 < v)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y)
    (_hg0 : 0 ≤ g) (_hg1 : g ≤ 1) (n : Nat),
  (step g u v (x, y)).1
      = (1 - g) * x + g * eqX x y u v
    ∧ (step g u v (x, y)).2
        = (1 - g) * y + g * eqY x y u v
    ∧ 0 ≤ (evolve g u v (x, y) n).1
    ∧ 0 ≤ (evolve g u v (x, y) n).2
    ∧ Rat.abs ((step g u v (x, y)).1
          - eqX x y u v)
        ≤ Rat.abs (x - eqX x y u v)
    ∧ (evolve g u v (x, y) n).1 ≤ x + y
    ∧ (evolve g u v (x, y) n).2 ≤ x + y := positivity_and_bounds

public theorem swap_and_scaling_symmetry_challenge :
    ∀ {g x y u v lam mu : Rat}
    (_hx : 0 < x) (_hy : 0 < y)
    (_hu : 0 < u) (_hv : 0 < v)
    (_hlam : lam ≠ 0) (_hmu : mu ≠ 0) (n : Nat),
  imbalance y x v u = -imbalance x y u v
    ∧ densAsym y x = -densAsym x y
    ∧ flowAsym v u = -flowAsym u v
    ∧ step g v u (y, x)
        = ((step g u v (x, y)).2,
            (step g u v (x, y)).1)
    ∧ evolve g v u (y, x) n
        = ((evolve g u v (x, y) n).2,
            (evolve g u v (x, y) n).1)
    ∧ imbalance (lam * x) (lam * y) u v
        = lam * imbalance x y u v
    ∧ imbalance x y (mu * u) (mu * v)
        = mu * imbalance x y u v
    ∧ (imbalance (lam * x) (lam * y) u v = 0
        ↔ imbalance x y u v = 0)
    ∧ (imbalance x y (mu * u) (mu * v) = 0
        ↔ imbalance x y u v = 0)
    ∧ densAsym (lam * x) (lam * y)
        = densAsym x y
    ∧ flowAsym (mu * u) (mu * v)
        = flowAsym u v
    ∧ eqX (lam * x) (lam * y) u v
        = lam * eqX x y u v
    ∧ (imbalance x y u v = 0 → mu ≠ 1
        → imbalance x y (mu * u) v ≠ 0) := swap_and_scaling_symmetry

public theorem readout_obstruction_challenge :
    ∀ {x y u v : Rat} (_hx : 0 < x) (_hy : 0 < y)
    (_hu : 0 < u) (_hv : 0 < v),
  (∃ u1 v1 u2 v2 : Rat,
    0 < u1 ∧ 0 < v1 ∧ 0 < u2 ∧ 0 < v2
      ∧ imbalance x y u1 v1 = 0
      ∧ imbalance x y u2 v2 ≠ 0)
    ∧ (∃ x1 y1 x2 y2 : Rat,
        0 < x1 ∧ 0 < y1 ∧ 0 < x2 ∧ 0 < y2
          ∧ imbalance x1 y1 u v = 0
          ∧ imbalance x2 y2 u v ≠ 0)
    ∧ (imbalance x x u v = 0 ↔ u = v)
    ∧ (imbalance x y u v = 0 → u ≠ v → x ≠ y) := readout_obstruction

public theorem falsification_kill_criteria_challenge :
    ∀ {g x y u v : Rat} (_hx : 0 < x) (_hy : 0 < y)
    (_hu : 0 < u) (_hv : 0 < v)
    (_hg0 : 0 < g) (_hg1 : g < 1)
    (_hi : imbalance x y u v ≠ 0) (n : Nat),
  (evolve g u v (x, y) n).1
      + (evolve g u v (x, y) n).2 = x + y
    ∧ 0 < imbalance (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        * imbalance x y u v
    ∧ Rat.abs (imbalance (step g u v (x, y)).1
          (step g u v (x, y)).2 u v)
        < Rat.abs (imbalance x y u v)
    ∧ energy (step g u v (x, y)).1
          (step g u v (x, y)).2 u v
        < energy x y u v
    ∧ (imbalance (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v = 0
        → g = 1 ∧ n ≠ 0)
    ∧ eqX x y u v / eqY x y u v = v / u
    ∧ densAsym (eqX x y u v) (eqY x y u v)
        = -flowAsym u v
    ∧ (imbalance x x u v = 0 → u = v) := falsification_kill_criteria

public theorem capstone_superasymmetry_challenge :
    ∀ {g x y u v eps : Rat} (_hx : 0 < x)
    (_hy : 0 < y) (_hu : 0 < u) (_hv : 0 < v)
    (_hg0 : 0 < g) (_hg1 : g < 1) (_heps : 0 < eps)
    (n : Nat),
  (imbalance x y u v = 0
      ↔ densAsym x y = -flowAsym u v)
    ∧ eqX x y u v + eqY x y u v = x + y
    ∧ imbalance (eqX x y u v) (eqY x y u v) u v
        = 0
    ∧ eqX x y u v / eqY x y u v = v / u
    ∧ imbalance (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = (1 - g) ^ n * imbalance x y u v
    ∧ densAsym (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2
        = -flowAsym u v
          + (1 - g) ^ n
            * (densAsym x y + flowAsym u v)
    ∧ (∃ m : Nat,
        Rat.abs ((evolve g u v (x, y) m).1
            - eqX x y u v) < eps
          ∧ Rat.abs ((evolve g u v (x, y) m).2
              - eqY x y u v) < eps)
    ∧ energy (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = (1 - g) ^ n * (1 - g) ^ n
          * energy x y u v
    ∧ (∃ u1 v1 u2 v2 : Rat,
        0 < u1 ∧ 0 < v1 ∧ 0 < u2 ∧ 0 < v2
          ∧ imbalance x y u1 v1 = 0
          ∧ imbalance x y u2 v2 ≠ 0) := capstone_superasymmetry

public theorem flux_transport_conserves_total_challenge :
    ∀ {Sector : Type*} [Fintype Sector] (gain : Rat) (rate : Sector → Rat)
    (conductance : Sector → Sector → Rat) (density : Sector → Rat)
    (_symmetric : ∀ i j, conductance i j = conductance j i),
    (∑ i, fluxTransportStep gain rate conductance density i) = ∑ i, density i :=
  flux_transport_conserves_total

public theorem flux_transport_nonnegative_iff_challenge :
    ∀ {Sector : Type*} [Fintype Sector] {gain : Rat} {rate : Sector → Rat}
    {conductance : Sector → Sector → Rat} (_gain_nonneg : 0 ≤ gain)
    (_rate_nonneg : ∀ i, 0 ≤ rate i) (_conductance_nonneg : ∀ i j, 0 ≤ conductance i j)
    (_loopless : ∀ i, conductance i i = 0),
    (∀ density : Sector → Rat, (∀ i, 0 ≤ density i) →
      ∀ i, 0 ≤ fluxTransportStep gain rate conductance density i) ↔
      ∀ i, gain * rate i * (∑ j, conductance i j) ≤ 1 :=
  flux_transport_nonnegative_iff

public theorem flux_transport_spreads_positive_challenge :
    ∀ {Sector : Type*} [Fintype Sector] {gain : Rat} {rate : Sector → Rat}
    {conductance : Sector → Sector → Rat} {density : Sector → Rat} {i j : Sector}
    (_gain_pos : 0 < gain) (_rate_nonneg : ∀ k, 0 ≤ rate k)
    (_conductance_nonneg : ∀ k l, 0 ≤ conductance k l) (_density_nonneg : ∀ k, 0 ≤ density k)
    (_local_bound : gain * rate i * (∑ k, conductance i k) ≤ 1)
    (_edge_pos : 0 < conductance i j) (_rate_pos : 0 < rate j) (_density_pos : 0 < density j),
    0 < fluxTransportStep gain rate conductance density i :=
  flux_transport_spreads_positive

public theorem flux_transport_two_sectors_challenge :
    ∀ (gain u v x y : Rat),
    let rate : Bool → Rat := fun i => if i then v else u
    let conductance : Bool → Bool → Rat := fun i j => if i = j then 0 else 1 / (u + v)
    let density : Bool → Rat := fun i => if i then y else x
    fluxTransportStep gain rate conductance density false = (step gain u v (x, y)).1 ∧
      fluxTransportStep gain rate conductance density true = (step gain u v (x, y)).2 :=
  flux_transport_two_sectors

public theorem two_sector_flux_gains_challenge :
    ∀ (gain u v x y : Rat),
    u * (step gain u v (x, y)).1 =
      u * x + (gain * u / (u + v)) * (v * y - u * x) ∧
    v * (step gain u v (x, y)).2 =
      v * y + (gain * v / (u + v)) * (u * x - v * y) :=
  two_sector_flux_gains
