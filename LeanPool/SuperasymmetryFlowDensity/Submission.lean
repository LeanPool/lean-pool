/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

meta import LeanPoolLinters.Challenge

public import LeanPool.SuperasymmetryFlowDensity.Attainment
public import LeanPool.SuperasymmetryFlowDensity.Basic
public import LeanPool.SuperasymmetryFlowDensity.Evolution
public import LeanPool.SuperasymmetryFlowDensity.Falsification
public import LeanPool.SuperasymmetryFlowDensity.Regimes

open LeanPool.SuperasymmetryFlowDensity

challenge_pair

theorem balance_characterization_challenge :
    ∀ {x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v),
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

theorem equilibrium_state_challenge :
    ∀ {x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v),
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

theorem step_transfer_challenge :
    ∀ {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v),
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

theorem closed_form_evolution_challenge :
    ∀ {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (n : Nat),
  (evolve g u v (x, y) n).1
      + (evolve g u v (x, y) n).2 = x + y
    ∧ imbalance (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = powR (1 - g) n * imbalance x y u v
    ∧ (evolve g u v (x, y) n).1
        = eqX x y u v
          + powR (1 - g) n * (x - eqX x y u v)
    ∧ (evolve g u v (x, y) n).2
        = eqY x y u v
          + powR (1 - g) n * (y - eqY x y u v)
    ∧ eqX (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = eqX x y u v
    ∧ eqY (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = eqY x y u v := closed_form_evolution

theorem asymmetry_evolution_challenge :
    ∀ {g x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (n : Nat),
  densAsym (evolve g u v (x, y) n).1
      (evolve g u v (x, y) n).2
    + flowAsym u v
    = powR (1 - g) n
      * (densAsym x y + flowAsym u v)
    ∧ densAsym (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2
        = -flowAsym u v
          + powR (1 - g) n
            * (densAsym x y + flowAsym u v) := asymmetry_evolution

theorem dissipation_challenge :
    ∀ {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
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
        = powR (1 - g) n * powR (1 - g) n
          * energy x y u v := dissipation

theorem balance_attainment_challenge :
    ∀ {g x y u v eps : Rat} (hu : 0 < u)
    (hv : 0 < v) (hg0 : 0 < g) (hg2 : g < 2)
    (heps : 0 < eps),
  ∃ n : Nat,
    absR ((evolve g u v (x, y) n).1
        - eqX x y u v) < eps
      ∧ absR ((evolve g u v (x, y) n).2
          - eqY x y u v) < eps
      ∧ absR (imbalance
          (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v) < eps := balance_attainment

theorem finite_arrival_characterization_challenge :
    ∀ {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (n : Nat),
  (imbalance (evolve g u v (x, y) n).1
      (evolve g u v (x, y) n).2 u v = 0
    ↔ imbalance x y u v = 0
      ∨ (g = 1 ∧ n ≠ 0))
    ∧ ((evolve g u v (x, y) n).1 = eqX x y u v
      ↔ x = eqX x y u v ∨ (g = 1 ∧ n ≠ 0)) := finite_arrival_characterization

theorem driven_attainment_challenge :
    ∀ {g x y u v target : Rat}
    (hu : 0 < u) (hv : 0 < v),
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

theorem critical_and_unstable_regimes_challenge :
    ∀ {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (hi : imbalance x y u v ≠ 0),
  (g = 0 → step g u v (x, y) = (x, y))
    ∧ (0 < g → g < 1
        → 0 < imbalance (step g u v (x, y)).1
              (step g u v (x, y)).2 u v
            * imbalance x y u v
          ∧ absR (imbalance
              (step g u v (x, y)).1
              (step g u v (x, y)).2 u v)
            < absR (imbalance x y u v))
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
        → absR (imbalance (step g u v (x, y)).1
            (step g u v (x, y)).2 u v)
          = absR (imbalance x y u v))
    ∧ (2 < g
        → absR (imbalance x y u v)
          < absR (imbalance
              (step g u v (x, y)).1
              (step g u v (x, y)).2 u v)) := critical_and_unstable_regimes

theorem positivity_and_bounds_challenge :
    ∀ {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (n : Nat),
  (step g u v (x, y)).1
      = (1 - g) * x + g * eqX x y u v
    ∧ (step g u v (x, y)).2
        = (1 - g) * y + g * eqY x y u v
    ∧ 0 ≤ (evolve g u v (x, y) n).1
    ∧ 0 ≤ (evolve g u v (x, y) n).2
    ∧ absR ((step g u v (x, y)).1
          - eqX x y u v)
        ≤ absR (x - eqX x y u v)
    ∧ (evolve g u v (x, y) n).1 ≤ x + y
    ∧ (evolve g u v (x, y) n).2 ≤ x + y := positivity_and_bounds

theorem swap_and_scaling_symmetry_challenge :
    ∀ {g x y u v lam mu : Rat}
    (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (n : Nat),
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

theorem readout_obstruction_challenge :
    ∀ {x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v),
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

theorem falsification_kill_criteria_challenge :
    ∀ {g x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v)
    (hg0 : 0 < g) (hg1 : g < 1)
    (hi : imbalance x y u v ≠ 0) (n : Nat),
  (evolve g u v (x, y) n).1
      + (evolve g u v (x, y) n).2 = x + y
    ∧ 0 < imbalance (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        * imbalance x y u v
    ∧ absR (imbalance (step g u v (x, y)).1
          (step g u v (x, y)).2 u v)
        < absR (imbalance x y u v)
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

theorem capstone_superasymmetry_challenge :
    ∀ {g x y u v eps : Rat} (hx : 0 < x)
    (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hg0 : 0 < g) (hg1 : g < 1) (heps : 0 < eps)
    (n : Nat),
  (imbalance x y u v = 0
      ↔ densAsym x y = -flowAsym u v)
    ∧ eqX x y u v + eqY x y u v = x + y
    ∧ imbalance (eqX x y u v) (eqY x y u v) u v
        = 0
    ∧ eqX x y u v / eqY x y u v = v / u
    ∧ imbalance (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = powR (1 - g) n * imbalance x y u v
    ∧ densAsym (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2
        = -flowAsym u v
          + powR (1 - g) n
            * (densAsym x y + flowAsym u v)
    ∧ (∃ m : Nat,
        absR ((evolve g u v (x, y) m).1
            - eqX x y u v) < eps
          ∧ absR ((evolve g u v (x, y) m).2
              - eqY x y u v) < eps)
    ∧ energy (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        = powR (1 - g) n * powR (1 - g) n
          * energy x y u v
    ∧ (∃ u1 v1 u2 v2 : Rat,
        0 < u1 ∧ 0 < v1 ∧ 0 < u2 ∧ 0 < v2
          ∧ imbalance x y u1 v1 = 0
          ∧ imbalance x y u2 v2 ≠ 0) := capstone_superasymmetry
