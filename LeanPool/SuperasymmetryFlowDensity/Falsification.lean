/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SuperasymmetryFlowDensity.Attainment
public import LeanPool.SuperasymmetryFlowDensity.Regimes

/-! # Obstruction, kill criteria, capstone

Density alone cannot determine balance, and flow
alone cannot either: the product is the readout.
Kill criteria are exact statements on evolved
states; mismatch kills the candidate with no refit.
No added numbers.
-/

namespace LeanPool.SuperasymmetryFlowDensity

public section

theorem density_alone_obstruction
    {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    ∃ u1 v1 u2 v2 : Rat,
      0 < u1 ∧ 0 < v1 ∧ 0 < u2 ∧ 0 < v2
        ∧ imbalance x y u1 v1 = 0
        ∧ imbalance x y u2 v2 ≠ 0 := by
  refine ⟨y, x, x + y, x, hy, hx, by grind, hx,
    ?_, ?_⟩
  · unfold imbalance
    grind
  · unfold imbalance
    intro h
    have h1 : x * x = 0 := by grind
    have h2 := sq_pos (show x ≠ 0 by grind)
    grind

theorem flow_alone_obstruction
    {u v : Rat} (hu : 0 < u) (hv : 0 < v) :
    ∃ x1 y1 x2 y2 : Rat,
      0 < x1 ∧ 0 < y1 ∧ 0 < x2 ∧ 0 < y2
        ∧ imbalance x1 y1 u v = 0
        ∧ imbalance x2 y2 u v ≠ 0 := by
  refine ⟨v, u, v + u, u, hv, hu, by grind, hu,
    ?_, ?_⟩
  · unfold imbalance
    grind
  · unfold imbalance
    intro h
    have h1 : u * u = 0 := by grind
    have h2 := sq_pos (show u ≠ 0 by grind)
    grind

theorem evolve_imbalance_sign
    {g x y u v : Rat} (huv : u + v ≠ 0)
    (_hg0 : 0 < g) (hg1 : g < 1)
    (hi : imbalance x y u v ≠ 0) (n : Nat) :
    0 < imbalance (evolve g u v (x, y) n).1
          (evolve g u v (x, y) n).2 u v
        * imbalance x y u v := by
  rw [evolve_imbalance huv (x, y) n]
  have h1 : 0 < powR (1 - g) n :=
    powR_pos (by grind) n
  have h2 : 0 < powR (1 - g) n
      * (imbalance x y u v * imbalance x y u v) :=
    Rat.mul_pos h1 (sq_pos hi)
  grind

theorem step_energy_strict_drop
    {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (hg0 : 0 < g) (hg1 : g < 1)
    (hi : imbalance x y u v ≠ 0) :
    energy (step g u v (x, y)).1
        (step g u v (x, y)).2 u v
      < energy x y u v := by
  have huv : u + v ≠ 0 := by grind
  rw [step_energy huv]
  have hpos : 0 < energy x y u v := by
    have h1 : 0 ≤ energy x y u v :=
      energy_nonneg hu hv
    have h2 : energy x y u v ≠ 0 := by
      intro h
      exact hi ((energy_eq_zero_iff huv).mp h)
    grind
  have hfac : (1 - g) * (1 - g) < 1 := by
    have h1 : (1 - g) * (1 - g)
        < 1 * (1 - g) :=
      (Rat.mul_lt_mul_right (by grind)).mpr
        (by grind)
    grind
  have h2 := (Rat.mul_lt_mul_right hpos).mpr hfac
  grind

/-! ## Main declarations: falsification -/

/-- Readout obstruction: same densities with
different positive flow rates can be balanced or
not; same flow rates with different positive
densities can be balanced or not. Neither readout
alone determines superasymmetric balance. Equal
densities balance exactly when flow rates match. -/
theorem readout_obstruction
    {x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) :
    (∃ u1 v1 u2 v2 : Rat,
      0 < u1 ∧ 0 < v1 ∧ 0 < u2 ∧ 0 < v2
        ∧ imbalance x y u1 v1 = 0
        ∧ imbalance x y u2 v2 ≠ 0)
      ∧ (∃ x1 y1 x2 y2 : Rat,
          0 < x1 ∧ 0 < y1 ∧ 0 < x2 ∧ 0 < y2
            ∧ imbalance x1 y1 u v = 0
            ∧ imbalance x2 y2 u v ≠ 0)
      ∧ (imbalance x x u v = 0 ↔ u = v)
      ∧ (imbalance x y u v = 0 → u ≠ v → x ≠ y) := by
  exact ⟨density_alone_obstruction hx hy,
    flow_alone_obstruction hu hv,
    equal_density_balance_iff (by grind),
    fun h huv =>
      balance_apparent_asymmetry hx hy hu hv h huv⟩

/-- Falsification criteria for positive flow rates, gain `0 < g < 1`, and a
nonzero initial imbalance. Total density stays fixed and imbalance keeps its
sign. The next step strictly decreases its magnitude and its square divided by
total flow. Exact finite balance forces critical gain,
equilibrium density ratio is exactly inverse flow
ratio, and equilibrium density asymmetry is exactly
negative flow asymmetry. Any mismatch kills the
candidate; no refit. -/
theorem falsification_kill_criteria
    {g x y u v : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v)
    (hg0 : 0 < g) (hg1 : g < 1)
    (hi : imbalance x y u v ≠ 0) (n : Nat) :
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
      ∧ (imbalance x x u v = 0 → u = v) := by
  have hxy : x + y ≠ 0 := by grind
  have huv : u + v ≠ 0 := by grind
  refine ⟨evolve_total g u v (x, y) n,
    evolve_imbalance_sign huv hg0 hg1 hi n,
    step_imbalance_abs_shrinks huv hg0 hg1 hi,
    step_energy_strict_drop hu hv hg0 hg1 hi,
    ?_, eq_ratio hxy (by grind) huv,
    eq_densAsym hxy huv, ?_⟩
  · intro h
    have hfin := (finite_arrival_characterization
      hu hv n).1.mp h
    rcases hfin with h0 | hcrit
    · exact absurd h0 hi
    · exact hcrit
  · intro h
    exact (equal_density_balance_iff
      (by grind)).mp h

/-- Capstone: balance is asymmetry cancellation,
equilibrium is the unique balanced state at the
same total with inverse-ratio densities, evolution
is exact in imbalance and asymmetry, stable gain
attains balance within every tolerance, energy
dissipates by the squared factor, and neither
readout alone determines balance. Candidate only. -/
theorem capstone_superasymmetry
    {g x y u v eps : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v)
    (hg0 : 0 < g) (hg1 : g < 1) (heps : 0 < eps)
    (n : Nat) :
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
            ∧ imbalance x y u2 v2 ≠ 0) := by
  have hxy : x + y ≠ 0 := by grind
  have huv : u + v ≠ 0 := by grind
  obtain ⟨m, hm1, hm2, -⟩ := balance_attainment
    hu hv hg0 (by grind) heps
  refine ⟨?_, eqX_add_eqY huv, eq_balance huv,
    eq_ratio hxy (by grind) huv,
    evolve_imbalance huv (x, y) n,
    evolve_densAsym hxy huv n,
    ⟨m, hm1, hm2⟩, evolve_energy huv n,
    density_alone_obstruction hx hy⟩
  constructor
  · intro h
    exact densAsym_eq_neg_flowAsym_of_balance
      hxy huv h
  · intro h
    exact (balance_iff_asym_cancel hxy huv).mpr
      (by grind)
