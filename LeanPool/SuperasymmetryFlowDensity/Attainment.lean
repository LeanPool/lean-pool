/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.SuperasymmetryFlowDensity.Evolution

/-! # Attainment of flux balance

Stable gain attains balance within every declared
tolerance. Exact finite arrival is characterized.
A declared drive attains any target imbalance, or
equilibrium itself, in one step, uniquely. No added
numbers: gain, tolerance, target, and drive are
declared inputs.
-/

namespace LeanPool.SuperasymmetryFlowDensity

public section

private theorem gain_factor_abs_lt_one {g : Rat}
    (hg0 : 0 < g) (hg2 : g < 2) :
    Rat.abs (1 - g) < 1 := by
  unfold Rat.abs
  split <;> grind

private theorem first_density_deviation_abs {g x y u v : Rat}
    (huv : u + v ≠ 0) (n : Nat) :
    Rat.abs ((evolve g u v (x, y) n).1 - eqX x y u v)
      = (Rat.abs (1 - g)) ^ n
        * Rat.abs (x - eqX x y u v) := by
  rw [evolve_fst huv n]
  have e : eqX x y u v
        + (1 - g) ^ n * (x - eqX x y u v)
        - eqX x y u v
      = (1 - g) ^ n * (x - eqX x y u v) := by
    grind
  rw [e, rat_abs_mul, rat_abs_pow]

private theorem second_density_deviation_abs {g x y u v : Rat}
    (huv : u + v ≠ 0) (n : Nat) :
    Rat.abs ((evolve g u v (x, y) n).2 - eqY x y u v)
      = (Rat.abs (1 - g)) ^ n
        * Rat.abs (y - eqY x y u v) := by
  rw [evolve_snd huv n]
  have e : eqY x y u v
        + (1 - g) ^ n * (y - eqY x y u v)
        - eqY x y u v
      = (1 - g) ^ n * (y - eqY x y u v) := by
    grind
  rw [e, rat_abs_mul, rat_abs_pow]

private theorem evolved_imbalance_abs {g x y u v : Rat}
    (huv : u + v ≠ 0) (n : Nat) :
    Rat.abs (imbalance (evolve g u v (x, y) n).1
        (evolve g u v (x, y) n).2 u v)
      = (Rat.abs (1 - g)) ^ n
        * Rat.abs (imbalance x y u v) := by
  rw [evolve_imbalance huv (x, y) n, rat_abs_mul,
    rat_abs_pow]

private theorem scaled_error_lt {r c a eps : Rat}
    (hr : 0 ≤ r) (hc : 0 < c) (ha : a ≤ c)
    (h : r < eps / c) :
    r * a < eps := by
  have h1 : r * a ≤ r * c :=
    Rat.mul_le_mul_of_nonneg_left ha hr
  have h2 : r * c < eps :=
    (Rat.lt_div_iff hc).mp h
  grind

/-! ## Main declarations: attainment -/

/-- For signed densities, positive flow rates, and gain `0 < g < 2`, there is
a finite time at which both densities and the flux imbalance lie within
the stated positive tolerance of equilibrium. -/
theorem balance_attainment
    {g x y u v eps : Rat} (hu : 0 < u) (hv : 0 < v)
    (hg0 : 0 < g) (hg2 : g < 2) (heps : 0 < eps) :
    ∃ n : Nat,
      Rat.abs ((evolve g u v (x, y) n).1
          - eqX x y u v) < eps
        ∧ Rat.abs ((evolve g u v (x, y) n).2
            - eqY x y u v) < eps
        ∧ Rat.abs (imbalance
            (evolve g u v (x, y) n).1
            (evolve g u v (x, y) n).2 u v) < eps := by
  have huv : u + v ≠ 0 := by grind
  have h1 := Rat.abs_nonneg (x := x - eqX x y u v)
  have h2 := Rat.abs_nonneg (x := y - eqY x y u v)
  have h3 := Rat.abs_nonneg (x := imbalance x y u v)
  have hcpos : 0 < Rat.abs (x - eqX x y u v)
      + Rat.abs (y - eqY x y u v)
      + Rat.abs (imbalance x y u v) + 1 := by
    grind
  obtain ⟨n, hn⟩ := rat_pow_eventually_lt
    (Rat.abs_nonneg (x := (1 - g)))
    (gain_factor_abs_lt_one hg0 hg2)
    (div_pos_of_pos_of_pos heps hcpos)
  have hpow : 0 ≤ (Rat.abs (1 - g)) ^ n :=
    Rat.pow_nonneg (n := n) (Rat.abs_nonneg (x := _))
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [first_density_deviation_abs huv n]
    apply scaled_error_lt hpow hcpos _ hn
    grind
  · rw [second_density_deviation_abs huv n]
    apply scaled_error_lt hpow hcpos _ hn
    grind
  · rw [evolved_imbalance_abs huv n]
    apply scaled_error_lt hpow hcpos _ hn
    grind

private theorem gain_power_mul_eq_zero_iff (g factor : Rat) (n : Nat) :
    (1 - g) ^ n * factor = 0 ↔ factor = 0 ∨ (g = 1 ∧ n ≠ 0) := by
  rw [Rat.mul_eq_zero, or_comm]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [rat_pow_eq_zero_of_exp_ne_zero hn]
    grind

/-- Finite arrival: exact balance at time `n` holds
exactly when the start was balanced or the gain is
critical with at least one step. Same for exact
equilibrium density. No other finite arrival. -/
theorem finite_arrival_characterization
    {g x y u v : Rat} (hu : 0 < u) (hv : 0 < v)
    (n : Nat) :
    (imbalance (evolve g u v (x, y) n).1
        (evolve g u v (x, y) n).2 u v = 0
      ↔ imbalance x y u v = 0
        ∨ (g = 1 ∧ n ≠ 0))
      ∧ ((evolve g u v (x, y) n).1 = eqX x y u v
        ↔ x = eqX x y u v ∨ (g = 1 ∧ n ≠ 0)) := by
  have huv : u + v ≠ 0 := by grind
  constructor
  · rw [evolve_imbalance huv (x, y) n]
    exact gain_power_mul_eq_zero_iff g _ n
  · rw [evolve_fst huv n]
    have h := gain_power_mul_eq_zero_iff g (x - eqX x y u v) n
    grind

/-- Driven attainment: a declared extra transfer
conserves total, shifts imbalance by exactly drive
times total flow, and a unique drive attains any
declared target imbalance in one step; a unique
drive attains equilibrium itself in one step. -/
theorem driven_attainment
    {g x y u v target : Rat}
    (hu : 0 < u) (hv : 0 < v) :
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
                → d' = d) := by
  have huv : u + v ≠ 0 := by grind
  refine ⟨fun d => ⟨driven_total g u v d (x, y),
    driven_imbalance huv (x, y)⟩, ?_, ?_⟩
  · refine ⟨((1 - g) * imbalance x y u v - target)
        / (u + v), ?_, ?_⟩
    · rw [driven_imbalance huv (x, y)]
      grind
    · intro d hd
      rw [driven_imbalance huv (x, y)] at hd
      grind
  · refine ⟨(1 - g) * (x - eqX x y u v), ?_, ?_⟩
    · have h := driven_fst (g := g) (x := x)
        (y := y) (u := u) (v := v)
        (d := (1 - g) * (x - eqX x y u v)) huv
      grind
    · intro d hd
      have h := driven_fst (g := g) (x := x)
        (y := y) (u := u) (v := v) (d := d) huv
      grind
