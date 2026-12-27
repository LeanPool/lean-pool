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

theorem absR_one_sub_lt_one {g : Rat}
    (hg0 : 0 < g) (hg2 : g < 2) :
    absR (1 - g) < 1 := by
  unfold absR
  split <;> grind

theorem absR_evolve_fst_sub {g x y u v : Rat}
    (huv : u + v ≠ 0) (n : Nat) :
    absR ((evolve g u v (x, y) n).1 - eqX x y u v)
      = powR (absR (1 - g)) n
        * absR (x - eqX x y u v) := by
  rw [evolve_fst huv n]
  have e : eqX x y u v
        + powR (1 - g) n * (x - eqX x y u v)
        - eqX x y u v
      = powR (1 - g) n * (x - eqX x y u v) := by
    grind
  rw [e, absR_mul, absR_powR]

theorem absR_evolve_snd_sub {g x y u v : Rat}
    (huv : u + v ≠ 0) (n : Nat) :
    absR ((evolve g u v (x, y) n).2 - eqY x y u v)
      = powR (absR (1 - g)) n
        * absR (y - eqY x y u v) := by
  rw [evolve_snd huv n]
  have e : eqY x y u v
        + powR (1 - g) n * (y - eqY x y u v)
        - eqY x y u v
      = powR (1 - g) n * (y - eqY x y u v) := by
    grind
  rw [e, absR_mul, absR_powR]

theorem absR_evolve_imbalance {g x y u v : Rat}
    (huv : u + v ≠ 0) (n : Nat) :
    absR (imbalance (evolve g u v (x, y) n).1
        (evolve g u v (x, y) n).2 u v)
      = powR (absR (1 - g)) n
        * absR (imbalance x y u v) := by
  rw [evolve_imbalance huv (x, y) n, absR_mul,
    absR_powR]

theorem powR_mul_abs_lt {r c a eps : Rat}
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
      absR ((evolve g u v (x, y) n).1
          - eqX x y u v) < eps
        ∧ absR ((evolve g u v (x, y) n).2
            - eqY x y u v) < eps
        ∧ absR (imbalance
            (evolve g u v (x, y) n).1
            (evolve g u v (x, y) n).2 u v) < eps := by
  have huv : u + v ≠ 0 := by grind
  have hcpos : 0 < absR (x - eqX x y u v)
      + absR (y - eqY x y u v)
      + absR (imbalance x y u v) + 1 := by
    have h1 := absR_nonneg (x - eqX x y u v)
    have h2 := absR_nonneg (y - eqY x y u v)
    have h3 := absR_nonneg (imbalance x y u v)
    grind
  obtain ⟨n, hn⟩ := powR_tendsto_zero
    (absR_nonneg (1 - g))
    (absR_one_sub_lt_one hg0 hg2)
    (div_pos_of_pos_of_pos heps hcpos)
  have hpow : 0 ≤ powR (absR (1 - g)) n :=
    powR_nonneg (absR_nonneg _) n
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [absR_evolve_fst_sub huv n]
    apply powR_mul_abs_lt hpow hcpos _ hn
    have h2 := absR_nonneg (y - eqY x y u v)
    have h3 := absR_nonneg (imbalance x y u v)
    grind
  · rw [absR_evolve_snd_sub huv n]
    apply powR_mul_abs_lt hpow hcpos _ hn
    have h1 := absR_nonneg (x - eqX x y u v)
    have h3 := absR_nonneg (imbalance x y u v)
    grind
  · rw [absR_evolve_imbalance huv n]
    apply powR_mul_abs_lt hpow hcpos _ hn
    have h1 := absR_nonneg (x - eqX x y u v)
    have h2 := absR_nonneg (y - eqY x y u v)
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
    constructor
    · intro h
      by_cases hi : imbalance x y u v = 0
      · exact Or.inl hi
      · right
        have hpow : powR (1 - g) n = 0 := by
          by_cases hp : powR (1 - g) n = 0
          · exact hp
          · exfalso
            grind
        have hn : n ≠ 0 := by
          intro hn0
          rw [hn0] at hpow
          grind [powR]
        have hg : 1 - g = 0 :=
          (powR_eq_zero hn).mp hpow
        exact ⟨by grind, hn⟩
    · intro h
      rcases h with hi | ⟨hg, hn⟩
      · rw [hi]
        grind
      · have hpow : powR (1 - g) n = 0 :=
          (powR_eq_zero hn).mpr (by grind)
        rw [hpow]
        grind
  · rw [evolve_fst huv n]
    constructor
    · intro h
      by_cases hx : x = eqX x y u v
      · exact Or.inl hx
      · right
        have hdev : x - eqX x y u v ≠ 0 := by
          grind
        have hprod :
            powR (1 - g) n * (x - eqX x y u v)
              = 0 := by grind
        have hpow : powR (1 - g) n = 0 := by
          by_cases hp : powR (1 - g) n = 0
          · exact hp
          · exfalso
            grind
        have hn : n ≠ 0 := by
          intro hn0
          rw [hn0] at hpow
          grind [powR]
        have hg : 1 - g = 0 :=
          (powR_eq_zero hn).mp hpow
        exact ⟨by grind, hn⟩
    · intro h
      rcases h with hx | ⟨hg, hn⟩
      · rw [hx]
        grind
      · have hpow : powR (1 - g) n = 0 :=
          (powR_eq_zero hn).mpr (by grind)
        rw [hpow]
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
