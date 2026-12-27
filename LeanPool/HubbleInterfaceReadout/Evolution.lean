/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.HubbleInterfaceReadout.Basic

/-! # Interface offset evolution

Candidate model only. Claims only what Lean proves.
No added numbers: gain, rate, distance, and offset
are declared inputs.

Specified dynamics: at each step the interface
offset relaxes by a declared gain `g`, multiplying
by exactly `1 - g`. The discrepancy at any fixed
distance therefore multiplies by the same factor,
its ratio across two distances is invariant in
time, and the exact closed form holds at every
iterate. Whether any physical interface relaxes
this way remains open.
-/

namespace LeanPool.HubbleInterfaceReadout

public section

/-- Relaxation factor at declared gain `g`. -/
@[expose] def factor (g : Rat) : Rat := 1 - g

/-- Interface offset after `n` relaxation steps. -/
@[expose] def offsetAt (g u : Rat) (n : Nat) : Rat :=
  powR (factor g) n * u

/-- Discrepancy after `n` steps at distance `d`. -/
@[expose] def discrepancyAt
    (H d g u : Rat) (n : Nat) : Rat :=
  discrepancy H d (offsetAt g u n)

/-- Apparent rate after `n` steps at distance `d`. -/
@[expose] def apparentAt
    (H d g u : Rat) (n : Nat) : Rat :=
  apparent H d (offsetAt g u n)

/-- Finite sum by recursion on the number of terms. -/
@[expose] def sumR (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumR f n + f n

theorem sumR_zero (f : Nat → Rat) : sumR f 0 = 0 := rfl

theorem sumR_succ (f : Nat → Rat) (n : Nat) :
    sumR f (n + 1) = sumR f n + f n := rfl

theorem geometric_sum {a : Rat} (ha : a ≠ 1) (n : Nat) :
    sumR (fun k => powR a k) n
      = (1 - powR a n) / (1 - a) := by
  induction n with
  | zero => grind [sumR, powR]
  | succ k ih =>
    rw [sumR_succ, ih, powR_succ]
    have h : (1 : Rat) - a ≠ 0 := by grind
    grind

theorem offsetAt_zero (g u : Rat) :
    offsetAt g u 0 = u := by
  unfold offsetAt
  grind [powR]

theorem offsetAt_succ (g u : Rat) (n : Nat) :
    offsetAt g u (n + 1)
      = factor g * offsetAt g u n := by
  unfold offsetAt
  rw [powR_succ]
  grind

theorem offsetAt_step_gain (g u : Rat) (n : Nat) :
    offsetAt g u (n + 1) - offsetAt g u n
      = -g * offsetAt g u n := by
  rw [offsetAt_succ]
  unfold factor
  grind

theorem discrepancyAt_eq {H d g u : Rat}
    (hd : d ≠ 0) (n : Nat) :
    discrepancyAt H d g u n
      = powR (factor g) n * u / d := by
  unfold discrepancyAt offsetAt
  rw [discrepancy_eq hd]

theorem apparentAt_eq {H d g u : Rat}
    (hd : d ≠ 0) (n : Nat) :
    apparentAt H d g u n
      = H + powR (factor g) n * u / d := by
  unfold apparentAt offsetAt
  rw [apparent_eq hd]

theorem discrepancyAt_succ {H d g u : Rat}
    (hd : d ≠ 0) (n : Nat) :
    discrepancyAt H d g u (n + 1)
      = factor g * discrepancyAt H d g u n := by
  rw [discrepancyAt_eq hd, discrepancyAt_eq hd,
    powR_succ]
  grind

theorem apparentAt_succ_sub {H d g u : Rat}
    (hd : d ≠ 0) (n : Nat) :
    apparentAt H d g u (n + 1) - H
      = factor g * (apparentAt H d g u n - H) := by
  rw [apparentAt_eq hd, apparentAt_eq hd, powR_succ]
  grind

theorem abs_offsetAt (g u : Rat) (n : Nat) :
    absR (offsetAt g u n)
      = powR (absR (factor g)) n * absR u := by
  unfold offsetAt
  rw [absR_mul, absR_powR]

theorem abs_discrepancyAt {H d g u : Rat}
    (hd : 0 < d) (n : Nat) :
    absR (discrepancyAt H d g u n)
      = powR (absR (factor g)) n * absR u / d := by
  unfold discrepancyAt
  rw [abs_discrepancy hd, abs_offsetAt]

theorem offsetAt_eq_zero_iff {g u : Rat} {n : Nat}
    (hn : 0 < n) :
    offsetAt g u n = 0 ↔ factor g = 0 ∨ u = 0 := by
  unfold offsetAt
  constructor
  · intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h1 => exact Or.inl ((powR_eq_zero_iff hn).mp h1)
    | inr h1 => exact Or.inr h1
  · rintro (h | h)
    · rw [(powR_eq_zero_iff hn).mpr h]; grind
    · rw [h]; grind

theorem discrepancyAt_eq_zero_iff {H d g u : Rat}
    (hd : d ≠ 0) {n : Nat} (hn : 0 < n) :
    discrepancyAt H d g u n = 0
      ↔ factor g = 0 ∨ u = 0 := by
  rw [discrepancyAt_eq hd]
  constructor
  · intro h
    have hnum : powR (factor g) n * u = 0 := by
      by_cases hc : powR (factor g) n * u = 0
      · exact hc
      · have : powR (factor g) n * u / d ≠ 0 := by grind
        exact absurd h this
    cases Rat.mul_eq_zero.mp hnum with
    | inl h1 => exact Or.inl ((powR_eq_zero_iff hn).mp h1)
    | inr h1 => exact Or.inr h1
  · rintro (h | h)
    · rw [(powR_eq_zero_iff hn).mpr h]; grind
    · rw [h]; grind

theorem discrepancyAt_mul_distance {H d g u : Rat}
    (hd : d ≠ 0) (n : Nat) :
    d * discrepancyAt H d g u n = offsetAt g u n := by
  unfold discrepancyAt
  exact discrepancy_mul_distance hd

theorem apparentAt_diff_distances {H d1 d2 g u : Rat}
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (n : Nat) :
    apparentAt H d1 g u n - apparentAt H d2 g u n
      = offsetAt g u n * (1 / d1 - 1 / d2) := by
  rw [apparentAt_eq h1, apparentAt_eq h2]
  unfold offsetAt
  grind

theorem discrepancyAt_ratio {H d1 d2 g u : Rat}
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0)
    (hu : offsetAt g u n ≠ 0) :
    discrepancyAt H d2 g u n
        / discrepancyAt H d1 g u n = d1 / d2 := by
  unfold discrepancyAt
  exact discrepancy_ratio h1 h2 hu

theorem total_discrepancy_sum {H d g u : Rat}
    (hd : d ≠ 0) (hg : g ≠ 0) (n : Nat) :
    sumR (fun k => discrepancyAt H d g u k) n
      = u / d * ((1 - powR (factor g) n) / g) := by
  have hsum : sumR (fun k => discrepancyAt H d g u k) n
      = u / d * sumR (fun k => powR (factor g) k) n := by
    induction n with
    | zero => grind [sumR]
    | succ k ih =>
      rw [sumR_succ, sumR_succ, ih, discrepancyAt_eq hd]
      grind
  rw [hsum, geometric_sum (by unfold factor; grind : factor g ≠ 1)]
  unfold factor
  grind

/-- Main: exact closed forms for the offset, the
discrepancy, and the apparent rate at every
iterate, the exact one-step factor, and the exact
total discrepancy summed over the first `n` steps
at nonzero gain. -/
theorem evolution_closed_form
    {H d g u : Rat} (hd : d ≠ 0) (hg : g ≠ 0)
    (n : Nat) :
    offsetAt g u n = powR (factor g) n * u
      ∧ discrepancyAt H d g u n
        = powR (factor g) n * u / d
      ∧ apparentAt H d g u n
        = H + powR (factor g) n * u / d
      ∧ discrepancyAt H d g u (n + 1)
        = factor g * discrepancyAt H d g u n
      ∧ sumR (fun k => discrepancyAt H d g u k) n
        = u / d * ((1 - powR (factor g) n) / g) := by
  exact ⟨rfl, discrepancyAt_eq hd n, apparentAt_eq hd n,
    discrepancyAt_succ hd n,
    total_discrepancy_sum hd hg n⟩

/-- Main: at every iterate the distance-weighted
discrepancy is the same offset at both distances,
the apparent-rate difference across distances is
the offset times the inverse-distance difference,
and while the offset is nonzero the discrepancy
ratio across distances is exactly the inverse
distance ratio, invariant in time. -/
theorem evolution_distance_ratio_invariant
    {H d1 d2 g u : Rat}
    (h1 : 0 < d1) (h2 : 0 < d2) (n : Nat) :
    d1 * discrepancyAt H d1 g u n = offsetAt g u n
      ∧ d2 * discrepancyAt H d2 g u n = offsetAt g u n
      ∧ apparentAt H d1 g u n - apparentAt H d2 g u n
        = offsetAt g u n * (1 / d1 - 1 / d2)
      ∧ (offsetAt g u n ≠ 0 →
        discrepancyAt H d2 g u n
            / discrepancyAt H d1 g u n = d1 / d2) := by
  refine ⟨discrepancyAt_mul_distance (by grind) n,
    discrepancyAt_mul_distance (by grind) n,
    apparentAt_diff_distances (by grind) (by grind) n, ?_⟩
  intro hu
  exact discrepancyAt_ratio (by grind) (by grind) hu

end
