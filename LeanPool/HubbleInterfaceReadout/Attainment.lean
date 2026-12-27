/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.HubbleInterfaceReadout.Evolution

import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Attainment: tolerance, finite arrival, drive

Candidate model only. Claims only what Lean proves.
No added numbers: gain, tolerance, target, and
drive are declared inputs.

At gain strictly between zero and two the factor
has absolute value below one, so the discrepancy
attains every declared tolerance in finite steps.
Exact arrival at zero discrepancy in positive steps
happens only from a zero offset or at unit gain. A
declared drive added to the offset attains any
declared discrepancy target at a fixed distance,
uniquely.
-/

namespace LeanPool.HubbleInterfaceReadout

public section

theorem factor_abs_lt_one {g : Rat}
    (hg0 : 0 < g) (hg2 : g < 2) :
    absR (factor g) < 1 := by
  unfold factor
  by_cases h : 0 ≤ 1 - g
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem abs_discrepancyAt_le {H d g u : Rat}
    (hd : 0 < d) (n : Nat) :
    absR (discrepancyAt H d g u n)
      ≤ powR (absR (factor g)) n * (absR u / d) := by
  rw [abs_discrepancyAt hd]
  have e : powR (absR (factor g)) n * absR u / d
      = powR (absR (factor g)) n * (absR u / d) := by
    grind
  rw [e]

/-- Main: at gain strictly between zero and two,
the discrepancy and the offset attain every
declared tolerance after finitely many steps, at
every positive distance. -/
theorem tolerance_attainment_evolution
    {H d g u eps : Rat}
    (hd : 0 < d) (hg0 : 0 < g) (hg2 : g < 2)
    (heps : 0 < eps) :
    ∃ n : Nat, absR (discrepancyAt H d g u n) < eps
      ∧ absR (offsetAt g u n) < eps * d := by
  have hMagnitude := absR_nonneg u
  have hDenominator : 0 < absR u + 1 := by grind
  have hThreshold := div_pos_of_pos_of_pos (Rat.mul_pos heps hd) hDenominator
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hThreshold (factor_abs_lt_one hg0 hg2)
  rw [← powR_eq_pow] at hn
  have hProduct := (Rat.mul_lt_mul_right hDenominator).mpr hn
  have hDenNe : absR u + 1 ≠ 0 := by grind
  have hCancel : eps * d / (absR u + 1) * (absR u + 1) = eps * d := by grind
  rw [hCancel] at hProduct
  have hPowerNonneg := powR_nonneg (absR_nonneg (factor g)) n
  have hWeighted := Rat.mul_le_mul_of_nonneg_left (show absR u ≤ absR u + 1 by grind) hPowerNonneg
  have hOffset : absR (offsetAt g u n) < eps * d := by
    rw [abs_offsetAt]
    grind
  refine ⟨n, ?_, hOffset⟩
  rw [abs_discrepancyAt hd, Rat.div_lt_iff hd]
  rw [abs_offsetAt] at hOffset
  exact hOffset


theorem discrepancyAt_unit_gain {H d u : Rat}
    (hd : d ≠ 0) {n : Nat} (hn : 0 < n) :
    discrepancyAt H d 1 u n = 0 := by
  rw [(discrepancyAt_eq_zero_iff hd hn)]
  left
  unfold factor
  grind

theorem discrepancyAt_zero_offset {H d g : Rat}
    (hd : d ≠ 0) (n : Nat) :
    discrepancyAt H d g 0 n = 0 := by
  rw [discrepancyAt_eq hd]
  grind

/-- Main: exact zero discrepancy after a positive
number of steps holds iff the gain is one or the
offset starts at zero; unit gain arrives in one
step and a zero offset never moves. No other gain
arrives exactly in finite steps. -/
theorem finite_arrival_obstruction
    {H d g u : Rat} (hd : 0 < d) :
    (∀ n : Nat, 0 < n →
      (discrepancyAt H d g u n = 0 ↔ g = 1 ∨ u = 0))
      ∧ discrepancyAt H d 1 u 1 = 0
      ∧ (∀ n : Nat, discrepancyAt H d g 0 n = 0)
      ∧ (g ≠ 1 → u ≠ 0 → ∀ n : Nat, 0 < n →
        discrepancyAt H d g u n ≠ 0) := by
  refine ⟨?_, discrepancyAt_unit_gain (by grind)
    (by omega), fun n => discrepancyAt_zero_offset
    (by grind) n, ?_⟩
  · intro n hn
    rw [discrepancyAt_eq_zero_iff (by grind) hn]
    constructor
    · rintro (h | h)
      · left; unfold factor at h; grind
      · right; exact h
    · rintro (h | h)
      · left; unfold factor; grind
      · right; exact h
  · intro hg hu n hn hc
    have h := (discrepancyAt_eq_zero_iff (by grind : d ≠ 0)
      hn).mp hc
    cases h with
    | inl h1 => exact hg (by unfold factor at h1; grind)
    | inr h1 => exact hu h1

/-- Main: a declared drive added to the offset
attains any declared discrepancy target at a fixed
positive distance, the attaining drive is unique,
and the driven apparent rate is the declared rate
plus the target. -/
theorem driven_offset_attainment
    {H d u t : Rat} (hd : 0 < d) :
    discrepancy H d (u + (t * d - u)) = t
      ∧ apparent H d (u + (t * d - u)) = H + t
      ∧ ∀ s : Rat, discrepancy H d (u + s) = t
        → s = t * d - u := by
  refine ⟨?_, ?_, ?_⟩
  · rw [discrepancy_eq (by grind)]; grind
  · rw [apparent_eq (by grind)]; grind
  · intro s hs
    rw [discrepancy_eq (by grind)] at hs
    grind

end

end LeanPool.HubbleInterfaceReadout
