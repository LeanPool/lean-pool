/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.HubbleInterfaceReadout.Attainment

/-! # Gain regimes

Candidate model only. Claims only what Lean proves.
No added numbers: gain, offset, and distance are
declared inputs.

The relaxation gain splits into exact regimes:
zero gain freezes the discrepancy, unit gain kills
it in one step, gain between one and two flips its
sign while shrinking it, gain two negates it with
magnitude preserved, and gain above two or below
zero grows it strictly. Only the stable window can
hold a discrepancy that decays without growing.
-/

namespace LeanPool.HubbleInterfaceReadout

public section

theorem discrepancyAt_zero_gain {H d u : Rat}
    (hd : d ≠ 0) (n : Nat) :
    discrepancyAt H d 0 u n = discrepancy H d u := by
  rw [discrepancyAt_eq hd, discrepancy_eq hd]
  have h : powR (factor 0) n = 1 := by
    unfold factor
    induction n with
    | zero => grind [powR]
    | succ k ih => rw [powR_succ, ih]; grind
  rw [h]; grind

theorem abs_discrepancyAt_succ {H d g u : Rat}
    (hd : 0 < d) (n : Nat) :
    absR (discrepancyAt H d g u (n + 1))
      = absR (factor g)
        * absR (discrepancyAt H d g u n) := by
  rw [discrepancyAt_succ (by grind), absR_mul]

theorem abs_factor_gt_one_of_gt_two {g : Rat}
    (hg : 2 < g) : 1 < absR (factor g) := by
  unfold factor
  rw [absR_of_nonpos (by grind)]
  grind

theorem abs_factor_gt_one_of_neg {g : Rat}
    (hg : g < 0) : 1 < absR (factor g) := by
  unfold factor
  rw [absR_of_nonneg (by grind)]
  grind

theorem abs_factor_eq_one_of_two :
    absR (factor 2) = 1 := by
  unfold factor
  rw [absR_of_nonpos (by grind)]
  grind

theorem discrepancyAt_two_succ {H d u : Rat}
    (hd : d ≠ 0) (n : Nat) :
    discrepancyAt H d 2 u (n + 1)
      = - discrepancyAt H d 2 u n := by
  rw [discrepancyAt_succ hd]
  unfold factor
  grind

theorem abs_discrepancyAt_grows {H d g u : Rat}
    (hd : 0 < d) (hfac : 1 < absR (factor g))
    (hu : discrepancyAt H d g u n ≠ 0) :
    absR (discrepancyAt H d g u n)
      < absR (discrepancyAt H d g u (n + 1)) := by
  rw [abs_discrepancyAt_succ hd]
  have hpos : 0 < absR (discrepancyAt H d g u n) :=
    absR_pos_of_ne hu
  have h := (Rat.mul_lt_mul_right hpos).mpr hfac
  grind

theorem abs_discrepancyAt_shrinks {H d g u : Rat}
    (hd : 0 < d) (hg0 : 0 < g) (hg2 : g < 2)
    (hu : discrepancyAt H d g u n ≠ 0) :
    absR (discrepancyAt H d g u (n + 1))
      < absR (discrepancyAt H d g u n) := by
  rw [abs_discrepancyAt_succ hd]
  have hpos : 0 < absR (discrepancyAt H d g u n) :=
    absR_pos_of_ne hu
  have h := (Rat.mul_lt_mul_right hpos).mpr
    (factor_abs_lt_one hg0 hg2)
  grind

theorem discrepancyAt_sign_flip {H d g u : Rat}
    (hd : d ≠ 0) (_hg : 1 < g) (n : Nat) :
    discrepancyAt H d g u (n + 1)
      = - ((g - 1) * discrepancyAt H d g u n) := by
  rw [discrepancyAt_succ hd]
  unfold factor
  grind

theorem discrepancyAt_no_flip_subcritical
    {H d g u : Rat} (hd : 0 < d)
    (_hg0 : 0 ≤ g) (hg1 : g ≤ 1) (n : Nat) :
    (0 < discrepancyAt H d g u n
      → 0 ≤ discrepancyAt H d g u (n + 1))
      ∧ (discrepancyAt H d g u n < 0
        → discrepancyAt H d g u (n + 1) ≤ 0) := by
  rw [discrepancyAt_succ (by grind)]
  have hfac : 0 ≤ factor g := by unfold factor; grind
  constructor
  · intro h
    exact Rat.mul_nonneg hfac (by grind)
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hfac (by grind)

/-- Main: exact gain regimes. Zero gain freezes,
unit gain kills in one step, stable gains shrink
the absolute discrepancy strictly while it is
nonzero, gain between one and two flips sign each
step, gain two negates with magnitude preserved,
and gain above two or below zero grows the absolute
discrepancy strictly. -/
theorem gain_regimes
    {H d g u : Rat} (hd : 0 < d) (n : Nat) :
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
          < absR (discrepancyAt H d g u (n + 1))) := by
  refine ⟨fun m => discrepancyAt_zero_gain (by grind) m,
    discrepancyAt_unit_gain (by grind) (by omega),
    fun hg0 hg2 hu =>
      abs_discrepancyAt_shrinks hd hg0 hg2 hu,
    fun hg => discrepancyAt_sign_flip (by grind) hg n,
    discrepancyAt_two_succ (by grind) n, ?_,
    fun hg hu => abs_discrepancyAt_grows hd
      (abs_factor_gt_one_of_gt_two hg) hu,
    fun hg hu => abs_discrepancyAt_grows hd
      (abs_factor_gt_one_of_neg hg) hu⟩
  rw [discrepancyAt_two_succ (by grind), absR_neg]

end
