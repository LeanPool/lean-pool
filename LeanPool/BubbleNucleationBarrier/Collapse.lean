/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.BubbleNucleationBarrier.Attainment
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An admissible collapse at zero radius

The candidate affine update is clipped at zero. The resulting trajectory stays
in the nonnegative radius domain, and zero is absorbing for positive coefficients
and step size. The clipped orbit retains the exact affine growth above the barrier.
-/

namespace LeanPool.BubbleNucleationBarrier

public section

/-- A candidate step on nonnegative radii. A raw update at or below zero collapses the bubble. -/
@[expose] def admissibleStep (a b h R : Rat) : Rat := max 0 (step a b h R)

/-- Start at the nonnegative part of the initial radius and repeatedly apply the clipped step. -/
@[expose] def admissibleIter (a b h : Rat) : Nat → Rat → Rat
  | 0, R => max 0 R
  | n + 1, R => admissibleStep a b h (admissibleIter a b h n R)

private theorem raw_step_zero_nonpositive {a b h : Rat} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    step a b h 0 ≤ 0 := by
  unfold step growth
  nlinarith only [mul_nonneg hb hh]

/-- For nonnegative surface cost and step size, zero radius is absorbing. -/
theorem admissibleStep_zero {a b h : Rat} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    admissibleStep a b h 0 = 0 :=
  max_eq_left (raw_step_zero_nonpositive hb hh)

/-- The critical bubble is stationary under clipping. -/
theorem admissibleStep_critical {a b h : Rat} (ha : 0 < a) (hb : 0 < b) :
    admissibleStep a b h (critRadius a b) = critRadius a b := by
  have hfixed : step a b h (critRadius a b) = critRadius a b :=
    step_eq_self_iff.mpr (Or.inr (growth_critRadius ha.ne'))
  rw [admissibleStep, hfixed, max_eq_right (critRadius_pos ha hb).le]

private theorem admissibleStep_clip {a b h : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (R : Rat) :
    admissibleStep a b h (max 0 R) = max 0 (step a b h R) := by
  by_cases hn : 0 ≤ R
  · rw [max_eq_right hn]
    rfl
  · have hR := (lt_of_not_ge hn).le
    have hdiff := step_sub_step a b h R 0
    have hprod := mul_nonneg (factor_pos ha hh).le (sub_nonneg.mpr hR)
    have hstep : step a b h R ≤ 0 := by
      linarith only [hdiff, hprod, raw_step_zero_nonpositive (a := a) hb.le hh.le]
    rw [max_eq_left hR, admissibleStep_zero hb.le hh.le, max_eq_left hstep]

/-- Clipping after every step agrees with clipping the exact raw orbit. -/
theorem admissibleIter_eq_max {a b h : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (R : Rat) (n : Nat) :
    admissibleIter a b h n R = max 0 (iter a b h n R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change admissibleStep a b h (admissibleIter a b h n R) =
      max 0 (step a b h (iter a b h n R))
    rw [ih, admissibleStep_clip ha hb hh]

/-- Every admissible sample has nonnegative radius. -/
theorem admissibleIter_nonnegative (a b h R : Rat) (n : Nat) :
    0 ≤ admissibleIter a b h n R := by
  cases n with
  | zero => exact le_max_left _ _
  | succ n => exact le_max_left _ _

private theorem admissibleStep_energy_lt_iff {a b h R : Rat} (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < h) (hR : 0 ≤ R) :
    freeEnergy a b (admissibleStep a b h R) < freeEnergy a b R ↔
      0 < R ∧ R ≠ critRadius a b := by
  constructor
  · intro henergy
    refine ⟨lt_of_le_of_ne hR ?_, ?_⟩
    · intro hzero
      rw [← hzero, admissibleStep_zero hb.le hh.le] at henergy
      exact (lt_irrefl _ henergy)
    · intro hcritical
      rw [hcritical, admissibleStep_critical ha hb] at henergy
      exact (lt_irrefl _ henergy)
  · rintro ⟨hpos, hne⟩
    rcases lt_or_gt_of_ne hne with hsub | hsuper
    · have hstep : admissibleStep a b h R < R :=
        max_lt_iff.mpr ⟨hpos, step_lt_of_subcritical ha hh hsub⟩
      exact freeEnergy_strictMono_below_crit ha hb (le_max_left ..) hstep hsub.le
    · have hstep : R < admissibleStep a b h R :=
        (step_gt_of_supercritical ha hh hsuper).trans_le (le_max_right ..)
      exact freeEnergy_strictAnti_above_crit ha hb hsuper.le hstep

/-- Energy is nonincreasing along the admissible orbit. A step is strictly descending
exactly when the current radius is positive and different from the critical radius. -/
theorem admissible_energy_descent {a b h : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (R : Rat) :
    Antitone (fun n => freeEnergy a b (admissibleIter a b h n R)) ∧
      ∀ n : Nat,
        freeEnergy a b (admissibleIter a b h (n + 1) R) <
          freeEnergy a b (admissibleIter a b h n R) ↔
          0 < admissibleIter a b h n R ∧ admissibleIter a b h n R ≠ critRadius a b := by
  have hstrict (n : Nat) :=
    admissibleStep_energy_lt_iff ha hb hh (admissibleIter_nonnegative a b h R n)
  refine ⟨antitone_nat_of_succ_le (fun n => ?_), fun n => hstrict n⟩
  change freeEnergy a b (admissibleStep a b h (admissibleIter a b h n R)) ≤
    freeEnergy a b (admissibleIter a b h n R)
  by_cases hzero : admissibleIter a b h n R = 0
  · rw [hzero, admissibleStep_zero hb.le hh.le]
  by_cases hcritical : admissibleIter a b h n R = critRadius a b
  · rw [hcritical, admissibleStep_critical ha hb]
  exact ((hstrict n).2
    ⟨lt_of_le_of_ne (admissibleIter_nonnegative a b h R n) (Ne.symm hzero), hcritical⟩).le

/-- The exact collapse-time test compares the amplified initial deficit with the critical radius. -/
theorem admissibleIter_zero_iff {a b h : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (R : Rat) (n : Nat) :
    admissibleIter a b h n R = 0 ↔
      critRadius a b ≤ (1 + 3 * a * h) ^ n * (critRadius a b - R) := by
  rw [admissibleIter_eq_max ha hb hh, max_eq_left_iff, iter_eq ha.ne' R n]
  have hs : (1 + 3 * a * h) ^ n * (R - critRadius a b) =
      -((1 + 3 * a * h) ^ n * (critRadius a b - R)) := by ring
  rw [hs]
  constructor <;> intro hineq <;> linarith only [hineq]

private theorem admissibleIter_persists_zero {a b h R : Rat} (hb : 0 ≤ b)
    (hh : 0 ≤ h) {n : Nat} (hn : admissibleIter a b h n R = 0) :
    ∀ m : Nat, n ≤ m → admissibleIter a b h m R = 0 := by
  have hpersist (k : Nat) : admissibleIter a b h (n + k) R = 0 := by
    induction k with
    | zero => exact hn
    | succ k ih =>
      change admissibleStep a b h (admissibleIter a b h (n + k) R) = 0
      rw [ih, admissibleStep_zero hb hh]
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact hpersist k

/-- Exactly the subcritical initial radii reach zero permanently in finite time. -/
theorem admissible_finite_extinction_iff {a b h R : Rat} (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < h) :
    (∃ n : Nat, ∀ m : Nat, n ≤ m → admissibleIter a b h m R = 0) ↔ R < critRadius a b := by
  constructor
  · rintro ⟨n, hzero⟩
    have hbound := (admissibleIter_zero_iff ha hb hh R n).1 (hzero n le_rfl)
    by_contra! habove
    have hfactor := pow_nonneg (factor_pos ha hh).le n
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hfactor (sub_nonpos.mpr habove)
    exact (not_le_of_gt (critRadius_pos ha hb)) (hbound.trans hnonpos)
  · intro hsub
    obtain ⟨n, hn⟩ := subcritical_collapse ha hh hsub
    have hzero : admissibleIter a b h n R = 0 := by
      rw [admissibleIter_eq_max ha hb hh, max_eq_left hn]
    exact ⟨n, admissibleIter_persists_zero hb.le hh.le hzero⟩

/-- Supercritical orbits are unchanged by clipping and eventually strictly exceed any target. -/
theorem admissible_supercritical_growth {a b h R : Rat} (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < h) (hR : critRadius a b < R) :
    (∀ n : Nat, admissibleIter a b h n R = iter a b h n R) ∧
      ∀ target : Rat, ∃ n : Nat, target < admissibleIter a b h n R := by
  have hagree (n : Nat) : admissibleIter a b h n R = iter a b h n R := by
    rw [admissibleIter_eq_max ha hb hh,
      max_eq_right ((critRadius_pos ha hb).trans (iter_gt_critRadius ha hh hR n)).le]
  refine ⟨hagree, fun target => ?_⟩
  obtain ⟨n, hn⟩ := supercritical_exceeds_target ha hh hR target
  exact ⟨n, (hagree n).symm ▸ hn⟩

/-- The product of the affine deviation multipliers at the sampled step sizes. -/
@[expose] def scheduledAmplification (a : Rat) (stepSize : Nat → Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => (1 + 3 * a * stepSize n) * scheduledAmplification a stepSize n

/-- Clip the affine radius update at each sampled step size. -/
@[expose] def scheduledRadius (a b : Rat) (stepSize : Nat → Rat) (R : Rat) : Nat → Rat
  | 0 => max 0 R
  | n + 1 => admissibleStep a b (stepSize n) (scheduledRadius a b stepSize R n)

/-- With positive coefficients and positive steps, the exact clipped radius for a varying
schedule is the nonnegative part of the corresponding amplified signed radius. -/
theorem scheduled_radius_formula {a b R : Rat} {stepSize : Nat → Rat}
    (ha : 0 < a) (hb : 0 < b) (hSteps : ∀ n, 0 < stepSize n) (n : Nat) :
    scheduledRadius a b stepSize R n =
      max 0 (critRadius a b + scheduledAmplification a stepSize n * (R - critRadius a b)) := by
  induction n with
  | zero => simp [scheduledRadius, scheduledAmplification]
  | succ n ih =>
    rw [scheduledRadius, ih, admissibleStep_clip ha hb (hSteps n), scheduledAmplification]
    congr 1
    have hStep := step_sub_critRadius (a := a) (b := b) (h := stepSize n)
      (R := critRadius a b + scheduledAmplification a stepSize n * (R - critRadius a b)) ha.ne'
    linarith only [show step a b (stepSize n)
      (critRadius a b + scheduledAmplification a stepSize n * (R - critRadius a b)) -
        critRadius a b =
        (1 + 3 * a * stepSize n) * scheduledAmplification a stepSize n * (R - critRadius a b) by
      rw [hStep]
      ring]

/-- A varying positive step schedule reaches zero at a sample exactly when the product
of its multipliers amplifies the initial deficit to at least the critical radius. -/
theorem scheduled_extinction_iff {a b R : Rat} {stepSize : Nat → Rat}
    (ha : 0 < a) (hb : 0 < b) (hSteps : ∀ n, 0 < stepSize n) (n : Nat) :
    scheduledRadius a b stepSize R n = 0 ↔
      critRadius a b ≤ scheduledAmplification a stepSize n * (critRadius a b - R) := by
  rw [scheduled_radius_formula ha hb hSteps n, max_eq_left_iff]
  constructor <;> intro h <;> linarith only [h]

/-- Energy descends at every step of a varying positive schedule unless the current radius
is already zero or equals the critical radius. -/
theorem scheduled_energy_descent {a b R : Rat} {stepSize : Nat → Rat}
    (ha : 0 < a) (hb : 0 < b) (hSteps : ∀ n, 0 < stepSize n) :
    Antitone (fun n => freeEnergy a b (scheduledRadius a b stepSize R n)) ∧
      ∀ n : Nat,
        freeEnergy a b (scheduledRadius a b stepSize R (n + 1)) <
          freeEnergy a b (scheduledRadius a b stepSize R n) ↔
          0 < scheduledRadius a b stepSize R n ∧
            scheduledRadius a b stepSize R n ≠ critRadius a b := by
  have hNonneg (n : Nat) : 0 ≤ scheduledRadius a b stepSize R n := by
    rw [scheduled_radius_formula ha hb hSteps]
    exact le_max_left _ _
  have hStrict (n : Nat) := admissibleStep_energy_lt_iff ha hb (hSteps n) (hNonneg n)
  refine ⟨antitone_nat_of_succ_le (fun n => ?_), hStrict⟩
  rw [scheduledRadius]
  by_cases hZero : scheduledRadius a b stepSize R n = 0
  · rw [hZero, admissibleStep_zero hb.le (hSteps n).le]
  by_cases hCritical : scheduledRadius a b stepSize R n = critRadius a b
  · rw [hCritical, admissibleStep_critical ha hb]
  exact ((hStrict n).2 ⟨lt_of_le_of_ne (hNonneg n) (Ne.symm hZero), hCritical⟩).le

end

end LeanPool.BubbleNucleationBarrier
