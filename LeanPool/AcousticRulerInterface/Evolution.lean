/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AcousticRulerInterface.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed relaxation and accumulation

The declared gain determines the exact deviation factor and accumulated angle.
The algebraic recurrence and the stable-gain tolerance results allow signed
widths. The physical trajectory criterion separately characterizes when the
width stays nonnegative.
-/

namespace LeanPool.AcousticRulerInterface

public section

/-- Iterate the declared affine relaxation step. -/
@[expose] def widthIter (target gain x : Rat) (n : Nat) : Rat :=
  (fun w => w + gain * (target - w))^[n] x

/-- Geometric sum of the first n powers. -/
@[expose] def geomSum (r : Rat) (n : Nat) : Rat :=
  ∑ k ∈ Finset.range n, powR r k

theorem widthIter_zero (target gain x : Rat) :
    widthIter target gain x 0 = x := rfl

theorem widthIter_succ (target gain x : Rat) (n : Nat) :
    widthIter target gain x (n + 1) =
      widthIter target gain x n + gain * (target - widthIter target gain x n) :=
  Function.iterate_succ_apply' _ _ _

theorem stable_factor_abs_lt_one {gain : Rat} (h0 : 0 < gain) (h2 : gain < 2) :
    absR (1 - gain) < 1 := by
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem relaxStep_deviation (target gain x : Rat) :
    (x + gain * (target - x)) - target
      = (1 - gain) * (x - target) := by
  grind

theorem widthIter_deviation (target gain x : Rat)
    (n : Nat) :
    widthIter target gain x n - target
      = powR (1 - gain) n * (x - target) := by
  induction n with
  | zero => simp [widthIter, powR]
  | succ k ih =>
    rw [widthIter_succ, powR_succ]
    have hstep := relaxStep_deviation target gain
      (widthIter target gain x k)
    grind

theorem widthIter_closed (target gain x : Rat)
    (n : Nat) :
    widthIter target gain x n
      = target + powR (1 - gain) n * (x - target) := by
  have h := widthIter_deviation target gain x n
  grind

theorem deviation_abs (target gain x : Rat) (n : Nat) :
    absR (widthIter target gain x n - target)
      = powR (absR (1 - gain)) n
        * absR (x - target) := by
  rw [widthIter_deviation, absR_mul, absR_powR]

theorem widthIter_one (target gain x : Rat) :
    widthIter target gain x 1
      = x + gain * (target - x) := rfl

/-- When gain is in [0, 2] and the target is nonnegative, the entire trajectory is
nonnegative exactly when the initial width and first update are nonnegative. This
condition also covers overshooting gains, for which signed stability alone allows
negative widths. -/
theorem widthIter_physical_iff {target gain x : Rat} (ht : 0 ≤ target)
    (hg : 0 ≤ gain) (hg2 : gain ≤ 2) :
    (∀ n : Nat, 0 ≤ widthIter target gain x n) ↔
      0 ≤ x ∧ 0 ≤ x + gain * (target - x) := by
  constructor
  · intro h
    exact ⟨h 0, widthIter_one target gain x ▸ h 1⟩
  · rintro ⟨hx, hfirst⟩
    have hfactor : 0 ≤ (1 - gain) ^ 2 := _root_.sq_nonneg _
    have hcomplement : 0 ≤ 1 - (1 - gain) ^ 2 := by
      have h := mul_nonneg hg (sub_nonneg.mpr hg2)
      nlinarith only [h]
    have hpair (n : Nat) :
        0 ≤ widthIter target gain x n ∧ 0 ≤ widthIter target gain x (n + 1) := by
      induction n with
      | zero => exact ⟨hx, (widthIter_one target gain x).symm ▸ hfirst⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [widthIter_succ, widthIter_succ]
        have h := add_nonneg (mul_nonneg hfactor ih.1) (mul_nonneg hcomplement ht)
        nlinarith only [h]
    exact fun n => (hpair n).1

theorem relaxStep_fixed {target gain x : Rat} :
    x + gain * (target - x) = x
      ↔ gain = 0 ∨ x = target := by
  constructor
  · intro h
    have hprod : gain * (target - x) = 0 := by grind
    cases Rat.mul_eq_zero.mp hprod with
    | inl h1 => left; exact h1
    | inr h1 => right; grind
  · intro h
    cases h with
    | inl h1 => rw [h1]; grind
    | inr h1 => rw [h1]; grind

theorem widthIter_target_fixed (target gain : Rat)
    (n : Nat) :
    widthIter target gain target n = target := by
  have h := widthIter_closed target gain target n
  grind

theorem powR_one (n : Nat) : powR 1 n = 1 := one_pow n

theorem widthIter_gain_zero (target x : Rat)
    (n : Nat) :
    widthIter target 0 x n = x := by
  have h := widthIter_closed target 0 x n
  rw [show (1 : Rat) - 0 = 1 by grind, powR_one] at h
  grind

theorem widthIter_gain_one (target x : Rat) :
    widthIter target 1 x 1 = target := by
  rw [widthIter_one]
  grind

theorem geomSum_zero (r : Rat) : geomSum r 0 = 0 := by simp [geomSum]

theorem geomSum_succ (r : Rat) (n : Nat) :
    geomSum r (n + 1) = geomSum r n + powR r n := Finset.sum_range_succ _ _

theorem geomSum_closed {r : Rat} (hr : r ≠ 1) (n : Nat) :
    geomSum r n = (1 - powR r n) / (1 - r) := by
  unfold geomSum
  rw [geom_sum_eq hr]
  rw [show 1 - powR r n = -(powR r n - 1) by ring,
    show 1 - r = -(r - 1) by ring, neg_div_neg_eq]

theorem geomSum_nonneg {r : Rat} (hr : 0 ≤ r) (n : Nat) : 0 ≤ geomSum r n :=
  Finset.sum_nonneg fun k _ => powR_nonneg hr k

theorem geomSum_succ_head (r : Rat) (n : Nat) :
    geomSum r (n + 1) = 1 + r * geomSum r n := by
  unfold geomSum
  rw [Finset.sum_range_succ', powR_zero, Finset.mul_sum, add_comm 1]
  congr 1
  exact Finset.sum_congr rfl fun k _ => powR_succ r k

theorem geomSum_pos {r : Rat} (hr : 0 ≤ r)
    {n : Nat} (hn : 0 < n) : 0 < geomSum r n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [geomSum_succ_head]
    have h1 := geomSum_nonneg hr k
    have h2 := Rat.mul_nonneg hr h1
    grind

theorem geomSum_one (n : Nat) :
    geomSum 1 n = n := by simp [geomSum, powR]

theorem geomSum_zero_base (n : Nat) :
    geomSum 0 (n + 1) = 1 := by rw [geomSum_succ_head, zero_mul, add_zero]

/-- Accumulated apparent angle through the first n steps. -/
@[expose] def angleAccum (r d sStar gain s0 : Rat) (n : Nat) : Rat :=
  ∑ k ∈ Finset.range n, angle r (widthIter sStar gain s0 k) d

theorem angleAccum_zero (r d sStar gain s0 : Rat) :
    angleAccum r d sStar gain s0 0 = 0 := by simp [angleAccum]

theorem angleAccum_succ (r d sStar gain s0 : Rat) (n : Nat) :
    angleAccum r d sStar gain s0 (n + 1) =
      angleAccum r d sStar gain s0 n + angle r (widthIter sStar gain s0 n) d :=
  Finset.sum_range_succ _ _

theorem angleIter_exact (r d sStar gain s0 : Rat)
    (n : Nat) :
    angle r (widthIter sStar gain s0 n) d
      = (r + sStar) / d
        + powR (1 - gain) n * (s0 - sStar) / d := by
  unfold angle
  rw [widthIter_closed, ← add_assoc, add_div]

theorem angleAccum_closed (r d sStar gain s0 : Rat)
    (n : Nat) :
    angleAccum r d sStar gain s0 n
      = (n : Rat) * ((r + sStar) / d)
        + ((s0 - sStar) / d)
          * geomSum (1 - gain) n := by
  induction n with
  | zero => simp [angleAccum_zero, geomSum_zero]
  | succ k ih =>
    rw [angleAccum_succ, ih, angleIter_exact,
      geomSum_succ]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    simp only [div_eq_mul_inv]
    ring

theorem angleAccum_gain_zero (r d sStar s0 : Rat)
    (n : Nat) :
    angleAccum r d sStar 0 s0 n
      = (n : Rat) * angle r s0 d := by
  induction n with
  | zero => simp [angleAccum_zero]
  | succ k ih =>
    rw [angleAccum_succ, ih, widthIter_gain_zero]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]; grind

theorem angleAccum_gain_one (r d sStar s0 : Rat)
    (n : Nat) :
    angleAccum r d sStar 1 s0 (n + 1)
      = angle r s0 d + (n : Rat) * angle r sStar d := by
  induction n with
  | zero =>
    rw [angleAccum_succ, angleAccum_zero,
      widthIter_zero]
    grind
  | succ k ih =>
    rw [angleAccum_succ, ih]
    have hw : widthIter sStar 1 s0 (k + 1) = sStar := by
      have hdev := widthIter_deviation sStar 1 s0 (k + 1)
      have hpow : powR (1 - (1 : Rat)) (k + 1) = 0 := by
        grind
      grind
    rw [hw]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]; grind

theorem angleAccum_step_pos {r d sStar gain s0 : Rat}
    (hr : 0 < r) (hd : 0 < d)
    (n : Nat)
    (hstep : 0 ≤ widthIter sStar gain s0 n) :
    angleAccum r d sStar gain s0 n
      < angleAccum r d sStar gain s0 (n + 1) := by
  rw [angleAccum_succ]
  have hpos := angle_pos hr hstep hd
  grind

/-- Main: width relaxation closed form with exact deviation factor; apparent angle exact every
step; target fixed. -/
theorem evolution_closed_form {sStar gain s0 r d : Rat} :
    ∀ n : Nat, widthIter sStar gain s0 n - sStar = powR (1 - gain) n * (s0 - sStar) ∧ angle r
      (widthIter sStar gain s0 n) d = (r + sStar) / d + powR (1 - gain) n * (s0 - sStar) / d ∧
      widthIter sStar gain sStar n = sStar := by
  intro n
  exact ⟨widthIter_deviation sStar gain s0 n,
    angleIter_exact r d sStar gain s0 n,
    widthIter_target_fixed sStar gain n⟩
/-- Main: accumulated angle is step count times target angle plus starting deviation over distance
times geometric sum. -/
theorem angle_accumulation {r d sStar gain s0 : Rat} :
    ∀ n : Nat, angleAccum r d sStar gain s0 n = (n : Rat) * ((r + sStar) / d) + ((s0 - sStar) / d)
      * geomSum (1 - gain) n ∧ angleAccum r d sStar 0 s0 n = (n : Rat) * angle r s0 d := by
  intro n
  exact ⟨angleAccum_closed r d sStar gain s0 n,
    angleAccum_gain_zero r d sStar s0 n⟩

end

end LeanPool.AcousticRulerInterface
