/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AcousticRulerInterface.Basic

/-! # Acoustic ruler interface: evolution and accumulation

The interface width relaxes toward its target at a declared gain; deviation multiplies by exactly one minus gain each step, the apparent angle is exact every step, and accumulated angle is a closed form in step count and a geometric sum.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known ruler
relation and the specified dynamics. No values
are assigned and no data is invented. Greg D.
Partin's C19 foundation is credited distinctly in
the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Exact `Rat` throughout; no root or floating point.
-/

namespace LeanPool.AcousticRulerInterface

public section

@[expose] def widthIter (target gain x : Rat) :
    Nat → Rat
  | 0 => x
  | n + 1 => widthIter target gain x n
      + gain * (target - widthIter target gain x n)

/-- Geometric sum of the first `n` powers. -/
@[expose] def geomSum (r : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geomSum r n + powR r n
theorem widthIter_zero (target gain x : Rat) :
    widthIter target gain x 0 = x := rfl

theorem widthIter_succ (target gain x : Rat)
    (n : Nat) :
    widthIter target gain x (n + 1)
      = widthIter target gain x n
        + gain * (target
          - widthIter target gain x n) := rfl

theorem relaxStep_deviation (target gain x : Rat) :
    (x + gain * (target - x)) - target
      = (1 - gain) * (x - target) := by
  grind

theorem widthIter_deviation (target gain x : Rat)
    (n : Nat) :
    widthIter target gain x n - target
      = powR (1 - gain) n * (x - target) := by
  induction n with
  | zero => grind [widthIter, powR]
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

theorem powR_one (n : Nat) : powR 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [powR_succ, ih]; grind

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

theorem geomSum_zero (r : Rat) : geomSum r 0 = 0 := rfl

theorem geomSum_succ (r : Rat) (n : Nat) :
    geomSum r (n + 1) = geomSum r n + powR r n := rfl

theorem geomSum_closed {r : Rat} (hr : r ≠ 1)
    (n : Nat) :
    geomSum r n = (1 - powR r n) / (1 - r) := by
  induction n with
  | zero => grind [geomSum, powR]
  | succ k ih =>
    rw [geomSum_succ, ih, powR_succ]
    have hne : (1 : Rat) - r ≠ 0 := by grind
    grind

theorem geomSum_nonneg {r : Rat} (hr : 0 ≤ r)
    (n : Nat) : 0 ≤ geomSum r n := by
  induction n with
  | zero => grind [geomSum]
  | succ k ih =>
    rw [geomSum_succ]
    have := powR_nonneg hr k
    grind

theorem geomSum_succ_head (r : Rat) (n : Nat) :
    geomSum r (n + 1) = 1 + r * geomSum r n := by
  induction n with
  | zero => grind [geomSum, powR]
  | succ k ih =>
    have hstep : geomSum r (k + 1 + 1)
        = geomSum r (k + 1) + powR r (k + 1) :=
      geomSum_succ r (k + 1)
    rw [hstep, ih, powR_succ]
    have h2 := geomSum_succ r k
    grind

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
    geomSum 1 n = n := by
  induction n with
  | zero => grind [geomSum]
  | succ k ih =>
    rw [geomSum_succ, ih, powR_one]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]

theorem geomSum_zero_base (n : Nat) :
    geomSum 0 (n + 1) = 1 := by
  induction n with
  | zero => grind [geomSum, powR]
  | succ k ih =>
    rw [geomSum_succ, ih]
    have hpow : powR 0 (k + 1) = 0 := by
      rw [powR_succ]
      grind
    rw [hpow]
    grind


/-- Accumulated apparent angle: each step adds the
apparent angle at the current width. -/
@[expose] def angleAccum (r d sStar gain s0 : Rat) :
    Nat → Rat
  | 0 => 0
  | n + 1 => angleAccum r d sStar gain s0 n
      + angle r (widthIter sStar gain s0 n) d

theorem angleAccum_zero (r d sStar gain s0 : Rat) :
    angleAccum r d sStar gain s0 0 = 0 := rfl

theorem angleAccum_succ (r d sStar gain s0 : Rat)
    (n : Nat) :
    angleAccum r d sStar gain s0 (n + 1)
      = angleAccum r d sStar gain s0 n
        + angle r (widthIter sStar gain s0 n) d := rfl

theorem angleIter_exact (r d sStar gain s0 : Rat)
    (n : Nat) :
    angle r (widthIter sStar gain s0 n) d
      = (r + sStar) / d
        + powR (1 - gain) n * (s0 - sStar) / d := by
  unfold angle
  rw [widthIter_closed]
  by_cases hd : d = 0
  · rw [hd]; grind
  · grind

theorem angleAccum_closed (r d sStar gain s0 : Rat)
    (n : Nat) :
    angleAccum r d sStar gain s0 n
      = (n : Rat) * ((r + sStar) / d)
        + ((s0 - sStar) / d)
          * geomSum (1 - gain) n := by
  induction n with
  | zero => grind [angleAccum, geomSum]
  | succ k ih =>
    rw [angleAccum_succ, ih, angleIter_exact,
      geomSum_succ]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    by_cases hd : d = 0
    · rw [hd]; grind
    · grind

theorem angleAccum_gain_zero (r d sStar s0 : Rat)
    (n : Nat) :
    angleAccum r d sStar 0 s0 n
      = (n : Rat) * angle r s0 d := by
  induction n with
  | zero => grind [angleAccum]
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
        grind [powR]
      grind
    rw [hw]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]; grind

theorem angleAccum_step_pos {r d sStar gain s0 : Rat}
    (hr : 0 < r) (hd : 0 < d)
    (_hw : 0 ≤ widthIter sStar gain s0 0) (n : Nat)
    (hstep : 0 ≤ widthIter sStar gain s0 n) :
    angleAccum r d sStar gain s0 n
      < angleAccum r d sStar gain s0 (n + 1) := by
  rw [angleAccum_succ]
  have hpos := angle_pos hr hstep hd
  grind

/-- Main: width relaxation closed form with exact deviation factor; apparent angle exact every step; target fixed. -/
theorem evolution_closed_form {sStar gain s0 r d : Rat} (_hd : 0 < d) :
    ∀ n : Nat, widthIter sStar gain s0 n - sStar = powR (1 - gain) n * (s0 - sStar) ∧ angle r (widthIter sStar gain s0 n) d = (r + sStar) / d + powR (1 - gain) n * (s0 - sStar) / d ∧ widthIter sStar gain sStar n = sStar := by
  intro n
  exact ⟨widthIter_deviation sStar gain s0 n,
    angleIter_exact r d sStar gain s0 n,
    widthIter_target_fixed sStar gain n⟩
/-- Main: accumulated angle is step count times target angle plus starting deviation over distance times geometric sum. -/
theorem angle_accumulation {r d sStar gain s0 : Rat}  :
    ∀ n : Nat, angleAccum r d sStar gain s0 n = (n : Rat) * ((r + sStar) / d) + ((s0 - sStar) / d) * geomSum (1 - gain) n ∧ angleAccum r d sStar 0 s0 n = (n : Rat) * angle r s0 d := by
  intro n
  exact ⟨angleAccum_closed r d sStar gain s0 n,
    angleAccum_gain_zero r d sStar s0 n⟩

