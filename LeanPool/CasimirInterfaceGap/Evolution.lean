/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CasimirInterfaceGap.Basic

/-! # Casimir interface gap: independent gap and width relaxation

Candidate model only. Claims only what Lean proves.
No added numbers: targets, gains, initial gap and
width are declared inputs. The specified dynamics
relax the bare gap and the interface width independently
toward declared targets at declared gains; the effective
gap deviation is the sum of the two deviations and
the pressure at every step is the declared
coefficient over the fourth power of the closed-form
effective gap. Greg D. Partin's C19 foundation is
credited distinctly in the card and formalization;
Partin is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source.
-/

namespace LeanPool.CasimirInterfaceGap

public section

/-- One relaxation step toward a declared target at a
declared gain. -/
@[expose] def relaxStep (target gain x : Rat) : Rat :=
  x + gain * (target - x)

/-- Iterated relaxation. -/
@[expose] def relaxIter (target gain x : Rat) : Nat → Rat
  | 0 => x
  | n + 1 => relaxStep target gain (relaxIter target gain x n)

theorem relaxIter_zero (target gain x : Rat) :
    relaxIter target gain x 0 = x := rfl

theorem relaxIter_succ (target gain x : Rat) (n : Nat) :
    relaxIter target gain x (n + 1)
      = relaxStep target gain (relaxIter target gain x n) :=
  rfl

theorem relaxStep_deviation (target gain x : Rat) :
    relaxStep target gain x - target
      = (1 - gain) * (x - target) := by
  unfold relaxStep
  grind

theorem relaxIter_deviation (target gain x : Rat)
    (n : Nat) :
    relaxIter target gain x n - target
      = powR (1 - gain) n * (x - target) := by
  induction n with
  | zero => grind [relaxIter, powR]
  | succ k ih =>
    rw [relaxIter_succ, relaxStep_deviation, ih,
      powR_succ]
    grind

theorem relaxIter_closed (target gain x : Rat)
    (n : Nat) :
    relaxIter target gain x n
      = target + powR (1 - gain) n * (x - target) := by
  have h := relaxIter_deviation target gain x n
  grind

theorem relaxIter_one (target gain x : Rat) :
    relaxIter target gain x 1
      = target + (1 - gain) * (x - target) := by
  have h := relaxIter_closed target gain x 1
  grind [powR]

theorem relaxStep_fixed {target gain x : Rat} :
    relaxStep target gain x = x
      ↔ gain = 0 ∨ x = target := by
  unfold relaxStep
  constructor
  · intro h
    by_cases hg : gain = 0
    · exact Or.inl hg
    · right
      have hprod : gain * (target - x) = 0 := by grind
      cases Rat.mul_eq_zero.mp hprod with
      | inl h1 => exact absurd h1 hg
      | inr h1 => grind
  · intro h
    cases h with
    | inl h1 => rw [h1]; grind
    | inr h1 => rw [h1]; grind

theorem relaxIter_target_fixed (target gain : Rat)
    (n : Nat) :
    relaxIter target gain target n = target := by
  have h := relaxIter_closed target gain target n
  grind

theorem powR_one (n : Nat) : powR 1 n = 1 := by
  induction n with
  | zero => grind [powR]
  | succ k ih => rw [powR_succ, ih]; grind

theorem relaxIter_gain_zero (target x : Rat) (n : Nat) :
    relaxIter target 0 x n = x := by
  have h := relaxIter_closed target 0 x n
  have hpow := powR_one n
  grind

theorem relaxIter_gain_one (target x : Rat) :
    relaxIter target 1 x 1 = target := by
  have h := relaxIter_closed target 1 x 1
  grind [powR]

/-- Geometric sum by recursion. -/
@[expose] def geomSum (r : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geomSum r n + powR r n

theorem geomSum_zero (r : Rat) : geomSum r 0 = 0 := rfl

theorem geomSum_succ (r : Rat) (n : Nat) :
    geomSum r (n + 1) = geomSum r n + powR r n := rfl

theorem geomSum_closed {r : Rat} (hr : r ≠ 1) (n : Nat) :
    geomSum r n = (1 - powR r n) / (1 - r) := by
  induction n with
  | zero => grind [geomSum, powR]
  | succ k ih =>
    rw [geomSum_succ, ih, powR_succ]
    have hden : (1 : Rat) - r ≠ 0 := by grind
    apply cancel_right hden
    rw [Rat.div_mul_cancel hden]
    have h := Rat.div_mul_cancel
      (a := 1 - powR r k) hden
    grind

/-- Sum of deviations over the first `n` steps. -/
@[expose] def deviationSum (target gain x : Rat) :
    Nat → Rat
  | 0 => 0
  | n + 1 => deviationSum target gain x n
      + (relaxIter target gain x n - target)

theorem deviationSum_closed (target gain x : Rat)
    (n : Nat) :
    deviationSum target gain x n
      = (x - target) * geomSum (1 - gain) n := by
  induction n with
  | zero => grind [deviationSum, geomSum]
  | succ k ih =>
    unfold deviationSum
    rw [ih, relaxIter_deviation, geomSum_succ]
    grind

/-- Bare gap after `n` steps of its own relaxation toward the declared target. -/
@[expose] def gapIter (D g d : Rat) (n : Nat) : Rat :=
  relaxIter D g d n

/-- Width after `n` steps of its own relaxation. -/
@[expose] def widthIter (S h sigma : Rat) (n : Nat) :
    Rat :=
  relaxIter S h sigma n

/-- Pressure evaluated at the gap and width after `n` steps. -/
@[expose] def pressureIter (k D g d S h sigma : Rat)
    (n : Nat) : Rat :=
  pressure k (gapIter D g d n) (widthIter S h sigma n)

theorem gapIter_closed (D g d : Rat) (n : Nat) :
    gapIter D g d n
      = D + powR (1 - g) n * (d - D) :=
  relaxIter_closed D g d n

theorem widthIter_closed (S h sigma : Rat) (n : Nat) :
    widthIter S h sigma n
      = S + powR (1 - h) n * (sigma - S) :=
  relaxIter_closed S h sigma n

theorem effIter_deviation (D g d S h sigma : Rat)
    (n : Nat) :
    effGap (gapIter D g d n) (widthIter S h sigma n)
        - (D + S)
      = powR (1 - g) n * (d - D)
        + powR (1 - h) n * (sigma - S) := by
  rw [gapIter_closed, widthIter_closed]
  unfold effGap
  grind

theorem effIter_closed (D g d S h sigma : Rat)
    (n : Nat) :
    effGap (gapIter D g d n) (widthIter S h sigma n)
      = (D + S) + powR (1 - g) n * (d - D)
        + powR (1 - h) n * (sigma - S) := by
  have hdev := effIter_deviation D g d S h sigma n
  grind

theorem pressureIter_exact (k D g d S h sigma : Rat)
    (n : Nat) :
    pressureIter k D g d S h sigma n
      = k / pow4 ((D + S) + powR (1 - g) n * (d - D)
          + powR (1 - h) n * (sigma - S)) := by
  unfold pressureIter pressure
  rw [effIter_closed]

theorem pressureIter_zero (k D g d S h sigma : Rat) :
    pressureIter k D g d S h sigma 0
      = pressure k d sigma := by
  unfold pressureIter gapIter widthIter
  grind [relaxIter]

theorem effIter_equal_gains (D g d S sigma : Rat)
    (n : Nat) :
    effGap (gapIter D g d n) (widthIter S g sigma n)
        - (D + S)
      = powR (1 - g) n * ((d + sigma) - (D + S)) := by
  rw [effIter_deviation]
  grind

theorem effIter_equal_gains_step (D g d S sigma : Rat)
    (n : Nat) :
    effGap (gapIter D g d (n + 1))
          (widthIter S g sigma (n + 1)) - (D + S)
      = (1 - g) * (effGap (gapIter D g d n)
          (widthIter S g sigma n) - (D + S)) := by
  rw [effIter_equal_gains, effIter_equal_gains,
    powR_succ]
  grind

/-- Closed forms for the independent gap and width updates and the resulting
rational pressure quotient. Its physical interpretation requires admissible
separation and width at the step. At equal gains the effective deviation
multiplies by one minus the gain each step. -/
theorem evolution_closed_form
    (k D g d S h sigma : Rat) (n : Nat) :
    gapIter D g d n
        = D + powR (1 - g) n * (d - D)
      ∧ widthIter S h sigma n
        = S + powR (1 - h) n * (sigma - S)
      ∧ effGap (gapIter D g d n) (widthIter S h sigma n)
        = (D + S) + powR (1 - g) n * (d - D)
          + powR (1 - h) n * (sigma - S)
      ∧ pressureIter k D g d S h sigma n
        = k / pow4 ((D + S) + powR (1 - g) n * (d - D)
            + powR (1 - h) n * (sigma - S))
      ∧ effGap (gapIter D g d (n + 1))
            (widthIter S g sigma (n + 1)) - (D + S)
        = (1 - g) * (effGap (gapIter D g d n)
            (widthIter S g sigma n) - (D + S)) := by
  exact ⟨gapIter_closed D g d n,
    widthIter_closed S h sigma n,
    effIter_closed D g d S h sigma n,
    pressureIter_exact k D g d S h sigma n,
    effIter_equal_gains_step D g d S sigma n⟩

/-- Main: total deviation over the first `n` steps is
the initial deviation times the exact geometric sum,
which closes in form at nonzero gain. -/
theorem evolution_total_deviation
    (target gain x : Rat) (hg : gain ≠ 0) (n : Nat) :
    deviationSum target gain x n
        = (x - target) * geomSum (1 - gain) n
      ∧ geomSum (1 - gain) n
        = (1 - powR (1 - gain) n) / gain
      ∧ deviationSum target gain x n
        = (x - target)
          * ((1 - powR (1 - gain) n) / gain) := by
  have hsum := geomSum_closed (r := 1 - gain) (by grind) n
  have denominator : (1 : Rat) - (1 - gain) = gain := by grind
  rw [denominator] at hsum
  exact ⟨deviationSum_closed target gain x n, hsum, (deviationSum_closed target gain x n).trans
    (congrArg ((x - target) * ·) hsum)⟩

end

end LeanPool.CasimirInterfaceGap
