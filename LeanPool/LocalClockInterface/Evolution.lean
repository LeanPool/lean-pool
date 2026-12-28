/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LocalClockInterface.Basic
import LeanPool.PreparedStability.Dynamics

/-! # Local clock interface: evolution and phase accumulation

Candidate model only. Claims only what Lean proves.
No added numbers: target depth, gain, starting
depth, and step counts are declared inputs. The
effective depth relaxes toward its target at a
declared gain, the squared rate is exact every step,
and the accumulated sum of squared-rate samples has a closed form in
the step count and a geometric sum. Positive samples make the sum increase. Greg D.
Partin's C19 foundation is credited distinctly in
the card and formalization; Partin is not a coauthor
and no C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source.
-/

namespace LeanPool.LocalClockInterface

public section

/-- Relaxation of the effective depth toward a target
at a declared gain, one step at a time. -/
@[expose] def relaxIter (target gain x : Rat) :
    Nat → Rat
  | 0 => x
  | n + 1 => relaxIter target gain x n
      + gain * (target - relaxIter target gain x n)

/-- Geometric sum of the first `n` powers. -/
@[expose] def geomSum (r : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geomSum r n + powR r n

/-- Accumulated squared-rate phase: each step adds
the squared clock rate at the current effective
depth. -/
@[expose] def phase (d0 dStar gain : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => phase d0 dStar gain n
      + (1 - relaxIter dStar gain d0 n)

theorem relaxIter_zero (target gain x : Rat) :
    relaxIter target gain x 0 = x := rfl

theorem relaxIter_succ (target gain x : Rat)
    (n : Nat) :
    relaxIter target gain x (n + 1)
      = relaxIter target gain x n
        + gain * (target
          - relaxIter target gain x n) := rfl

theorem relaxStep_deviation (target gain x : Rat) :
    (x + gain * (target - x)) - target
      = (1 - gain) * (x - target) := by
  grind

private theorem geomPow_eq_powR (ratio : Rat) (n : Nat) :
    PreparedStability.geomPow ratio n = powR ratio n := by
  induction n with
  | zero => rw [PreparedStability.geomPow_zero, powR_zero]
  | succ n ih => rw [PreparedStability.geomPow_succ, powR_succ, ih]

/-- The scalar relaxation runs on the constant-midpoint pairs of the two-site
iteration in `PreparedStability`. -/
private theorem relaxIter_mirror (target gain x : Rat) (n : Nat) :
    (relaxIter target gain x n, 2 * target - relaxIter target gain x n) =
      PreparedStability.relaxIter gain n (x, 2 * target - x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [relaxIter_succ, PreparedStability.relaxIter_succ, ← ih]
    unfold PreparedStability.relaxStep
    apply Prod.ext <;> grind

theorem relaxIter_closed (target gain x : Rat) (n : Nat) :
    relaxIter target gain x n =
      target + powR (1 - gain) n * (x - target) := by
  have h := congrArg Prod.fst (relaxIter_mirror target gain x n)
  rw [PreparedStability.relaxIter_fst, geomPow_eq_powR] at h
  grind

theorem relaxIter_deviation (target gain x : Rat) (n : Nat) :
    relaxIter target gain x n - target = powR (1 - gain) n * (x - target) := by
  rw [relaxIter_closed]
  grind

theorem stable_factor_abs_lt_one {gain : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) :
    absR (1 - gain) < 1 := by
  by_cases h : (0 : Rat) ≤ 1 - gain
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem deviation_abs (target gain x : Rat) (n : Nat) :
    absR (relaxIter target gain x n - target)
      = powR (absR (1 - gain)) n
        * absR (x - target) := by
  rw [relaxIter_deviation, absR_mul, absR_powR]

theorem relaxIter_one (target gain x : Rat) :
    relaxIter target gain x 1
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

theorem relaxIter_target_fixed (target gain : Rat)
    (n : Nat) :
    relaxIter target gain target n = target := by
  have h := relaxIter_closed target gain target n
  grind

theorem powR_one (n : Nat) : powR 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [powR_succ, ih]; grind

theorem relaxIter_gain_zero (target x : Rat)
    (n : Nat) :
    relaxIter target 0 x n = x := by
  have h := relaxIter_closed target 0 x n
  rw [show (1 : Rat) - 0 = 1 by grind, powR_one] at h
  grind

theorem relaxIter_gain_one (target x : Rat) :
    relaxIter target 1 x 1 = target := by
  rw [relaxIter_one]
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

theorem phase_zero (d0 dStar gain : Rat) :
    phase d0 dStar gain 0 = 0 := rfl

theorem phase_succ (d0 dStar gain : Rat) (n : Nat) :
    phase d0 dStar gain (n + 1)
      = phase d0 dStar gain n
        + (1 - relaxIter dStar gain d0 n) := rfl

theorem phase_one (d0 dStar gain : Rat) :
    phase d0 dStar gain 1 = 1 - d0 := by
  rw [phase_succ, phase_zero, relaxIter_zero]
  grind

theorem rateIter_exact (dStar gain d0 : Rat)
    (n : Nat) :
    1 - relaxIter dStar gain d0 n
      = (1 - dStar)
        - powR (1 - gain) n * (d0 - dStar) := by
  have h := relaxIter_closed dStar gain d0 n
  grind

theorem phase_closed (d0 dStar gain : Rat)
    (n : Nat) :
    phase d0 dStar gain n
      = (n : Rat) * (1 - dStar)
        - (d0 - dStar) * geomSum (1 - gain) n := by
  induction n with
  | zero => grind [phase, geomSum]
  | succ k ih =>
    rw [phase_succ, ih, geomSum_succ,
      rateIter_exact]
    have hcast : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [hcast]
    grind

theorem phase_deviation (d0 dStar gain : Rat)
    (n : Nat) :
    phase d0 dStar gain n - (n : Rat) * (1 - dStar)
      = -(d0 - dStar) * geomSum (1 - gain) n := by
  have h := phase_closed d0 dStar gain n
  grind

theorem phase_two_clocks (a b dStar gain : Rat)
    (n : Nat) :
    phase a dStar gain n - phase b dStar gain n
      = -(a - b) * geomSum (1 - gain) n := by
  rw [phase_closed, phase_closed]
  grind

theorem phase_two_targets (d0 t1 t2 gain : Rat)
    (n : Nat) :
    phase d0 t1 gain n - phase d0 t2 gain n
      = (n : Rat) * (t2 - t1)
        + (t1 - t2) * geomSum (1 - gain) n := by
  rw [phase_closed, phase_closed]
  grind

theorem phase_gain_zero (d0 dStar : Rat) (n : Nat) :
    phase d0 dStar 0 n = (n : Rat) * (1 - d0) := by
  rw [phase_closed, show (1 : Rat) - 0 = 1 by grind,
    geomSum_one]
  grind

theorem phase_gain_one (d0 dStar : Rat) (n : Nat) :
    phase d0 dStar 1 (n + 1)
      = (1 - d0) + (n : Rat) * (1 - dStar) := by
  rw [phase_closed, show (1 : Rat) - 1 = 0 by grind,
    geomSum_zero_base]
  have hcast : (((n + 1 : Nat)) : Rat)
      = (n : Rat) + 1 := by simp
  rw [hcast]
  grind

theorem phase_step_pos {d0 dStar gain : Rat}
    {n : Nat} (h : relaxIter dStar gain d0 n < 1) :
    phase d0 dStar gain n
      < phase d0 dStar gain (n + 1) := by
  rw [phase_succ]
  grind

theorem phase_mono_of_rate_pos {d0 dStar gain : Rat}
    (h : ∀ k : Nat, relaxIter dStar gain d0 k < 1)
    {m n : Nat} (hmn : m < n) :
    phase d0 dStar gain m < phase d0 dStar gain n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hm : m = k
    · rw [hm]
      exact phase_step_pos (h k)
    · have hlt := ih (by omega)
      have hstep := phase_step_pos (h k)
      grind

theorem geomSum_gain_closed {gain : Rat}
    (hg : gain ≠ 0) (n : Nat) :
    geomSum (1 - gain) n
      = (1 - powR (1 - gain) n) / gain := by
  have h := geomSum_closed
    (show (1 : Rat) - gain ≠ 1 by grind) n
  have e : (1 : Rat) - (1 - gain) = gain := by grind
  rw [e] at h
  exact h

/-- The scalar evolution specializes `PreparedStability.relaxIter_fst` to the
initial coordinate and its reflection across the target. This gives the exact
depth deviation and squared rate at every step. A start at the target stays fixed. -/
theorem evolution_closed_form
    {u H sigma dStar gain : Rat} (n : Nat) :
    relaxIter dStar gain (effDepth u H sigma) n
        = dStar + powR (1 - gain) n
          * (effDepth u H sigma - dStar)
      ∧ relaxIter dStar gain (effDepth u H sigma) n
          - dStar
        = powR (1 - gain) n
          * (effDepth u H sigma - dStar)
      ∧ 1 - relaxIter dStar gain (effDepth u H sigma) n
        = (1 - dStar) - powR (1 - gain) n
          * (effDepth u H sigma - dStar)
      ∧ relaxIter dStar gain dStar n = dStar
      ∧ rateSq u H sigma
        = 1 - effDepth u H sigma := by
  refine ⟨relaxIter_closed dStar gain _ n,
    relaxIter_deviation dStar gain _ n,
    rateIter_exact dStar gain _ n,
    relaxIter_target_fixed dStar gain n, rfl⟩

/-- Main: phase accumulation is exact. Accumulated
squared-rate phase is the step count times the target
rate minus the starting deviation times a geometric
sum; two clocks at one target differ by exactly the
starting depth gap times that sum; frozen gain and
unit gain phases are exact. -/
theorem phase_accumulation
    {a b dStar gain : Rat} (n : Nat) :
    phase a dStar gain n
        = (n : Rat) * (1 - dStar)
          - (a - dStar) * geomSum (1 - gain) n
      ∧ phase a dStar gain n - phase b dStar gain n
        = -(a - b) * geomSum (1 - gain) n
      ∧ phase a dStar 0 n = (n : Rat) * (1 - a)
      ∧ phase a dStar 1 (n + 1)
        = (1 - a) + (n : Rat) * (1 - dStar)
      ∧ phase a dStar gain (n + 1)
        = phase a dStar gain n
          + (1 - relaxIter dStar gain a n) := by
  refine ⟨phase_closed a dStar gain n,
    phase_two_clocks a b dStar gain n,
    phase_gain_zero a dStar n,
    phase_gain_one a dStar n,
    phase_succ a dStar gain n⟩
