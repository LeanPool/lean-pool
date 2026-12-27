/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LocalClockInterface.Basic
public import LeanPool.LocalClockInterface.Evolution

/-! # Local clock interface: attainment

Candidate model only. Claims only what Lean proves.
No added numbers: gains, targets, tolerances, and
drives are declared inputs. Stable gains attain
every tolerance for effective depth and squared rate
at a common step; exact finite arrival only from the
target or unit gain; driven width, depth, gain, and
phase targets are attained uniquely. Greg D.
Partin's C19 foundation is credited distinctly in
the card and formalization; Partin is not a coauthor
and no C19 result is used. Background: Joseph Bolle,
Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0,
distinct from this Apache-2.0 source.
-/

namespace LeanPool.LocalClockInterface

public section

theorem powR_mul_lt_of_tendsto {r C eps : Rat}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (heps : 0 < eps) :
    ∃ n : Nat, powR r n * C < eps := by
  obtain ⟨n, hn⟩ := powR_tendsto_zero hr0 hr1
    (show (0 : Rat) < eps / (C + 1) from
      div_pos_of_pos_of_pos heps (by grind))
  refine ⟨n, ?_⟩
  have hp := powR_nonneg hr0 n
  have hmul := Rat.mul_lt_mul_of_pos_right hn
    (show (0 : Rat) < C + 1 by grind)
  have e : eps / (C + 1) * (C + 1) = eps := by
    have hne : C + 1 ≠ 0 := by grind
    exact Rat.div_mul_cancel hne
  have hle : powR r n * C ≤ powR r n * (C + 1) := by
    have h := Rat.mul_le_mul_of_nonneg_left
      (show C ≤ C + 1 by grind) hp
    grind
  grind

theorem stable_factor_abs_lt_one {gain : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) :
    absR (1 - gain) < 1 := by
  by_cases h : (0 : Rat) ≤ 1 - gain
  · rw [absR_of_nonneg h]; grind
  · rw [absR_of_nonpos (by grind)]; grind

theorem deviation_tolerance {target gain x eps : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) (heps : 0 < eps) :
    ∃ n : Nat,
      absR (relaxIter target gain x n - target)
        < eps := by
  obtain ⟨n, hn⟩ := powR_mul_lt_of_tendsto
    (absR_nonneg (1 - gain))
    (stable_factor_abs_lt_one h0 h2)
    (absR_nonneg (x - target)) heps
  exact ⟨n, by rw [deviation_abs]; exact hn⟩

theorem deviation_tolerance_later
    {target gain x eps : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) {n : Nat}
    (hn : absR (relaxIter target gain x n - target)
      < eps) (m : Nat) :
    absR (relaxIter target gain x (n + m) - target)
      < eps := by
  rw [deviation_abs] at hn ⊢
  have hr0 : (0 : Rat) ≤ absR (1 - gain) :=
    absR_nonneg _
  have hr1 : absR (1 - gain) ≤ 1 := by
    have h := stable_factor_abs_lt_one h0 h2
    grind
  have hle := powR_le_of_le_add hr0 hr1 n m
  have hC : (0 : Rat) ≤ absR (x - target) :=
    absR_nonneg _
  have hmul := Rat.mul_le_mul_of_nonneg_right hle hC
  grind

theorem rate_deviation_abs (dStar gain d0 : Rat)
    (n : Nat) :
    absR ((1 - relaxIter dStar gain d0 n)
        - (1 - dStar))
      = absR (relaxIter dStar gain d0 n - dStar) := by
  have e : (1 - relaxIter dStar gain d0 n)
        - (1 - dStar)
      = -(relaxIter dStar gain d0 n - dStar) := by
    grind
  rw [e, absR_neg]

/-- Main: stable gains attain every declared
tolerance for effective depth and squared rate at
one common step count, and stay within tolerance at
every later step. -/
theorem tolerance_attainment
    {dStar gain d0 eps : Rat} (h0 : 0 < gain)
    (h2 : gain < 2) (heps : 0 < eps) :
    ∃ n : Nat,
      absR (relaxIter dStar gain d0 n - dStar) < eps
      ∧ absR ((1 - relaxIter dStar gain d0 n)
          - (1 - dStar)) < eps
      ∧ ∀ m : Nat,
        absR (relaxIter dStar gain d0 (n + m) - dStar)
          < eps := by
  obtain ⟨n, hn⟩ := deviation_tolerance h0 h2 heps
  refine ⟨n, hn, ?_, fun m =>
    deviation_tolerance_later h0 h2 hn m⟩
  rw [rate_deviation_abs]
  exact hn

/-- Main: exact arrival at the target depth after
positive steps iff unit gain or starting at the
target; unit gain arrives in one step, target start
never moves. -/
theorem finite_arrival_obstruction
    {target gain x : Rat} {n : Nat} (hn : 0 < n) :
    (relaxIter target gain x n = target
      ↔ gain = 1 ∨ x = target)
    ∧ relaxIter target 1 x 1 = target
    ∧ relaxIter target gain target n = target := by
  refine ⟨?_, relaxIter_gain_one target x,
    relaxIter_target_fixed target gain n⟩
  constructor
  · intro h
    have hdev := relaxIter_deviation target gain x n
    rw [h] at hdev
    have hprod : powR (1 - gain) n * (x - target)
        = 0 := by grind
    cases Rat.mul_eq_zero.mp hprod with
    | inl h1 =>
      left
      have h2 := (powR_eq_zero_iff hn).mp h1
      grind
    | inr h1 =>
      right
      grind
  · intro h
    cases h with
    | inl h1 =>
      rw [h1]
      have hdev := relaxIter_deviation target 1 x n
      have hpow : powR (1 - (1 : Rat)) n = 0 := by
        cases n with
        | zero => omega
        | succ k => grind [powR]
      grind
    | inr h1 =>
      rw [h1]
      exact relaxIter_target_fixed target gain n

theorem driven_gain_unique {target x y : Rat}
    (hx : x ≠ target) :
    ∃ g : Rat, x + g * (target - x) = y
      ∧ ∀ g' : Rat, x + g' * (target - x) = y →
        g' = g := by
  refine ⟨(y - x) / (target - x), ?_, ?_⟩
  · have hne : target - x ≠ 0 := by grind
    grind
  · intro g' hg'
    have hne : target - x ≠ 0 := by grind
    grind

theorem driven_phase_unique {dStar gain target : Rat}
    {n : Nat} (hG : geomSum (1 - gain) n ≠ 0) :
    ∃ a : Rat, phase a dStar gain n = target
      ∧ ∀ a' : Rat, phase a' dStar gain n = target →
        a' = a := by
  refine ⟨dStar
    + ((n : Rat) * (1 - dStar) - target)
      / geomSum (1 - gain) n, ?_, ?_⟩
  · rw [phase_closed]
    grind
  · intro a' ha'
    rw [phase_closed] at ha'
    grind

/-- Main: driven attainment is unique. A declared
width attains any squared-rate target below one at
known depth and scale, a declared depth attains any
squared-rate target at known scale and width, a
declared gain attains any one-step depth target from
off target, and a declared starting depth attains
any phase target when the geometric sum is nonzero,
each uniquely. -/
theorem driven_attainment
    {u H sigma r target dStar gain : Rat} {n : Nat}
    (hu : 0 < u) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hr : r < 1) (hpos : 0 ≤ recoveredSigma u H r)
    (hG : geomSum (1 - gain) n ≠ 0) :
    rateSq u H (recoveredSigma u H r) = r
      ∧ (∀ s : Rat, 0 ≤ s → rateSq u H s = r →
        s = recoveredSigma u H r)
      ∧ rateSq (recoveredDepth H sigma r) H sigma = r
      ∧ (∀ v : Rat,
        rateSq v H sigma = r →
        v = recoveredDepth H sigma r)
      ∧ (∀ x y : Rat, x ≠ dStar →
        ∃ g : Rat, x + g * (dStar - x) = y
          ∧ ∀ g' : Rat,
            x + g' * (dStar - x) = y → g' = g)
      ∧ (∃ a : Rat, phase a dStar gain n = target
        ∧ ∀ a' : Rat,
          phase a' dStar gain n = target → a' = a) := by
  refine ⟨rateSq_recoveredSigma hu hH hr hpos, ?_,
    rateSq_recoveredDepth hH hs, ?_,
    fun x y hx => driven_gain_unique hx,
    driven_phase_unique hG⟩
  · intro s hs' h
    have h1 := recoveredSigma_rateSq hu hH hs'
    rw [h] at h1
    grind
  · intro v h
    have h1 := recoveredDepth_rateSq (u := v) hH hs
    rw [h] at h1
    grind
