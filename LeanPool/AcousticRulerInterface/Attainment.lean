/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AcousticRulerInterface.Basic
public import LeanPool.AcousticRulerInterface.Evolution

/-! # Acoustic ruler interface: attainment

Stable gains attain every declared tolerance for width and apparent angle at a common step; exact
finite arrival only from the target or unit gain; driven width, gain, and starting width targets
are attained uniquely.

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
      absR (widthIter target gain x n - target)
        < eps := by
  obtain ⟨n, hn⟩ := powR_mul_lt_of_tendsto
    (absR_nonneg (1 - gain))
    (stable_factor_abs_lt_one h0 h2)
    (absR_nonneg (x - target)) heps
  exact ⟨n, by rw [deviation_abs]; exact hn⟩

theorem deviation_tolerance_later
    {target gain x eps : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) {n : Nat}
    (hn : absR (widthIter target gain x n - target)
      < eps) (m : Nat) :
    absR (widthIter target gain x (n + m) - target)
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

theorem angle_deviation_abs (r d sStar gain s0 : Rat)
    (n : Nat) (hd : 0 < d) :
    absR (angle r (widthIter sStar gain s0 n) d
        - angle r sStar d)
      = absR (widthIter sStar gain s0 n - sStar) / d := by
  unfold angle
  have hne : d ≠ 0 := by grind
  have e : (r + widthIter sStar gain s0 n) / d
        - (r + sStar) / d
      = (widthIter sStar gain s0 n - sStar) / d := by
    grind
  rw [e]
  by_cases h : (0 : Rat)
      ≤ widthIter sStar gain s0 n - sStar
  · rw [absR_of_nonneg h,
      absR_of_nonneg (div_nonneg_of_nonneg_of_pos h hd)]
  · rw [absR_of_nonpos (a := widthIter sStar gain s0 n - sStar) (by grind),
      absR_of_nonpos (a := (widthIter sStar gain s0 n - sStar) / d)
        (div_nonpos_of_nonpos_of_pos (by grind) hd)]
    rw [neg_div_of_pos (x := widthIter sStar gain s0 n - sStar) hd]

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

theorem driven_accum_unique {r d sStar gain target : Rat}
    {n : Nat} (hd : 0 < d)
    (hG : geomSum (1 - gain) n ≠ 0) :
    ∃ a : Rat, angleAccum r d sStar gain a n = target
      ∧ ∀ a' : Rat,
        angleAccum r d sStar gain a' n = target →
        a' = a := by
  refine ⟨sStar
    + (target - (n : Rat) * ((r + sStar) / d))
      * d / geomSum (1 - gain) n, ?_, ?_⟩
  · rw [angleAccum_closed]
    have hne : d ≠ 0 := by grind
    grind
  · intro a' ha'
    rw [angleAccum_closed] at ha'
    have hne : d ≠ 0 := by grind
    grind

/-- For gain in (0, 2), the signed width and angle deviations enter every positive tolerance
at one common step and remain within tolerance thereafter. -/
theorem tolerance_attainment {r d sStar gain s0 eps : Rat} (hd : 0 < d) (h0 : 0 < gain) (h2 : gain
    < 2) (heps : 0 < eps) :
    ∃ n : Nat, absR (widthIter sStar gain s0 n - sStar) < eps ∧ absR (angle r (widthIter sStar gain
      s0 n) d - angle r sStar d) < eps / d ∧ ∀ m : Nat, absR (widthIter sStar gain s0 (n + m) -
      sStar) < eps := by
  obtain ⟨n, hn⟩ := deviation_tolerance h0 h2 heps
  refine ⟨n, hn, ?_, fun m =>
    deviation_tolerance_later h0 h2 hn m⟩
  rw [angle_deviation_abs r d sStar gain s0 n hd]
  rw [Rat.div_lt_iff hd]
  have e : eps / d * d = eps :=
    Rat.div_mul_cancel (by grind)
  grind
/-- Main: exact arrival after positive steps iff unit gain or target start; unit gain arrives in
one step. -/
theorem finite_arrival_obstruction {target gain x : Rat} (hn : 0 < n) :
    (widthIter target gain x n = target ↔ gain = 1 ∨ x = target) ∧ widthIter target 1 x 1 = target
      ∧ widthIter target gain target n = target := by
  refine ⟨?_, widthIter_gain_one target x,
    widthIter_target_fixed target gain n⟩
  constructor
  · intro h
    have hdev := widthIter_deviation target gain x n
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
      have hdev := widthIter_deviation target 1 x n
      have hpow : powR (1 - (1 : Rat)) n = 0 := by
        cases n with
        | zero => omega
        | succ k => grind
      grind
    | inr h1 =>
      rw [h1]
      exact widthIter_target_fixed target gain n
/-- Main: driven width, gain, and starting width attain angle, one-step, and accumulation targets
uniquely. -/
theorem driven_attainment {r d theta sStar gain target : Rat} (_hr : 0 < r) (hd : 0 < d) (_ht : 0 <
    theta) (hG : geomSum (1 - gain) n ≠ 0) :
    angle r (recoveredWidth r d theta) d = theta ∧ (∀ s : Rat, angle r s d = theta → s =
      recoveredWidth r d theta) ∧ angle r (theta * d - r) d = theta ∧ (∀ x y : Rat, x ≠ sStar → ∃ g
      : Rat, x + g * (sStar - x) = y ∧ ∀ g' : Rat, x + g' * (sStar - x) = y → g' = g) ∧ (∃ a : Rat,
      angleAccum r d sStar gain a n = target ∧ ∀ a' : Rat, angleAccum r d sStar gain a' n = target
      → a' = a) := by
  refine ⟨angle_recoveredWidth hd, ?_,
    angle_recoveredWidth hd, fun x y hx =>
    driven_gain_unique hx,
    driven_accum_unique hd hG⟩
  intro s h
  have h1 := recoveredWidth_angle (r := r) (sigma := s) hd
  rw [h] at h1
  grind

end

end LeanPool.AcousticRulerInterface
