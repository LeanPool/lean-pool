/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CasimirInterfaceGap.Basic
public import LeanPool.CasimirInterfaceGap.Evolution

/-! # Casimir interface gap: attainment

Candidate model only. Claims only what Lean proves.
No added numbers: gains, targets, tolerances, and
drives are declared inputs. Stable gains attain
every tolerance for gap, width, and effective gap at
a common step; exact finite arrival only from the
target or unit gain; driven targets are attained
uniquely. Greg D. Partin's C19 foundation is
credited distinctly in the card and formalization;
Partin is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source.
-/

namespace LeanPool.CasimirInterfaceGap

public section

theorem deviation_abs (target gain x : Rat) (n : Nat) :
    absR (relaxIter target gain x n - target)
      = powR (absR (1 - gain)) n * absR (x - target) := by
  rw [relaxIter_deviation, absR_mul, absR_powR]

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
      absR (relaxIter target gain x n - target) < eps := by
  obtain ⟨n, hn⟩ := powR_mul_lt_of_tendsto
    (absR_nonneg (1 - gain))
    (stable_factor_abs_lt_one h0 h2)
    (absR_nonneg (x - target)) heps
  exact ⟨n, by rw [deviation_abs]; exact hn⟩

theorem deviation_tolerance_later {target gain x eps : Rat}
    (h0 : 0 < gain) (h2 : gain < 2) {n : Nat}
    (hn : absR (relaxIter target gain x n - target)
      < eps) (m : Nat) :
    absR (relaxIter target gain x (n + m) - target)
      < eps := by
  rw [deviation_abs] at hn ⊢
  have hr0 : (0 : Rat) ≤ absR (1 - gain) :=
    absR_nonneg _
  have hr1 : absR (1 - gain) ≤ 1 := by
    have := stable_factor_abs_lt_one h0 h2
    grind
  have hle := powR_le_of_le_add hr0 hr1 n m
  have hC : (0 : Rat) ≤ absR (x - target) :=
    absR_nonneg _
  have hmul := Rat.mul_le_mul_of_nonneg_right hle hC
  grind

theorem absR_add_le (a b : Rat) :
    absR (a + b) ≤ absR a + absR b := by
  have h1 := le_absR a
  have h2 := le_absR b
  have h3 := neg_le_absR a
  have h4 := neg_le_absR b
  by_cases hab : (0 : Rat) ≤ a + b
  · rw [absR_of_nonneg hab]; grind
  · rw [absR_of_nonpos (by grind)]; grind

/-- Main: stable gains attain every declared
tolerance for gap, width, and effective gap at one
common step count. -/
theorem tolerance_attainment
    {D g d S h sigma eps : Rat}
    (hg0 : 0 < g) (hg2 : g < 2)
    (hh0 : 0 < h) (hh2 : h < 2) (heps : 0 < eps) :
    ∃ n : Nat,
      absR (gapIter D g d n - D) < eps
      ∧ absR (widthIter S h sigma n - S) < eps
      ∧ absR (effGap (gapIter D g d n)
            (widthIter S h sigma n) - (D + S))
          < eps + eps := by
  obtain ⟨n1, hn1⟩ := deviation_tolerance
    (target := D) (gain := g) (x := d) hg0 hg2 heps
  obtain ⟨n2, hn2⟩ := deviation_tolerance
    (target := S) (gain := h) (x := sigma) hh0 hh2 heps
  refine ⟨n1 + n2, ?_, ?_, ?_⟩
  · unfold gapIter
    exact deviation_tolerance_later hg0 hg2 hn1 n2
  · unfold widthIter
    have hcomm : n1 + n2 = n2 + n1 := by omega
    rw [hcomm]
    exact deviation_tolerance_later hh0 hh2 hn2 n1
  · have hgap : absR (gapIter D g d (n1 + n2) - D)
        < eps := by
      unfold gapIter
      exact deviation_tolerance_later hg0 hg2 hn1 n2
    have hwidth : absR (widthIter S h sigma (n1 + n2)
        - S) < eps := by
      unfold widthIter
      have hcomm : n1 + n2 = n2 + n1 := by omega
      rw [hcomm]
      exact deviation_tolerance_later hh0 hh2 hn2 n1
    have hdev := effIter_deviation D g d S h sigma
      (n1 + n2)
    have hgapdev : gapIter D g d (n1 + n2) - D
        = powR (1 - g) (n1 + n2) * (d - D) :=
      relaxIter_deviation D g d (n1 + n2)
    have hwidthdev : widthIter S h sigma (n1 + n2) - S
        = powR (1 - h) (n1 + n2) * (sigma - S) :=
      relaxIter_deviation S h sigma (n1 + n2)
    have hsum : effGap (gapIter D g d (n1 + n2))
          (widthIter S h sigma (n1 + n2)) - (D + S)
        = (gapIter D g d (n1 + n2) - D)
          + (widthIter S h sigma (n1 + n2) - S) := by
      unfold effGap
      grind
    rw [hsum]
    have htri := absR_add_le
      (gapIter D g d (n1 + n2) - D)
      (widthIter S h sigma (n1 + n2) - S)
    grind

/-- Main: exact arrival at the target after positive
steps iff unit gain or starting at the target; unit
gain arrives in one step, target start never moves. -/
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
      have := (powR_eq_zero_iff hn).mp h1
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

/-- Main: driven attainment is unique. A declared
drive attains any gap target in one step, a declared
coefficient attains any pressure target, a declared
width attains any effective-gap target, and a
declared gain attains any one-step gap target from
off target, each uniquely. -/
theorem driven_attainment
    {target gain x y d sigma P E : Rat}
    (hd : 0 < d) (hs : 0 ≤ sigma) (hx : x ≠ target) :
    (∃ u : Rat, relaxStep target gain x + u = y
      ∧ ∀ u' : Rat, relaxStep target gain x + u' = y
        → u' = u)
    ∧ (∃ k : Rat, pressure k d sigma = P
      ∧ ∀ k' : Rat, pressure k' d sigma = P → k' = k)
    ∧ (∃ s : Rat, effGap d s = E
      ∧ ∀ s' : Rat, effGap d s' = E → s' = s)
    ∧ (∃ g : Rat, relaxStep target g x = y
      ∧ ∀ g' : Rat, relaxStep target g' x = y
        → g' = g) := by
  refine ⟨⟨y - relaxStep target gain x, by grind,
      fun u' hu' => by grind⟩, ?_, ?_, ?_⟩
  · refine ⟨P * pow4 (effGap d sigma), ?_, ?_⟩
    · unfold pressure
      have hp : pow4 (effGap d sigma) ≠ 0 := by
        have := pow4_pos (effGap_pos hd hs)
        grind
      apply cancel_right hp
      rw [Rat.div_mul_cancel hp]
    · intro k' hk'
      unfold pressure at hk'
      have hp : pow4 (effGap d sigma) ≠ 0 := by
        have := pow4_pos (effGap_pos hd hs)
        grind
      have h := Rat.div_mul_cancel (a := k') hp
      grind
  · refine ⟨E - d, by unfold effGap; grind,
      fun s' hs' => by unfold effGap at hs'; grind⟩
  · refine ⟨(y - x) / (target - x), ?_, ?_⟩
    · unfold relaxStep
      have hne : target - x ≠ 0 := by grind
      have h := Rat.div_mul_cancel (a := y - x) hne
      grind
    · intro g' hg'
      unfold relaxStep at hg'
      have hne : target - x ≠ 0 := by grind
      apply cancel_right hne
      have h := Rat.div_mul_cancel (a := y - x) hne
      grind

end
