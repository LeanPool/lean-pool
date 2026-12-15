/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic

/-! Secant bounds and supporting slopes for a scalar effect optimisation with a cost bound. -/

@[expose] public section

open Set

namespace C149ScalarDuality

/-- Interpolation at the constrained cost compares every left and right secant. -/
theorem secant_cross_bound {S : Set (ℝ × ℝ)} (hS : Convex ℝ S)
    {xi py : ℝ}
    (hopt : ∀ z ∈ S, z.1 ≤ xi → z.2 ≤ py)
    {q r : ℝ × ℝ} (hq : q ∈ S) (hr : r ∈ S)
    (hq_lt : q.1 < xi) (hr_gt : xi < r.1) :
    (r.2 - py) * (xi - q.1) ≤ (py - q.2) * (r.1 - xi) := by
  let d := r.1 - q.1
  have hd : 0 < d := by dsimp [d]; linarith
  let a := (r.1 - xi) / d
  let b := (xi - q.1) / d
  have ha : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hb : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hab : a + b = 1 := by
    dsimp [a, b, d]
    field_simp [show r.1 - q.1 ≠ 0 by linarith]
    ring
  have hm : a • q + b • r ∈ S := hS hq hr ha hb hab
  have hc : (a • q + b • r).1 ≤ xi := by
    change a * q.1 + b * r.1 ≤ xi
    have heq : a * q.1 + b * r.1 = xi := by
      dsimp [a, b, d]
      field_simp [show r.1 - q.1 ≠ 0 by linarith]
      ring
    exact heq.le
  have hy := hopt _ hm hc
  change a * q.2 + b * r.2 ≤ py at hy
  have hmul := mul_le_mul_of_nonneg_right hy hd.le
  have ha_eq : a * d = r.1 - xi := by dsimp [a]; exact div_mul_cancel₀ _ hd.ne'
  have hb_eq : b * d = xi - q.1 := by dsimp [b]; exact div_mul_cancel₀ _ hd.ne'
  have hscaled : q.2 * (r.1 - xi) + r.2 * (xi - q.1) ≤ py * d := by
    calc
      q.2 * (r.1 - xi) + r.2 * (xi - q.1) = (a * q.2 + b * r.2) * d := by
        rw [← ha_eq, ← hb_eq]
        ring
      _ ≤ py * d := hmul
  dsimp [d] at hscaled
  nlinarith

/-- A constrained optimum of a convex payoff set has a scalar supporting multiplier.
The payoff bounds supply a multiplier in `[0,1]`, including at budget zero.
No closedness or compactness is required when an optimizer is supplied. -/
theorem exists_supporting_multiplier {S : Set (ℝ × ℝ)}
    (hS : Convex ℝ S) (hzero : (0, 0) ∈ S)
    (hpay : ∀ q ∈ S, 0 ≤ q.2 ∧ q.2 ≤ q.1)
    {xi : ℝ} (hxi : 0 ≤ xi) {p : ℝ × ℝ} (hp : p ∈ S)
    (hp_cost : p.1 ≤ xi)
    (hopt : ∀ q ∈ S, q.1 ≤ xi → q.2 ≤ p.2) :
    ∃ lam : ℝ, lam ∈ Icc 0 1 ∧ lam * (xi - p.1) = 0 ∧
      ∀ q ∈ S, q.2 - lam * q.1 ≤ p.2 - lam * p.1 := by
  have hp_bounds := hpay p hp
  by_cases hxi_zero : xi = 0
  · have hp_x : p.1 = 0 := by linarith
    have hp_y : p.2 = 0 := by linarith
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · simp [hxi_zero, hp_x]
    · intro q hq
      have hq_bounds := hpay q hq
      simp only [one_mul, hp_x, hp_y, sub_zero]
      linarith
  have hxi_pos : 0 < xi := lt_of_le_of_ne hxi (Ne.symm hxi_zero)
  by_cases hp_lt : p.1 < xi
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, by simp, ?_⟩
    intro q hq
    simp only [zero_mul, sub_zero]
    by_cases hq_le : q.1 ≤ xi
    · exact hopt q hq hq_le
    · have hq_gt : xi < q.1 := lt_of_not_ge hq_le
      have hcross := secant_cross_bound hS hopt hp hq hp_lt hq_gt
      have hdelta : 0 < xi - p.1 := by linarith
      nlinarith
  have hp_eq : p.1 = xi := le_antisymm hp_cost (le_of_not_gt hp_lt)
  let T : Set ℝ := {s | s = 0 ∨ ∃ r ∈ S, xi < r.1 ∧ s = (r.2 - p.2) / (r.1 - xi)}
  have hTzero : 0 ∈ T := Or.inl rfl
  have hTnonempty : T.Nonempty := ⟨0, hTzero⟩
  have hright_bound : ∀ r ∈ S, xi < r.1 → (r.2 - p.2) / (r.1 - xi) ≤ p.2 / xi := by
    intro r hr hr_gt
    have hcross := secant_cross_bound hS hopt hzero hr hxi_pos hr_gt
    change (r.2 - p.2) * (xi - 0) ≤ (p.2 - 0) * (r.1 - xi) at hcross
    apply (div_le_div_iff₀ (by linarith : 0 < r.1 - xi) hxi_pos).2
    simpa using hcross
  have hratio_nonneg : 0 ≤ p.2 / xi := div_nonneg hp_bounds.1 hxi
  have hratio_le_one : p.2 / xi ≤ 1 := (div_le_one hxi_pos).2 (by linarith)
  have hTupper : ∀ s ∈ T, s ≤ p.2 / xi := by
    intro s hs
    rcases hs with rfl | ⟨r, hr, hr_gt, rfl⟩
    · exact hratio_nonneg
    · exact hright_bound r hr hr_gt
  have hTbdd : BddAbove T := ⟨p.2 / xi, hTupper⟩
  let lam := sSup T
  have hlam_nonneg : 0 ≤ lam := le_csSup hTbdd hTzero
  have hlam_upper : lam ≤ p.2 / xi := csSup_le hTnonempty hTupper
  have hlam_le_one : lam ≤ 1 := hlam_upper.trans hratio_le_one
  refine ⟨lam, ⟨hlam_nonneg, hlam_le_one⟩, ?_, ?_⟩
  · simp [hp_eq]
  · intro q hq
    rcases lt_trichotomy q.1 xi with hq_lt | hq_eq | hq_gt
    · have hqy : q.2 ≤ p.2 := hopt q hq hq_lt.le
      have hleft_nonneg : 0 ≤ (p.2 - q.2) / (xi - q.1) :=
        div_nonneg (by linarith) (by linarith)
      have hleft_upper : ∀ s ∈ T, s ≤ (p.2 - q.2) / (xi - q.1) := by
        intro s hs
        rcases hs with rfl | ⟨r, hr, hr_gt, rfl⟩
        · exact hleft_nonneg
        · have hcross := secant_cross_bound hS hopt hq hr hq_lt hr_gt
          exact (div_le_div_iff₀ (by linarith : 0 < r.1 - xi)
            (by linarith : 0 < xi - q.1)).2 hcross
      have hlam_left : lam ≤ (p.2 - q.2) / (xi - q.1) := csSup_le hTnonempty hleft_upper
      have hmul : lam * (xi - q.1) ≤ p.2 - q.2 :=
        (le_div_iff₀ (by linarith : 0 < xi - q.1)).1 hlam_left
      rw [hp_eq]
      nlinarith
    · have hqy : q.2 ≤ p.2 := hopt q hq hq_eq.le
      rw [hp_eq, hq_eq]
      linarith
    · have hmem : (q.2 - p.2) / (q.1 - xi) ∈ T := Or.inr ⟨q, hq, hq_gt, rfl⟩
      have hle : (q.2 - p.2) / (q.1 - xi) ≤ lam := le_csSup hTbdd hmem
      have hmul : q.2 - p.2 ≤ lam * (q.1 - xi) :=
        (div_le_iff₀ (by linarith : 0 < q.1 - xi)).1 hle
      rw [hp_eq]
      nlinarith


end C149ScalarDuality
