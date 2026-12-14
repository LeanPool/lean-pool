/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The hypergeometric mode in Lemma 3.2(3). -/

@[expose] public section

open Finset

namespace IrregularRegular

/-- Unnormalized mass, with `t` marked and `r` unmarked objects. -/
def hyperWeight (t r a c : ℕ) : ℕ := t.choose c * r.choose (a - c)

private theorem hyper_ratio (t r a c : ℕ) (hc : c < a) (ht : c ≤ t)
    (hr : a - c ≤ r) :
    (hyperWeight t r a (c + 1) : ℝ) * ((c : ℝ) + 1) * ((r : ℝ) - a + c + 1) =
      (hyperWeight t r a c : ℝ) * ((t : ℝ) - c) * ((a : ℝ) - c) := by
  have h₁ : (t.choose (c + 1) : ℝ) * ((c : ℝ) + 1) =
      (t.choose c : ℝ) * ((t : ℝ) - c) := by
    exact_mod_cast (Nat.choose_succ_right_eq t c)
  have hsub : a - (c + 1) + 1 = a - c := by omega
  have h₂N := Nat.choose_succ_right_eq r (a - (c + 1))
  have hr' : a - (c + 1) ≤ r := by omega
  have h₂ : (r.choose (a - (c + 1)) : ℝ) * ((r : ℝ) - a + c + 1) =
      (r.choose (a - c) : ℝ) * ((a : ℝ) - c) := by
    have h := congrArg (fun m : ℕ => (m : ℝ)) h₂N
    push_cast [Nat.cast_sub (by omega : c + 1 ≤ a), Nat.cast_sub hr'] at h
    rw [hsub] at h
    linarith only [h]
  unfold hyperWeight
  push_cast
  linear_combination h₁ * ((r.choose (a - (c + 1)) : ℝ) * ((r : ℝ) - a + c + 1)) +
    h₂ * ((t.choose c : ℝ) * ((t : ℝ) - c))

private theorem hyperweight_step (t r a c : ℕ) (hc : c < a) (ht : c ≤ t)
    (hr : a - c ≤ r) :
    (c + 1) * (t + r + 2) ≤ (a + 1) * (t + 1) →
      hyperWeight t r a c ≤ hyperWeight t r a (c + 1) := by
  intro h
  have hR : ((c : ℝ) + 1) * ((t : ℝ) + r + 2) ≤ ((a : ℝ) + 1) * ((t : ℝ) + 1) := by
    exact_mod_cast h
  have hC : (c : ℝ) ≤ a := by exact_mod_cast hc.le
  have hRC : (a : ℝ) - c ≤ r := by
    rw [← Nat.cast_sub hc.le]
    exact_mod_cast hr
  have hfac : 0 < ((c : ℝ) + 1) * ((r : ℝ) - a + c + 1) :=
    mul_pos (by positivity) (by linarith)
  have hcmp : ((c : ℝ) + 1) * ((r : ℝ) - a + c + 1) ≤ ((t : ℝ) - c) * ((a : ℝ) - c) := by
    nlinarith only [hR]
  have hratio := hyper_ratio t r a c hc ht hr
  have hh := mul_le_mul_of_nonneg_left hcmp (show 0 ≤ (hyperWeight t r a c : ℝ) by positivity)
  rw [← mul_assoc, ← mul_assoc, ← hratio, mul_assoc, mul_assoc] at hh
  exact_mod_cast (le_of_mul_le_mul_right hh hfac)

private theorem hyperweight_step_down (t r a c : ℕ) (hc : c < a) (ht : c ≤ t)
    (hr : a - c ≤ r) :
    (a + 1) * (t + 1) ≤ (c + 1) * (t + r + 2) →
      hyperWeight t r a (c + 1) ≤ hyperWeight t r a c := by
  intro h
  have hR : ((a : ℝ) + 1) * ((t : ℝ) + 1) ≤ ((c : ℝ) + 1) * ((t : ℝ) + r + 2) := by
    exact_mod_cast h
  have hC : (c : ℝ) ≤ a := by exact_mod_cast hc.le
  have hRC : (a : ℝ) - c ≤ r := by
    rw [← Nat.cast_sub hc.le]
    exact_mod_cast hr
  have hfac : 0 < ((c : ℝ) + 1) * ((r : ℝ) - a + c + 1) :=
    mul_pos (by positivity) (by linarith)
  have hcmp : ((t : ℝ) - c) * ((a : ℝ) - c) ≤ ((c : ℝ) + 1) * ((r : ℝ) - a + c + 1) := by
    nlinarith only [hR]
  have hratio := hyper_ratio t r a c hc ht hr
  exact_mod_cast (show (hyperWeight t r a (c + 1) : ℝ) ≤ (hyperWeight t r a c : ℝ) from
    le_of_mul_le_mul_right (by
      rw [← mul_assoc, hratio]
      have h' := mul_le_mul_of_nonneg_left hcmp (show 0 ≤ (hyperWeight t r a c : ℝ) by positivity)
      simpa only [← mul_assoc] using h') hfac)

/-- A mode is within one of the mean and carries at least `1/(t+r+1)` of
all `a`-element samples. The probability denominator is `(t+r).choose a`. -/
theorem hypergeometric_mode (t r a : ℕ) (hs : 0 < t + r) (ha : a ≤ t + r) :
    ∃ m : ℕ, m ≤ a ∧ m ≤ t ∧ a - m ≤ r ∧
      |(m : ℝ) - (a : ℝ) * t / ((t + r : ℕ) : ℝ)| ≤ 1 ∧
      (t + r).choose a ≤ (t + r + 1) * hyperWeight t r a m := by
  let N := (a + 1) * (t + 1)
  let D := t + r + 2
  let m := N / D
  have hD : 0 < D := by dsimp [D]; omega
  have hmlo : m * D ≤ N := Nat.div_mul_le_self _ _
  have hmhi : N < (m + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self m)
  have hma : m ≤ a := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    dsimp [N, D]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hmt : m ≤ t := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    dsimp [N, D]
    rw [Nat.mul_comm (a + 1)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hmr : a - m ≤ r := by
    by_cases har : a ≤ r
    · exact (Nat.sub_le _ _).trans har
    have hsub : (a - r) * D ≤ N := by
      have h : (a - r) + r = a := by omega
      have hk : (a - r) ≤ t := by omega
      have h₁ : (a - r) * (r + 1) ≤ (t + 1) * (r + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp [D, N]
      nlinarith only [h, hk, h₁]
    have h' : a - r ≤ m := (Nat.le_div_iff_mul_le hD).2 hsub
    have hh : a ≤ m + r := (Nat.sub_le_iff_le_add (a := a) (b := r) (c := m)).1 h'
    exact (Nat.sub_le_iff_le_add (a := a) (b := m) (c := r)).2 (by simpa [Nat.add_comm] using hh)
  have hnear : |(m : ℝ) - (a : ℝ) * t / ((t + r : ℕ) : ℝ)| ≤ 1 := by
    have hS : (0 : ℝ) < (t : ℝ) + r := by exact_mod_cast hs
    have hDR : 0 < (t : ℝ) + r + 2 := by linarith
    have haR : (a : ℝ) ≤ (t : ℝ) + r := by exact_mod_cast ha
    have h₀ : (m : ℝ) ≤ ((a : ℝ) + 1) * ((t : ℝ) + 1) / ((t : ℝ) + r + 2) := by
      apply (le_div_iff₀ hDR).2
      exact_mod_cast hmlo
    have h₁ : ((a : ℝ) + 1) * ((t : ℝ) + 1) / ((t : ℝ) + r + 2) < (m : ℝ) + 1 := by
      apply (div_lt_iff₀ hDR).2
      exact_mod_cast hmhi
    have hdiff : ((a : ℝ) + 1) * ((t : ℝ) + 1) / ((t : ℝ) + r + 2) -
        (a : ℝ) * t / ((t : ℝ) + r) =
        ((a : ℝ) * r + (t : ℝ) * ((t : ℝ) + r - a) + ((t : ℝ) + r)) /
          (((t : ℝ) + r) * ((t : ℝ) + r + 2)) := by
      field_simp [hS.ne', hDR.ne']
      ring
    have hnum : 0 ≤ (a : ℝ) * r + (t : ℝ) * ((t : ℝ) + r - a) + ((t : ℝ) + r) := by
      exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr
        haR))) hS.le
    have hmax : (a : ℝ) * r + (t : ℝ) * ((t : ℝ) + r - a) + ((t : ℝ) + r) ≤
        ((t : ℝ) + r) * ((t : ℝ) + r + 2) := by
      have h := mul_nonneg (sub_nonneg.mpr haR) (show (0 : ℝ) ≤ r by positivity)
      nlinarith only [h, hS, sq_nonneg (r : ℝ), mul_nonneg (show (0 : ℝ) ≤ a by positivity)
        (show (0 : ℝ) ≤ t by positivity), mul_nonneg (show (0 : ℝ) ≤ r by positivity)
        (show (0 : ℝ) ≤ t by positivity)]
    have hp := mul_pos hS hDR
    have hlow := div_nonneg hnum hp.le
    have hhigh := (div_le_one hp).2 hmax
    rw [← hdiff] at hlow hhigh
    rw [abs_le, Nat.cast_add]
    exact ⟨by linarith only [h₁, hlow], by linarith only [h₀, hhigh]⟩
  refine ⟨m, hma, hmt, hmr, hnear, ?_⟩
  have hg (c : ℕ) (hc : c ≤ a) : hyperWeight t r a c ≤ hyperWeight t r a m := by
    by_cases ht : c ≤ t
    · by_cases hr : a - c ≤ r
      · rcases le_total c m with hcm | hmc
        · have aux (j : ℕ) (hcj : c ≤ j) (hjm : j ≤ m) :
              hyperWeight t r a c ≤ hyperWeight t r a j := by
            induction j with
            | zero =>
              have hcz : c = 0 := Nat.le_zero.mp hcj
              rw [hcz]
            | succ j ih =>
              by_cases he : c = j + 1
              · subst c; rfl
              · refine (ih (by omega) (by omega)).trans (hyperweight_step t r a j
                  (by omega) (by omega) (by omega) ?_)
                exact (Nat.mul_le_mul_right D hjm).trans hmlo
          exact aux m hcm le_rfl
        · have aux (j : ℕ) (hmj : m ≤ j) (hjc : j ≤ c) :
              hyperWeight t r a j ≤ hyperWeight t r a m := by
            induction j with
            | zero =>
              have hmz : m = 0 := Nat.le_zero.mp hmj
              rw [hmz]
            | succ j ih =>
              by_cases he : m = j + 1
              · rw [he]
              · refine (hyperweight_step_down t r a j (by omega) (by omega) (by omega) ?_).trans
                  (ih (by omega) (by omega))
                exact hmhi.le.trans (Nat.mul_le_mul_right D (by omega))
          exact aux c hmc le_rfl
      · have hz := Nat.choose_eq_zero_of_lt (show r < a - c by omega)
        simp [hyperWeight, hz]
    · have hz := Nat.choose_eq_zero_of_lt (show t < c by omega)
      simp [hyperWeight, hz]
  calc
    (t + r).choose a = ∑ c ∈ range (a + 1), hyperWeight t r a c := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rfl
    _ ≤ ∑ _c ∈ range (a + 1), hyperWeight t r a m :=
      sum_le_sum fun c hc => hg c (Nat.le_of_lt_succ (mem_range.mp hc))
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      change (a + 1) * hyperWeight t r a m ≤ (t + r + 1) * hyperWeight t r a m
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ ha)

end IrregularRegular
