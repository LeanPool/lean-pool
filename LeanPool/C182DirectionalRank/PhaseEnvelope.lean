/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Phase Envelope -/

@[expose] public section
noncomputable section

namespace C182FiniteTag

/-- This real-valued form has the printed extended-log value at zero. -/
def nativePhaseEnvelope (R lam : ℝ) : ℝ :=
  1 - Real.log (max (Real.exp (-R)) lam)

theorem nativePhaseEnvelope_zero (R : ℝ) : nativePhaseEnvelope R 0 = 1 + R := by
  rw [nativePhaseEnvelope, max_eq_left (Real.exp_pos _).le, Real.log_exp, sub_neg_eq_add]

theorem nativePhaseEnvelope_pos {R lam : ℝ} (hlam : 0 < lam) :
    nativePhaseEnvelope R lam = 1 + min R (Real.log (1/lam)) := by
  rw [nativePhaseEnvelope, Real.log_div one_ne_zero hlam.ne', Real.log_one, zero_sub]
  by_cases h : lam ≤ Real.exp (-R)
  · rw [max_eq_left h, Real.log_exp, sub_neg_eq_add]
    rw [min_eq_left]
    have h' := (Real.log_le_log_iff hlam (Real.exp_pos (-R))).mpr h
    rw [Real.log_exp] at h'
    linarith only [h']
  · have h' := (Real.log_le_log_iff (Real.exp_pos (-R)) hlam).mpr (le_of_not_ge h)
    rw [Real.log_exp] at h'
    rw [max_eq_right (le_of_not_ge h), min_eq_right (by linarith only [h']), sub_eq_add_neg]

/-- Replacing the unit exponential rate by a fixed positive rate only changes
the upper envelope by a fixed multiplicative constant. -/
theorem nativePhaseEnvelope_rate_upper {C R lam : ℝ}
    (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    nativePhaseEnvelope (C*R) lam ≤ max C 1 * nativePhaseEnvelope R lam := by
  rcases hlam.eq_or_lt with rfl | hlam0
  · rw [nativePhaseEnvelope_zero, nativePhaseEnvelope_zero]
    nlinarith only [le_max_left C (1:ℝ), le_max_right C (1:ℝ),
      mul_nonneg hR (sub_nonneg.mpr (le_max_left C (1:ℝ)))]
  rw [nativePhaseEnvelope_pos hlam0, nativePhaseEnvelope_pos hlam0]
  let L := Real.log (1/lam)
  have l0 : 0 ≤ L := by
    dsimp [L]
    apply Real.log_nonneg
    exact (le_div_iff₀ hlam0).mpr (by simpa only [one_mul] using hlam1)
  let M := max C 1
  have hm : 1 ≤ M := le_max_right _ _
  have hu : min (C*R) L ≤ M * min R L := by
    by_cases hc : R ≤ L
    · rw [min_eq_left hc]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
    · rw [min_eq_right (le_of_not_ge hc)]
      exact (min_le_right _ _).trans (by nlinarith only [mul_nonneg l0 (sub_nonneg.mpr hm)])
  change 1 + min (C*R) L ≤ M * (1 + min R L)
  nlinarith only [hu, hm]

/-- At the phase-transported Rayleigh threshold, the scalar log defect
dominates the printed envelope uniformly in the allowed phase. -/
theorem nativePhaseEnvelope_rate_lower {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R lam : ℝ), 0 ≤ R → 0 ≤ lam → lam ≤ 1/2 →
      let t := lam + (4/3 : ℝ) * Real.exp (-γ*R)
      t ≤ 3/5 → c * nativePhaseEnvelope R lam ≤ t - 1 - Real.log t := by
  let κ := min γ 1
  have hk : 0 < κ := lt_min hγ zero_lt_one
  have hk1 : κ ≤ 1 := min_le_right _ _
  have hkg : κ ≤ γ := min_le_left _ _
  let δ := (3/5 : ℝ) - 1 - Real.log (3/5)
  have hδ : 0 < δ := by
    have hh := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 3/5 by norm_num)
      (show (3/5:ℝ) ≠ 1 by norm_num)
    exact sub_pos.mpr hh
  let M := 1 + Real.log (7/3 : ℝ) + κ
  have hM : 0 < M := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ 7/3 by norm_num)
    dsimp [M]
    linarith only [hl, hk]
  let c := κ / (1 + M / δ)
  have hden : 0 < 1 + M / δ := by positivity
  refine ⟨c, div_pos hk hden, ?_⟩
  intro R lam hR hlam hlam1 t ht
  let b := max (Real.exp (-R)) lam
  have hb : 0 < b := (Real.exp_pos _).trans_le (le_max_left _ _)
  have hb1 : b ≤ 1 := max_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR))
    (hlam1.trans (by norm_num))
  have hlog := Real.log_nonpos hb.le hb1
  have hex := (Real.log_le_log_iff (Real.exp_pos (-R)) hb).mpr (le_max_left _ _)
  rw [Real.log_exp] at hex
  have eγ : Real.exp (-γ*R) ≤ Real.exp (κ * Real.log b) := by
    apply Real.exp_le_exp.mpr
    calc
      -γ*R ≤ -(κ*R) := by
        rw [neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_right hkg hR)
      _ ≤ κ * Real.log b := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left hex hk.le
  have elam : lam ≤ Real.exp (κ * Real.log b) := by
    calc
      lam ≤ b := le_max_right _ _
      _ = Real.exp (Real.log b) := (Real.exp_log hb).symm
      _ ≤ Real.exp (κ * Real.log b) := by
        apply Real.exp_le_exp.mpr
        simpa only [one_mul] using mul_le_mul_of_nonpos_right hk1 hlog
  have ht0 : 0 < t := add_pos_of_nonneg_of_pos hlam (by positivity)
  have htu : t ≤ (7/3 : ℝ) * Real.exp (κ * Real.log b) := by
    dsimp [t]
    linarith only [elam, eγ]
  have hl := (Real.log_le_log_iff ht0 (by positivity)).mpr htu
  rw [Real.log_mul (by norm_num : (7/3:ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hl
  have hbψ : δ ≤ t-1-Real.log t := by
    dsimp [δ]
    have hr : 0 < (3/5:ℝ) / t := div_pos (by norm_num) ht0
    have hj := Real.one_sub_inv_le_log_of_pos hr
    rw [Real.log_div (by norm_num : (3/5:ℝ) ≠ 0) ht0.ne',
      inv_div, div_eq_mul_inv] at hj
    norm_num at hj
    linarith only [hj, ht]
  have hh : κ * nativePhaseEnvelope R lam ≤ (t-1-Real.log t) + M := by
    change κ * (1-Real.log b) ≤ (t-1-Real.log t) + M
    dsimp [M]
    linarith only [hl, ht0.le]
  have hcomp : M ≤ (M / δ) * (t-1-Real.log t) := by
    calc
      M = (M / δ) * δ := (div_mul_cancel₀ M hδ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hbψ (div_nonneg hM.le hδ.le)
  dsimp only [c]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hh, hcomp]

end C182FiniteTag
