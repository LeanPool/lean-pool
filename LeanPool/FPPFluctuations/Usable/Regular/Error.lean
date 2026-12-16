/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Exp.Defs
public import Mathlib.Algebra.BigOperators.Intervals
import LeanPool.FPPFluctuations.Ratio.Iterate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.SuccPred

/-! The geometric sum of the allowed annular errors in (annsum). -/

public section

open IsotropicVariance.Paper FPPFluctuations.Exp FPPFluctuations.Record
open scoped BigOperators

namespace FPPFluctuations.Usable

universe u

private theorem sum_annular_weights_le {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    {J L : ℕ} (hL : (2 : ℝ) ^ L ≤ R) :
    ∑ j ∈ Finset.Icc J L, ((2 : ℝ) ^ j / R) ^ α ≤ (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) := by
  let w (j : ℕ) := ((2 : ℝ) ^ j / R) ^ α
  let b := (2 : ℝ) ^ α
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hα
  have hrec (j : ℕ) : w (j + 1) = b * w j := by
    dsimp only [w, b]
    rw [pow_succ', mul_div_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  change ∑ j ∈ Finset.Icc J L, w j ≤ b / (b - 1)
  by_cases hJL : J ≤ L
  · have hJ : J ≤ L + 1 := hJL.trans (Nat.le_succ _)
    have hI : Finset.Ico J (L + 1) = Finset.Icc J L := Finset.Ico_succ_right_eq_Icc J L
    have hsum : (b - 1) * (∑ j ∈ Finset.Icc J L, w j) = w (L + 1) - w J := by
      rw [← hI, Finset.mul_sum, ← Finset.sum_Ico_sub w hJ]
      exact Finset.sum_congr rfl fun j _ => by rw [hrec]; ring
    have hlast : w L ≤ 1 := by
      dsimp only [w]
      rw [← Real.one_rpow α]
      exact Real.rpow_le_rpow (by positivity) ((div_le_one hR).mpr hL) hα.le
    have hlast' : w (L + 1) ≤ b := by
      rw [hrec]
      exact mul_le_of_le_one_right (zero_le_one.trans hb.le) hlast
    apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
    rw [mul_comm, hsum]
    exact (sub_le_self _ (hw J)).trans hlast'
  · rw [Finset.Icc_eq_empty hJL, Finset.sum_empty]
    exact div_nonneg (zero_le_one.trans hb.le) (sub_nonneg.mpr hb.le)

private theorem annular_error_le_weight (X : Setting.{u} 1)
    {k r t ν : ℝ} (hk : 0 < k) (hr : k ≤ r) (ht : r / k ≤ t) (hν : 0 ≤ ν) :
    ν * (k * t / r) ^ (rhoExp / 2) * (k * envelope X (r / k)) ≤
      (r / (k * t)) ^ (rhoExp / 2) * (ν * (k * envelope X t)) := by
  have hrk : 1 ≤ r / k := (one_le_div hk).mpr hr
  have hr₀ : 0 < r := hk.trans_le hr
  have ht₀ : 0 < t := zero_lt_one.trans_le (hrk.trans ht)
  let q := r / (k * t)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqinv : q⁻¹ = k * t / r := inv_div _ _
  have hratio : t / (r / k) = q⁻¹ := by rw [hqinv]; rw [div_div_eq_mul_div, mul_comm t]
  have h := Ratio.rpow_mul_envelope_le X hrk ht
  rw [hratio] at h
  have hp : q ^ (rhoExp / 2) * q⁻¹ ^ rhoExp = (q⁻¹) ^ (rhoExp / 2) := by
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hq, ← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [← hqinv, ← hp]
  calc
    _ = q ^ (rhoExp / 2) * (ν * (k * (q⁻¹ ^ rhoExp * envelope X (r / k)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hk.le) hν)
      (Real.rpow_nonneg hq.le _)

/-- Bound (annsum) by one geometric series, using the envelope at the outer scale for
the lower-growth comparison and the upper-growth bound once at the end. -/
theorem exists_annular_error_constant (X : Setting.{u} 1) {C D : ℝ}
    (hC : 0 < C) (hgrowth : EnvelopeGrowth X C) (hD : 1 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ {k s ν : ℝ}, 0 < k → 1 ≤ s → 0 ≤ ν → ∀ {J L : ℕ},
      k ≤ (2 : ℝ) ^ J → (2 : ℝ) ^ L ≤ D * (k * s) →
      ∑ j ∈ Finset.Icc J L,
        ν * (D * (k * s) / 2 ^ j) ^ (rhoExp / 2) * (k * envelope X (2 ^ j / k)) ≤
          B * ν * (k * envelope X s) := by
  let α := rhoExp / 2
  let b := (2 : ℝ) ^ α
  let β : ℝ := 7 / 10
  have hα : 0 < α := by norm_num [α, rhoExp]
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hα
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  let B := b / (b - 1) * (C * D ^ β)
  have hB : 0 < B := mul_pos (div_pos (zero_lt_one.trans hb) (sub_pos.mpr hb))
    (mul_pos hC (Real.rpow_pos_of_pos hD₀ _))
  refine ⟨B, hB, ?_⟩
  intro k s ν hk hs hν J L hJ hL
  let R := D * (k * s)
  let t := D * s
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have ht : s ≤ t := le_mul_of_one_le_left hs₀.le hD
  have hR : 0 < R := by dsimp [R]; positivity
  have hRt : R = k * t := by dsimp [R, t]; ring
  have hupper := hgrowth s t hs ht
  have hratio : t / s = D := mul_div_cancel_right₀ D hs₀.ne'
  rw [hratio] at hupper
  have henv : 0 ≤ envelope X s := by
    unfold envelope
    exact mul_nonneg (Real.rpow_nonneg hs₀.le _) (zero_le_one.trans (le_max_left _ _))
  have hconst : 0 ≤ ν * (k * (C * D ^ β * envelope X s)) := by positivity
  change ∑ j ∈ Finset.Icc J L, ν * (R / 2 ^ j) ^ α * (k * envelope X (2 ^ j / k)) ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.Icc J L, ((2 : ℝ) ^ j / R) ^ α *
        (ν * (k * (C * D ^ β * envelope X s))) := by
      apply Finset.sum_le_sum
      intro j hj
      have ⟨hJj, hjL⟩ := Finset.mem_Icc.mp hj
      have hj₁ := hJ.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hJj)
      have hj₂ : (2 : ℝ) ^ j / k ≤ t := (div_le_iff₀ hk).mpr <| by
        rw [mul_comm t k, ← hRt]
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjL).trans hL
      rw [hRt]
      exact (annular_error_le_weight X hk hj₁ hj₂ hν).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hupper hk.le) hν)
          (Real.rpow_nonneg (by positivity) _))
    _ = (∑ j ∈ Finset.Icc J L, ((2 : ℝ) ^ j / R) ^ α) *
        (ν * (k * (C * D ^ β * envelope X s))) := by rw [Finset.sum_mul]
    _ ≤ (b / (b - 1)) * (ν * (k * (C * D ^ β * envelope X s))) :=
      mul_le_mul_of_nonneg_right (sum_annular_weights_le hR hα hL) hconst
    _ = _ := by dsimp [B]; ring

end FPPFluctuations.Usable
