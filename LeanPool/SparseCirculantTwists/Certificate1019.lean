/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.CertBounds
public import LeanPool.SparseCirculantTwists.Exact1019
public import LeanPool.SparseCirculantTwists.GadgetTail

/-! # Certificate1019 -/

@[expose] public section

noncomputable section
namespace Twist.Cert
open Gadget

/-- The six positive jumps of the robust construction of degree 12. -/
def digits : Finset ℕ := {3, 9, 10, 30, 100, 303}

private theorem fold_score (p k : ℕ) :
    score 1019 digits p k = score 1019 digits (fold p) k := by
  have hp := Nat.mod_modEq p 1019
  rw [score_congr (by decide : 0 < 1019) hp.symm (Nat.ModEq.refl k)]
  unfold fold
  rcases le_total (p % 1019) (1019 - p % 1019) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  apply Finset.sum_congr rfl
  intro a _
  have he : (↑(a * (1019 - p % 1019) : ℕ) : ZMod 1019) = -(↑(a * (p % 1019) : ℕ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, mul_neg, Nat.cast_mul]
  have hc : Real.cos (angle ((↑(a * (p % 1019) : ℕ)) : ZMod 1019)) =
      Real.cos (angle (-(↑(a * (p % 1019) : ℕ)) : ZMod 1019)) := by
    simpa only [twist, one_mul] using (cos_neg_jump (1 : ZMod 1019) (↑(a * (p % 1019) : ℕ))).symm
  rw [← wave_cast, ← wave_cast 1019 (a * (1019 - p % 1019)), he, hc]

private theorem sum_le (p k : ℕ) :
    score 1019 digits p k * D * D + ↑(total (bot p k)) ≤ (total (top p k) : ℝ) := by
  have he : score 1019 digits p k = term p k 3 + term p k 9 + term p k 10 +
      term p k 30 + term p k 100 + term p k 303 := by
    change (∑ a ∈ digits, term p k a) = _
    norm_num [digits, Finset.sum_insert]
    ring
  rw [he]
  unfold total
  push_cast
  have sd : Seed := seed1019
  linarith only [bound_term sd p k 3, bound_term sd p k 9, bound_term sd p k 10,
    bound_term sd p k 30, bound_term sd p k 100, bound_term sd p k 303]

private theorem half (p : ℕ) (hl : 1 ≤ p) (hu : p ≤ 509) :
    score 1019 digits p (choice p) + 2 * ((↑((9 * choice p) % 1019) : ℝ) / 1019) ^ 2 < 0 := by
  have hw := extract choices (i := p - 1) (by omega)
  rw [Nat.sub_add_cancel hl] at hw
  unfold wins at hw
  simp only [decide_eq_true_eq] at hw
  let k := choice p
  have hw' : (total (top p k) : ℝ) * 1019 ^ 2 + 2 * (↑((9 * k) % 1019): ℝ) ^ 2 * D * D <
      (total (bot p k) : ℝ) * 1019 ^ 2 := by exact_mod_cast hw
  have hD : (0 : ℝ) < D := by norm_num [D]
  change score 1019 digits p k + 2 * ((↑((9 * k) % 1019) : ℝ) / 1019) ^ 2 < 0
  apply lt_of_mul_lt_mul_right _ (mul_nonneg hD.le hD.le)
  linarith only [sum_le p k, hw']

theorem certificate : Robust 1019 9 2 digits := by
  refine ⟨by decide, by norm_num, by decide, by decide, ?_, ?_, ?_⟩
  · intro a ha
    simp only [digits, Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  · norm_num [moment, digits, Finset.sum_insert]
  · intro p hp
    have hm : p % 1019 ≠ 0 := fun e => hp (Nat.dvd_of_mod_eq_zero e)
    refine ⟨choice (fold p), 9 * choice (fold p) % 1019, (Nat.mod_modEq _ _).symm, ?_⟩
    rw [fold_score]
    norm_num only [Nat.cast_ofNat]
    exact half _ (by unfold fold; omega) (by unfold fold; omega)

theorem exact_order : minNoStableDegree 1019 = 12 ∧ g 1019 = 12 := by
  have hc : 12 ∈ costs 1019 := ⟨_, _, _, certificate, by decide⟩
  have hf : minNoStableDegree 1019 ≤ g 1019 := by
    obtain ⟨_, _, _, h, he⟩ := attained (show (costs 1019).Nonempty from ⟨_, hc⟩)
    rw [he]
    exact minimum_le h
  have hu : g 1019 ≤ 12 := Nat.sInf_le hc
  have := lower1019
  omega

theorem powers (m : ℕ) (hm : 0 < m) :
    minNoStableDegree (1019 ^ m) ≤ 12 * m ∧
      ∃ J, Robust (1019 ^ m) (9 ^ m) 2 J ∧ J.card = 6 * m := by
  obtain ⟨J, h, hj⟩ := repeat_block certificate m hm
  have h6 : digits.card = 6 := by decide
  rw [h6] at hj
  refine ⟨(minimum_le h).trans ?_, J, h, by omega⟩
  omega

theorem new_bound : 1 ≤ Filter.liminf degreeLogRatio Filter.atTop ∧
    Filter.liminf degreeLogRatio Filter.atTop ≤ gamma ∧
    gamma ≤ 12 / Real.logb 2 1019 ∧ 12 / Real.logb 2 1019 < 8 / Real.logb 2 101 := by
  have hr : 12 / Real.logb 2 1019 ∈ ratios := by
    refine ⟨1019, ⟨_, _, _, _, certificate, rfl⟩, ?_⟩
    rw [exact_order.2]
    norm_num
  have hb : BddBelow ratios := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b, h, rfl⟩
    obtain ⟨_, _, _, hj, _⟩ := attained h
    exact div_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast hj.base.le))
  refine ⟨reduction.1, reduction.2.1, csInf_le hb hr, ?_⟩
  have h := Real.logb_lt_logb (show (1 : ℝ) < 2 by norm_num)
    (show (0 : ℝ) < (101 : ℝ) ^ 3 by norm_num) (show (101 : ℝ) ^ 3 < (1019 : ℝ) ^ 2 by norm_num)
  rw [Real.logb_pow, Real.logb_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [div_lt_div_iff₀ (Real.logb_pos (by norm_num) (by norm_num))
    (Real.logb_pos (by norm_num) (by norm_num))]
  linarith only [h]

end Twist.Cert
