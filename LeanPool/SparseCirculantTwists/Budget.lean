/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerDefs
public import LeanPool.SparseCirculantTwists.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Budget -/

@[expose] public section

noncomputable section
namespace Twist.Lower
open Real
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem rho_nn (y : ZMod n) : 0 ≤ rho y := by unfold rho; positivity

theorem rho_half (y : ZMod n) : rho y ≤ 1 / 2 := by
  rw [rho, div_le_iff₀ (show (0 : ℝ) < n by exact_mod_cast NeZero.pos n)]
  have : (2 : ℝ) * (min y.val (n - y.val) : ℕ) ≤ n := by
    exact_mod_cast (show 2 * min y.val (n - y.val) ≤ n by omega)
  linarith

theorem cos_rho (y : ZMod n) : cos (2 * π * rho y) = cos (angle y) := by
  unfold rho angle
  rcases le_total y.val (n - y.val) with h|h
  · rw [min_eq_left h, ← mul_div_assoc]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [min_eq_right h, Nat.cast_sub (ZMod.val_lt y).le,
      show 2 * π * (((n : ℝ) - y.val) / n) = 2 * π - 2 * π * y.val / n by field_simp,
      Real.cos_two_pi_sub]

/-- The loss beyond a quarter-turn is at most 2π times the excess width. -/
theorem tent_le_cos {t ε : ℝ} (he : 0 < ε) (ht : t = 1 / 4 + ε)
    {y : ZMod n} (hy : 0 < tent t y) :
    tent t y ≤ cos (angle y) + (32 / 5) * ε := by
  have ht0 : 0 < t := by linarith
  unfold tent at *
  rw [max_eq_left (by exact (show 0 < 1 - rho y / t by simpa using hy).le)]
  have hy0 : 0 ≤ rho y / t := div_nonneg (rho_nn y) ht0.le
  have h1 : 1 - rho y / t ≤ 4 * (t - rho y) := by
    have h : 0 < 1 - rho y / t := by simpa using hy
    have hz : 4 * t * (1 - rho y / t) = 4 * (t - rho y) := by field_simp
    nlinarith
  rw [← cos_rho, ← Real.sin_pi_div_two_sub]
  have hp := Real.pi_pos
  have hp' := Real.pi_lt_d2
  have hy' := mul_nonneg Real.pi_pos.le (rho_nn y)
  rcases le_total (rho y) (1 / 4) with h|h
  · have hx : 0 ≤ π / 2 - 2 * π * rho y := by nlinarith
    have hu := Real.mul_le_sin hx (by linarith)
    rw [show 2 / π * (π / 2 - 2 * π * rho y) = 1 - 4 * rho y by field_simp;ring] at hu
    linarith
  · have hx : 0 ≤ -(π / 2 - 2 * π * rho y) := by nlinarith
    have hu := Real.sin_le hx
    rw [Real.sin_neg] at hu
    have hlt : rho y < t := by
      have hx' : 0 < 1 - rho y / t := by simpa using hy
      exact (div_lt_one ht0).mp (by linarith)
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ 2 * π - 4 by linarith [Real.pi_gt_three])
      (sub_nonneg.mpr hlt.le),
      mul_nonneg (show 0 ≤ 32 / 5 - 2 * π by linarith) he.le]

/-- Every sufficiently distant coordinate gives a large mode weight. -/
theorem chord_lower (y : ZMod n) :
    8 * (rho y) ^ 2 ≤ 1 - cos (angle y) := by
  rw [← cos_rho, mul_assoc]
  have hu := Real.mul_le_sin (x:=π * rho y) (mul_nonneg pi_pos.le (rho_nn y))
    (by nlinarith [rho_half y, pi_pos])
  rw [show 2 / π * (π * rho y) = 2 * rho y by field_simp] at hu
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (π * rho y), rho_nn y]

/-- A simultaneous bound on all nonpositive modes once the number of
coordinates with small kernel factor has been bounded. -/
theorem budget_of_mode {ι : Type} (s : Finset ι) (w : ι → ℝ) (f : ι → ZMod n)
    {t ε C : ℝ} (he : 0 < ε) (ht : t = 1 / 4 + ε) (heC : ε * s.card = C)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 2) (hf : ∀ i ∈ s, 0 < tent t (f i))
    (hsmall : ((s.filter fun i => tent t (f i) ≤ 40 * ε).card : ℝ) ≤ 640 * C)
    (hbad : ∑ i ∈ s, w i * cos (angle (f i)) ≤ 0) :
    (∑ i ∈ s, w i * tent t (f i)) ≤ 10240 * C ^ 2 / s.card := by
  classical
  let L := s.filter fun i => tent t (f i) ≤ 40 * ε
  let X := ∑ i ∈ s, w i * tent t (f i)
  let B := ∑ i ∈ s, w i
  have hx : X ≤ (32 / 5) * ε * B := by
    have h := Finset.sum_le_sum (s:=s) (fun i hi =>
      mul_le_mul_of_nonneg_left (tent_le_cos he ht (hf i hi)) (hw i hi).1)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    unfold X B
    linarith
  have hl : (∑ i ∈ L, w i) ≤ 1280 * C := by
    calc
      _ ≤ ∑ _i ∈ L, (2 : ℝ) := Finset.sum_le_sum fun i hi =>
        (hw i (Finset.mem_filter.mp hi).1).2
      _ = (L.card : ℝ) * 2 := by simp
      _ ≤ _ := by change (L.card : ℝ) ≤ _ at hsmall; linarith
  have hl' : 40 * ε * (B-∑ i ∈ L, w i) ≤ X := by
    unfold B X
    rw [← Finset.sum_sdiff_eq_sub (show L ⊆ s from Finset.filter_subset _ _)]
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset (t:=L)) fun i hi _ => mul_nonneg (hw i hi).1 (hf i hi).le)
    obtain ⟨his, hin⟩ := Finset.mem_sdiff.mp hi
    have hs : 40 * ε < tent t (f i) := lt_of_not_ge fun h => hin (Finset.mem_filter.mpr ⟨his, h⟩)
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hs.le (hw i his).1)
  have hC : 0 ≤ C := heC ▸ mul_nonneg he.le (Nat.cast_nonneg _)
  have hB : B ≤ 1600 * C := by
    apply le_of_mul_le_mul_left _ he
    nlinarith [mul_le_mul_of_nonneg_left hl he.le, mul_nonneg he.le hC]
  by_cases hs : s.card = 0
  · simp [Finset.card_eq_zero.mp hs]
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hs : (0 : ℝ) < s.card)).mpr
  calc
    _ ≤ ((32 / 5) * ε * (1600 * C)) * s.card :=
      mul_le_mul_of_nonneg_right (hx.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
        (Nat.cast_nonneg _)
    _ = 10240 * C ^ 2 := by rw [← heC]; ring

end Twist.Lower
