/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Lengths.Box.Window
public import LeanPool.OrdinaryChowla.Law.Quadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Comparison of integer intervals -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Paper.Lengths.Box
open Direct Reverse

variable {j r h H : ℕ} [NeZero h] [NeZero H]

/-- Complex Liouville sign at the translated natural index. -/
def signal (n : ℕ) (x : ℤ) := (L (n + x.toNat) : ℂ)

/-- Liouville block padded by zero to twice its length. -/
def row (H n : ℕ) := padded (2 * H) H (signal n)

omit [NeZero H] in
theorem row_bound (n : ℕ) (x : ZMod (2 * H)) : ‖row H n x‖ ≤ 1 := by
  unfold row padded
  split
  · simp only [signal, Int.toNat_natCast, Complex.norm_real, Real.norm_eq_abs]
    exact Law.abs_L _
  · simp

theorem slice_bound (hj : 0 < j) (hh : h ≤ H) (n : ℕ) (x : ZMod (2 * H)) :
    gowersNorm j (slice h (row H n) x) ≤ blockNorm j h (n + x.val) + loss H h x.val := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hx := x.val_lt
  have hn := blockNorm_nonneg (Nat.succ_pos s) h (n + x.val)
  have hl : 0 ≤ loss H h x.val := by simp only [loss]; split_ifs <;> norm_num
  by_cases he : x.val + h ≤ H ∨ (H ≤ x.val ∧ x.val + h ≤ 2 * H)
  · have heq : slice h (row H n) x = if x.val < H then
        padded (2 * h) h (signal (n + x.val)) else (fun _ => 0) := by
      funext y
      rw [ite_apply]
      simp only [slice, row, padded, signal, Int.toNat_natCast]
      by_cases hy : y.val < h
      · have hy' : (y.val : ZMod (2 * H)).val = y.val := ZMod.val_natCast_of_lt (by omega)
        simp only [ite_eq_left hy, ZMod.val_add_of_lt (a := x) (b := (y.val : ZMod (2 * H)))
          (by omega), hy', Nat.add_assoc]
        split_ifs <;> first | rfl | omega
      · split_ifs <;> rfl
    rw [heq]
    split
    · rw [padded_eq_imageExtension le_rfl]
      apply le_add_of_le_of_nonneg _ hl
      have hw : (Ico 0 (h : ℤ)).Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by
        exact_mod_cast NeZero.pos h⟩⟩
      exact gowersNorm_imageExtension_le_finiteSupport s _ _ hw
        (integerInterval_reflectsPairSums (2 * h) 0 h (by omega)) (signal _)
    · rw [gowersNorm_zero]
      exact add_nonneg hn hl
  have hb : 1 ≤ loss H h x.val := by
    simp only [loss, mem_Ico]
    split_ifs <;> first | omega | norm_num
  refine (gowersNorm_le_one s _ ?_).trans (le_add_of_nonneg_of_le hn hb)
  intro y
  unfold slice padded
  split
  · exact row_bound _ _
  · simp

/-- Loss factor in the box comparison at order `j`. -/
def cost (j : ℕ) : ℝ := (1 / (2 * (j : ℝ))) ^ j * (1 / 2) ^ (2 ^ j)

theorem interval_bound (hj : 2 ≤ j) (hr : 0 < r) (hh : h = j * r) (hH : h ≤ H) (n : ℕ) :
    cost j * blockNorm j H n ^ (2 ^ j) ≤
      (∑ t ∈ range (2 * H), blockNorm j h (n + t)) / (2 * H) + (h : ℝ) / H := by
  have hc : (1 / 2 : ℝ) * blockNorm j H n ≤ gowersNorm j (row H n) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hv := density_mul_norm_le_padded (le_refl (2 * H)) s (signal n)
    rw [show (H : ℝ) / ((2 * H : ℕ) : ℝ) = 1 / 2 by
      have : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
      push_cast
      field_simp] at hv
    exact hv
  rw [cost, mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (blockNorm_nonneg (by omega) H n)) hc _)
      (by positivity)).trans ((finite_bound hj hr hh _ (row_bound n)).trans ?_)
  refine (expect_le_expect fun x _ => slice_bound (by omega : 0 < j) hH n x).trans_eq ?_
  rw [Fintype.expect_eq_sum_div_card, ZMod.card,
    sum_val (N:=2 * H) (fun t => blockNorm j h (n + t) + loss H h t),
    sum_add_distrib, loss_total hH, add_div]
  push_cast
  have : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  field_simp

end Chowla.Paper.Lengths.Box
