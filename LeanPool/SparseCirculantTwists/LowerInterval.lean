/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerKernel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Exact triangular kernels on a cyclic grid

For an integral interval length the raw tent is the autocorrelation of a
window. At arbitrary real width, interpolate the two adjacent raw tents.
The interpolated squares of the lengths dominate the square of the width.
-/

@[expose] public section

noncomputable section
namespace Twist.Lower

variable {n : ℕ} [NeZero n]

/-- Indicator of the residues with representative strictly below L. -/
def window (L : ℕ) (x : ZMod n) : ℝ := if x.val < L then 1 else 0

theorem window_sum {L : ℕ} (hL : L ≤ n) : (∑ x : ZMod n, window L x) = L := by
  classical
  have he : (Finset.univ.filter (fun x : ZMod n => x.val < L)).card =
      (Finset.range L).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x _ y _ h
      exact ZMod.val_injective n h
    · intro a ha
      have h := Finset.mem_range.mp ha
      have hv := ZMod.val_natCast_of_lt (h.trans_le hL)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hv]⟩, hv⟩
  simp only [window, ← Finset.sum_filter, Finset.sum_const, he, Finset.card_range,
    nsmul_eq_mul, mul_one]

private theorem window_corr_small {L : ℕ} (hL : 2 * L ≤ n + 1) (x : ZMod n)
    (hx : 2 * x.val ≤ n) :
    corr (window L) x = ((L - x.val : ℕ) : ℝ) := by
  rw [← window_sum (n := n) (show L - x.val ≤ n by omega)]
  refine Finset.sum_congr rfl ?_
  intro z _
  unfold window
  by_cases hz : z.val < L
  · rw [ite_eq_left hz, mul_one, ZMod.val_add_of_lt (show z.val + x.val < n by omega)]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right hz, mul_zero, ite_eq_right (show ¬ z.val < L - x.val by omega)]

/-- The integer overlap formula also covers odd n at the largest short width. -/
theorem window_corr {L : ℕ} (hL : 2 * L ≤ n + 1) (x : ZMod n) :
    corr (window L) x = ((L - min x.val (n - x.val) : ℕ) : ℝ) := by
  by_cases hx : 2 * x.val ≤ n
  · rw [window_corr_small hL x hx, min_eq_left (by omega)]
  have h0 : x ≠ 0 := fun h => hx (by simp [h])
  have hv : (-x).val = n - x.val := by rw [ZMod.neg_val, ite_eq_right h0]
  rw [← corr_neg _ x, window_corr_small hL (-x) (by omega), hv, min_eq_right (by omega)]

theorem centered_window_corr {L : ℕ} (hL : L ≤ n) (x : ZMod n) :
    corr (fun z => window L z - L / (n : ℝ)) x =
      corr (window L) x - (L : ℝ) ^ 2 / n := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hs : (∑ z : ZMod n, window L (z + x)) = L :=
    (Fintype.sum_equiv (Equiv.addRight x) _ (window L) (fun _ => rfl)).trans (window_sum hL)
  unfold corr
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hs, window_sum hL]
  field_simp
  ring

private theorem lerp_tsub (b : ℝ) (k d : ℕ) (hk : (k : ℝ) ≤ b) (hk' : b < k + (1 : ℝ)) :
    max (b - d) 0 =
      (k + 1 - b) * ((k - d : ℕ) : ℝ) + (b - k) * ((k + 1 - d : ℕ) : ℝ) := by
  rcases le_or_gt d k with h | h
  · have h' : (d : ℝ) ≤ k := by exact_mod_cast h
    rw [max_eq_left (by linarith), Nat.cast_sub h, Nat.cast_sub (by omega : d ≤ k + 1)]
    push_cast
    ring
  · have h' : (k : ℝ) + 1 ≤ d := by exact_mod_cast h
    rw [max_eq_right (by linarith), Nat.sub_eq_zero_of_le h.le,
      Nat.sub_eq_zero_of_le (by omega : k + 1 ≤ d)]
    simp

private theorem tent_mul_width {t : ℝ} (ht : 0 < t) (x : ZMod n) :
    ((n : ℝ) * t) * tent t x =
      max ((n : ℝ) * t - (min x.val (n - x.val) : ℕ)) 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold tent rho
  rw [mul_max_of_nonneg _ _ (mul_pos hn ht).le, mul_zero]
  congr 1
  field_simp

/-- Linear interpolation of raw correlations is exact at every grid point. -/
theorem tent_interp {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) (x : ZMod n) :
    let b := (n : ℝ) * t
    let k := ⌊b⌋₊
    b * tent t x = (k + 1 - b) * corr (window k) x + (b - k) * corr (window (k + 1)) x := by
  let b := (n : ℝ) * t
  let k := ⌊b⌋₊
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hk : (k : ℝ) ≤ b := Nat.floor_le (mul_pos hn ht).le
  have hk' : b < k + (1 : ℝ) := Nat.lt_floor_add_one b
  have h2 : 2 * k < n := by
    have h : 2 * (k : ℝ) < n := by unfold b at hk; nlinarith
    exact_mod_cast h
  change b * tent t x = (k + 1 - b) * corr (window k) x + (b - k) * corr (window (k + 1)) x
  rw [window_corr (by omega : 2 * k ≤ n + 1),
      window_corr (by omega : 2 * (k + 1) ≤ n + 1), tent_mul_width ht]
  exact lerp_tsub b k _ hk hk'

end Twist.Lower
