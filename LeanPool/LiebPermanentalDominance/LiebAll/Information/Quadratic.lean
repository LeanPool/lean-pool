/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Interval
import LeanPool.LiebPermanentalDominance.LiebAll.Information.Values
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Integrating the information estimate over the interpolation path -/

public section
namespace Lieb.Information
open Scalar Matrix Lieb.Frame Real Set
open scoped ComplexOrder

variable {n : ℕ} {R : Frac} {A : Mat (n + 2)}

theorem join {start k l x y : ℕ} (hk : chunk R start k = x)
    (hl : chunk R (start + k) l = y) : chunk R start (k+l) = x+y := by
  subst x y
  induction l with
  | zero => simp [chunk]
  | succ l ih =>
    rw [← add_assoc k l 1, chunk, ih, add_assoc, ← add_assoc start k l]
    rfl

theorem total : chunk (11/4) 1 638 = 7821010335 := by
  exact join (join (join (join (join (join (join (join (join (part0) (k := 64) (l :=
    64) part1) (k := 128) (l := 64) part2) (k := 192) (l := 64) part3) (k := 256) (l :=
    64) part4) (k := 320) (l := 64) part5) (k := 384) (l := 64) part6) (k := 448) (l :=
    64) part7) (k := 512) (l := 64) part8) (k := 576) (l := 62) part9

theorem point_diff (i : ℕ) : (point (i+1)).val - (point i).val = 1 / (grid:ℝ) := by
  simp only [point, Frac.val_mk, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

theorem increment (ha : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (hdels : Deletion A) (hR : 0 < R.val) (hr : ∀ i, rowSq A 1 i ≤ R.val)
    {i : ℕ} (hi : OnGrid i) :
    (ticks R i : ℝ) / units * mass A 1 / grid ≤
      pathLogPer A (point (i+1)).val - pathLogPer A (point i).val := by
  obtain ⟨hl,hm,hu⟩ := endpoints hi
  have hf : DifferentiableOn ℝ (pathLogPer A) (Icc (point i).val (point (i+1)).val) :=
    fun _ ht => (hasDerivAt_pathLogPer ha hd (hl.trans_le ht.1)
      (ht.2.trans hu.le)).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope _ hm hf.continuousOn (hf.mono Ioo_subset_Icc_self)
  have h := ticks_bound R hi hR (rate ha hd hdels hR hr hl ht.1.le ht.2.le hu)
  rw [he, point_diff, le_div_iff₀ (by unfold grid; positivity)] at h
  simpa only [mul_one_div] using h

theorem increments (ha : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (hdels : Deletion A) (hR : 0 < R.val) (hr : ∀ i, rowSq A 1 i ≤ R.val)
    (k : ℕ) (hk : 1 + k < grid) :
    (chunk R 1 k : ℝ) / units * mass A 1 / grid ≤
      pathLogPer A (point (1+k)).val - pathLogPer A (point 1).val := by
  induction k with
  | zero => simp [chunk]
  | succ k ih =>
    have h := increment ha hd hdels hR hr (i := 1+k) ⟨by omega, by omega⟩
    rw [chunk, Nat.cast_add, add_div, add_mul, add_div, ← add_assoc 1 k 1]
    exact (add_le_add (ih (by omega)) h).trans_eq (by ring)

theorem quadratic (ha : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (hdels : Deletion A) (hr : ∀ i, rowSq A 1 i ≤ 11 / 4) :
    1221/10000 * mass A 1 ≤ log A.permanent.re := by
  have he : (11/4:Frac).val = 11/4 := by
    have h : 0 < (4:Frac).val := by rw [Frac.four]; norm_num
    rw [Frac.val_div _ h, Frac.four]
    have h' : (11:Frac).val = 11 := by simpa using Frac.val_lit 11
    rw [h']
  have h := increments ha hd hdels (R := 11/4) (by rw [he]; norm_num)
    (by rw [he]; exact hr) 638 (by decide)
  rw [total] at h
  have hm : 0 ≤ mass A 1 := Finset.sum_nonneg fun i _ =>
    rowSq_nonneg _ (q := 1) (fun _ => zero_le_one) i
  have hb := monotoneOn_pathLogPer ha hd
  have hlo := hb (a := 0) (b := (point 1).val) ⟨le_rfl,zero_le_one⟩
    (by norm_num [point, Frac.val_mk, grid]) (Frac.nonneg _)
  have hhi := hb (a := (point (1+638)).val) (b := 1) (by norm_num [point, Frac.val_mk, grid])
    ⟨zero_le_one,le_rfl⟩ (by norm_num [point, Frac.val_mk, grid])
  have hz : pathLogPer A 0 = 0 := by simp [pathLogPer, pathMat]
  have ho : pathLogPer A 1 = log A.permanent.re := by simp [pathLogPer, pathMat]
  rw [hz] at hlo
  rw [ho] at hhi
  norm_num only [units, grid, Nat.cast_ofNat, Nat.cast_pow] at h
  linarith

end Lieb.Information
