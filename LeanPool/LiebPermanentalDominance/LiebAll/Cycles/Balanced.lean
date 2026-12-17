/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Factorial
public import LeanPool.LiebPermanentalDominance.Lieb.Rep.Naruse

/-! # A hook bound from the two rectangles bracketing the mean length

In the range where the slope inequality holds, the log hook product
is bounded by the linear interpolation of its values on rectangles of
widths `q` and `q+1`, where `q` is the integer part of the mean length.
-/

public section

namespace LiebAll.Cycles.Shape

open Real Finset Lieb

variable {h q r w : ℕ}

/-- The product of consecutive factorials used for rectangular Young diagram bounds. -/
@[expose] def rect (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => rect q h * (q+h).factorial

theorem rect_pos (q h : ℕ) : 0 < rect q h := by
  induction h with
  | zero => exact Nat.zero_lt_one
  | succ h ih => exact mul_pos ih (Nat.factorial_pos _)

private theorem rect_range (q h : ℕ) :
    log (rect q h : ℝ) = ∑ i ∈ range h, fac (q+i) := by
  induction h with
  | zero => simp [rect]
  | succ h ih =>
    rw [rect, Nat.cast_mul, log_mul (Nat.cast_pos.mpr (rect_pos ..)).ne'
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne', ih, sum_range_succ, fac]

theorem log_rect (q h : ℕ) :
    log (rect q h : ℝ) = ∑ i : Fin h, fac (q+(h-1-i.val)) := by
  rw [rect_range, Fin.sum_univ_eq_sum_range (fun i => fac (q+(h-1-i))) h,
    sum_range_reflect (fun i => fac (q+i)) h]

/-- The log of the Vandermonde product of the shifted row lengths. -/
@[expose] noncomputable def logGaps (μ : YoungDiagram) (h : ℕ) : ℝ :=
  ∑ i : Fin h, ∑ j ∈ Ioi i,
    log ((↑(shiftedRowLen μ h i - shiftedRowLen μ h j : ℕ) : ℝ))

/-- The product of hook lengths appearing in the Young tableau dimension formula. -/
@[expose] noncomputable def hooks (μ : YoungDiagram) : ℝ :=
  ∏ c ∈ μ.cells, (hookLength μ c : ℝ)

theorem log_hooks (μ : YoungDiagram) (hh : μ.colLen 0 ≤ h) :
    log (hooks μ) + logGaps μ h = ∑ i : Fin h, fac (shiftedRowLen μ h i) := by
  let f (i j : Fin h) := (↑(shiftedRowLen μ h i - shiftedRowLen μ h j : ℕ) : ℝ)
  have hp (i : Fin h) (j : Fin h) (hj : j ∈ Ioi i) : 0 < f i j :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (strictAnti_shiftedRowLen μ h (mem_Ioi.mp hj)))
  have hg : logGaps μ h = log (∏ i : Fin h, ∏ j ∈ Ioi i, f i j) := by
    rw [log_prod (fun i _ => (prod_pos (hp i)).ne')]
    exact sum_congr rfl fun i _ => (log_prod (fun j hj => (hp i j hj).ne')).symm
  rw [hg, hooks, ← log_mul (prod_hookLength_pos μ).ne' (prod_pos (fun i _ => prod_pos (hp i))).ne']
  have ht := congrArg (Nat.cast : ℕ → ℝ) (prod_hookLength_eq μ hh)
  push_cast at ht
  unfold f
  rw [ht, log_prod (fun _ _ => (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne')]
  rfl

theorem logGaps_bot (h : ℕ) : logGaps ⊥ h = log (rect 0 h : ℝ) := by
  have hb := log_hooks ⊥ (h := h)
    ((YoungAux.rowLen_eq_zero_iff ⊥ h).1 (YoungAux.rowLen_bot _))
  simpa only [hooks,YoungDiagram.cells_bot, prod_empty, log_one, zero_add, shiftedRowLen_bot,
    log_rect, Nat.zero_add] using hb

theorem logGaps_diff (μ : YoungDiagram) (h : ℕ) :
    logGaps μ h - logGaps ⊥ h =
      ∑ i : Fin h, ∑ j ∈ Ioi i,
        log ((((j.val:ℝ)-i.val) + ((μ.rowLen i:ℝ)-μ.rowLen j))/((j.val:ℝ)-i.val)) := by
  unfold logGaps
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hlt := mem_Ioi.mp hj
  have h₀ := strictAnti_shiftedRowLen μ h hlt
  have h₁ := strictAnti_shiftedRowLen ⊥ h hlt
  rw [← log_div (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h₀)).ne'
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h₁)).ne', Nat.cast_sub h₀.le, Nat.cast_sub h₁.le,
    shiftedRowLen_bot, shiftedRowLen_bot, shiftedRowLen, shiftedRowLen]
  simp only [Nat.cast_add, Nat.cast_sub (show i.val ≤ h-1 by omega),
    Nat.cast_sub (show j.val ≤ h-1 by omega)]
  congr 1
  ring

theorem log_hooks_le (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ h)
    (hu : ∀ i : Fin h, h ≤ μ.rowLen i) (hw : μ.rowLen 0 ≤ w)
    (hhw : h ≤ w) (hq : h ≤ q) (hr : r < h) (he : μ.card = h*q+r)
    (hslope : (w-h:ℝ)*extra w q h ≤ h*log (((h:ℝ)+2*(w-h))/h)) :
    h * log (hooks μ) ≤
      ((h:ℝ)-r)*log (rect q h : ℝ) + r*log (rect (q+1) h : ℝ) -
        h*log (rect 0 h : ℝ) := by
  let u (i : Fin h) := μ.rowLen i
  let b (i : Fin h) := h-1-i.val
  have hh : 0 < h := by omega
  have hu' (i : Fin h) : u i ≤ w := (μ.rowLen_anti 0 i (Nat.zero_le _)).trans hw
  have he' : ∑ i, u i = h*q+r := by
    unfold u
    rw [Fin.sum_univ_eq_sum_range μ.rowLen, ← YoungAux.card_eq_sum_rowLen μ hμ, he]
  have hb (i : Fin h) : b i < h := by unfold b; omega
  have hf := sum_fac_le u b hu hu' hb hr he'
  have hg := gap_sum_ge (fun i => (u i:ℝ))
    (fun i j hij => Nat.cast_le.mpr (μ.rowLen_anti i j hij)) hh
    (fun i j => sub_le_sub (Nat.cast_le.mpr (hu' i)) (Nat.cast_le.mpr (hu j)))
    (extra_nonneg hh hhw hq) hslope
  rw [div_le_iff₀ (Nat.cast_pos.mpr hh), ← logGaps_diff μ, logGaps_bot] at hg
  have hl := log_hooks μ hμ
  change log (hooks μ) + logGaps μ h = ∑ i, fac (u i + b i) at hl
  rw [← hl, show (∑ i, fac (q + b i)) = log (rect q h : ℝ) from (log_rect ..).symm,
    show (∑ i, fac (q+1 + b i)) = log (rect (q+1) h : ℝ) from (log_rect ..).symm] at hf
  linarith only [hf,hg]

end LiebAll.Cycles.Shape
