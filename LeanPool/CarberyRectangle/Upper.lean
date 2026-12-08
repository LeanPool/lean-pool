/-
Copyright (c) 2026 Vjekoslav Kovač. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vjekoslav Kovač
-/

-- Adapted from the upstream formalization for Lean Pool.

module

public import LeanPool.CarberyRectangle.Growth
public import LeanPool.CarberyRectangle.Diagonal
public import LeanPool.CarberyRectangle.Seed

/-! Passing from the tower-grid seeds to open sets of every sufficiently small density. -/

public section
namespace Carbery
open Set Real MeasureTheory

/-- The coefficient in the triple-logarithm bound for the open witnesses. -/
abbrev rectangleUpperConstant : ℝ := 100000

/-- The upper bound is realized as an inequality for a specific open set of exact density. -/
theorem upper_open {α : ℝ} (ha : 0 < α) (hsmall : α < smallDensity) :
    ∃ E : Set (ℝ × ℝ), IsOpen E ∧ E ⊆ Ioo 0 1 ×ˢ Ioo 0 1 ∧ (volume E).toReal = α ∧
      maxRectangleArea E ≤ rectangleUpperConstant * α ^ 2 / log (log (log (1 / α))) := by
  obtain ⟨s, hs, hbelow, habove⟩ := bracket ha hsmall
  let q := (fieldOrder s : ℝ)
  let P := (3 : ℝ) ^ s
  have hq : 0 < q := by dsimp [q]; exact_mod_cast fieldOrder_pos s
  have hP : 0 < P := pow_pos (by norm_num) _
  obtain ⟨S, ho, hsub, hd, _, harea⟩ := schedule_seed s hs
  have heq : ((3 : ℝ) ^ (2 ^ (Schedule.before s (3 ^ s)))) = q := by simp [q, fieldOrder]
  rw [heq] at hd harea
  let a := (volume S).toReal
  have haa : α ≤ a := hbelow.trans hd
  have ha' : 0 < a := ha.trans_le haa
  have hregular : 1 ≤ 12 * q * a := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 12 * q)).1 hd
    change 1 ≤ a * (12 * q) at h
    linarith
  have hclosed := hsub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  obtain ⟨E, hE, hS, he, hb⟩ := diagonal_dilution ho hsub (a := a) rfl ha haa
    (show 0 ≤ 3 / (P * q ^ 2) by positivity) (fun _ _ _ _ hm ↦
      (area_le_maxRectangleArea hclosed hm).trans harea)
  refine ⟨E, hE, hS, he, hb.trans ?_⟩
  have hratio : α / a ≤ 12 * q * α := (div_le_iff₀ ha').2 (by
    nlinarith [mul_le_mul_of_nonneg_left hregular ha.le])
  have hbound : 2 * (α / a) ^ 2 * (3 / (P * q ^ 2)) ≤ 864 * α ^ 2 / P := by
    calc
      _ ≤ 2 * (12 * q * α) ^ 2 * (3 / (P * q ^ 2)) := by gcongr
      _ = _ := by field_simp; ring
  apply hbound.trans
  obtain ⟨hL, hlll⟩ := small_logs ha hsmall
  have hpos : 0 < log (log (1 / α)) := by
    have L : 0 < log (1 / α) := by linarith
    by_contra! h
    have h' : log (log (1 / α)) = 0 := le_antisymm h (Real.log_nonneg hL)
    rw [h', Real.log_zero] at hlll
    exact lt_irrefl _ hlll
  have hg := triple_log_le (one_div_pos.mpr ha) (by linarith) hpos (s + 1) habove
  have hg' : log (log (log (1 / α))) ≤ 69 * P := by rw [pow_succ] at hg; dsimp [P]; linarith
  apply (div_le_div_iff₀ hP hlll).2
  unfold rectangleUpperConstant
  nlinarith [mul_le_mul_of_nonneg_left hg' (sq_nonneg α),
    mul_nonneg (sq_nonneg α) hP.le]

/-- The exact-density open witnesses bound the infimum over all measurable sets. -/
theorem extremalArea_upper {α : ℝ} (ha : 0 < α) (hsmall : α < smallDensity) :
    extremalArea α ≤ rectangleUpperConstant * α ^ 2 / log (log (log (1 / α))) := by
  obtain ⟨E, hopen, hsub, hvolume, hbound⟩ := upper_open ha hsmall
  have h := extremalArea_le hopen.measurableSet.nullMeasurableSet
    (hsub.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  rw [hvolume] at h
  exact h.trans hbound

end Carbery
