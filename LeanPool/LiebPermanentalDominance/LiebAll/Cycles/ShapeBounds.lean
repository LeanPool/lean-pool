/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.ShapeData
import Mathlib.Tactic.FieldSimp

/-! # Shape bounds used by both support recurrences -/

public section

namespace LiebAll.Cycles.Shape

open Lieb Tableau Machine Bands Real YoungDiagram

variable {n h : ℕ}

/-- All numerical shape premises of the character calculation. -/
structure Bounds (p : Nat.Partition n) (d : Data) (z : Cell) : Prop where
  data : d.Spec p
  cap : ∀ y ∈ (ofPartition p).cells,
    ((y.2 : ℝ) - y.1)^2 ≤ z.A / (Cell.scale : ℝ) * n
  square : contentSq p ≤ z.U / (Cell.scale : ℝ) * (n : ℝ)^2
  drift : z.G / (Cell.scale : ℝ) * (n : ℝ)^3 ≤ (contentSum p : ℝ)^2
  hooks : (n.factorial : ℝ) / (sytCount (ofPartition p) : ℝ)^2 ≤
    exp (z.Z / (Cell.scale : ℝ) * n)

/-- The shape bounds required by the short-support certificate at the chosen height. -/
abbrev Valid (p : Nat.Partition n) (h : ℕ) := Bounds p (datum n h) (cell n h)

private theorem content_bound (μ : YoungDiagram) (hh : μ.colLen 0 ≤ μ.rowLen 0)
    (y : ℕ × ℕ) (hy : y ∈ μ.cells) :
    ((y.2:ℝ)-y.1)^2 ≤ (↑(μ.rowLen 0 - 1:ℕ) : ℝ)^2 := by
  have h₁ : y.1 < μ.rowLen 0 :=
    (μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le y.2) hy)).trans_le hh
  have h₂ : y.2 < μ.rowLen 0 :=
    μ.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le y.1) le_rfl hy)
  have ht : |(y.2:ℝ)-y.1| ≤ (↑(μ.rowLen 0 - 1:ℕ) : ℝ) := by
    rw [abs_sub_le_iff]
    constructor
    · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (by omega))
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (by omega))
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ht 2)

private theorem drift_bound (p : Nat.Partition n) {d : Data} (hd : d.Spec p)
    (hf : 0 < d.last.2) {g : ℕ}
    (hg : 4 * g * d.last.2 ^ 2 ≤ d.last.1 ^ 2 * Cell.scale) :
    g / (Cell.scale : ℝ) * (n:ℝ)^3 ≤ (contentSum p : ℝ)^2 := by
  have hl := pow_le_pow_left₀ (by unfold ratio; positivity) hd.linear_lower 2
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)] at hl
  have hm : 4 * ((g:ℝ)/Cell.scale) ≤ ratio d.last ^ 2 := by
    rw [ratio, div_pow, ← mul_div_assoc, div_le_div_iff₀
      (Nat.cast_pos.mpr Cell.scale_pos) (by positivity)]
    exact_mod_cast hg
  linarith only [hl, mul_le_mul_of_nonneg_right hm (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 3)]

theorem area_bounds (p : Nat.Partition n) (he : (ofPartition p).colLen 0 = h)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    {w : ℕ} (hwide : (ofPartition p).rowLen 0 ≤ w) :
    h*h ≤ n ∧ n ≤ h*w := by
  have hsum : ∑ i ∈ Finset.range h, (ofPartition p).rowLen i = n := by
    rw [← YoungAux.card_eq_sum_rowLen (ofPartition p) he.le, card_ofPartition]
  have hs : h*h ≤ n := by
    rw [← hsum]
    simpa using (Finset.sum_le_sum (s := Finset.range h)
      (fun i hi => hrow i (Finset.mem_range.mp hi)))
  have hw : n ≤ h*w := by
    conv => lhs; rw [← hsum]
    simpa using (Finset.sum_le_sum (s := Finset.range h) (fun i _ =>
      ((ofPartition p).rowLen_anti 0 i (Nat.zero_le _)).trans hwide))
  exact ⟨hs,hw⟩

theorem bounds_of_tests (p : Nat.Partition n) (he : (ofPartition p).colLen 0 = h)
    (hh : 0 < h) (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    {w : ℕ} (hwide : (ofPartition p).rowLen 0 ≤ w) {d : Data} {z : Cell}
    (hd : datumCheck n h w d = true) (hz : cellCheck d z = true)
    (hk : (n.factorial : ℝ) / (sytCount (ofPartition p) : ℝ) ^ 2 ≤
      exp (z.Z / (Cell.scale : ℝ) * n)) : Bounds p d z := by
  obtain ⟨hs,hw⟩ := area_bounds p he hrow hwide
  have hspec := datumCheck_sound p he.le hh hs hw ((hrow 0 hh).trans hwide) hrow hwide hd
  obtain ⟨_,_,ha,hu,_,hf,_⟩ := of_decide_eq_true hd
  obtain ⟨hc,hq,hg⟩ := of_decide_eq_true hz
  refine ⟨hspec,?_,?_,drift_bound p hspec hf hg,hk⟩
  · intro y hy
    apply (content_bound _ (he.le.trans (hrow 0 hh)) y hy).trans
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hspec.width 2).trans
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [ratio, div_pow, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr Cell.scale_pos)]
    exact_mod_cast hc
  · apply hspec.square.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [ratio, div_le_div_iff₀ (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr Cell.scale_pos)]
    exact_mod_cast hq

theorem shapeCheck_sound (p : Nat.Partition n) (he : (ofPartition p).colLen 0 = h)
    (hh : 0 < h) (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hwide : (ofPartition p).rowLen 0 ≤ Rank.widthBound n h)
    (ht : shapeCheck n h = true) :
    h*h ≤ n ∧ Valid p h := by
  obtain ⟨hs,hw⟩ := area_bounds p he hrow hwide
  simp only [shapeCheck, ite_eq_left (And.intro hs hw), Bool.and_eq_true_iff] at ht
  obtain ⟨⟨hd,hz⟩,hk⟩ := ht
  refine ⟨hs,bounds_of_tests p he hh hrow hwide hd hz ?_⟩
  exact hookCheck_sound (ofPartition p) (card_ofPartition p) he.le hh hs
    (fun i => hrow _ i.isLt) hwide Cell.scale_pos hk

end LiebAll.Cycles.Shape
