/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.ShapeTests
import Mathlib.Tactic.FieldSimp

/-! # Soundness of the shape tests -/

public section

namespace LiebAll.Cycles.Shape

open Lieb Tableau Machine Bands Real

variable {n h w : ℕ}

private theorem width_le {a b : ℕ} (hb : 0 < b) (hc : ((w - 1) * b) ^ 2 ≤ a ^ 2 * n) :
    ((w-1:ℕ):ℝ) ≤ a / (b:ℝ) * sqrt n := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hb)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (a:ℝ), sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast hc

private theorem first_le {a b : ℕ} {v : ℤ} (hb : 0 < b)
    (hc : (v * b) ^ 2 ≤ (a : ℤ) ^ 2 * (n : ℤ) ^ 3) :
    (v:ℝ) ≤ a / (b:ℝ) * n * sqrt n := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hb)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow _ (sqrt _), sq_sqrt (Nat.cast_nonneg _), mul_pow (a:ℝ), mul_assoc, ← pow_succ]
  exact_mod_cast hc

private theorem last_le {a b : ℕ} (hh : 0 < h) (hs : h * h ≤ n) (hb : 0 < b)
    (hc : (a * h) ^ 2 * n ≤ (b * (n - h * h)) ^ 2) :
    a / (b:ℝ) * n * sqrt n * h ≤ (n:ℝ)^2 - h*h*n := by
  have he : (a:ℝ)*h*sqrt n ≤ b*(↑(n-h*h:ℕ):ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow _ (sqrt _), sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast hc
  rw [Nat.cast_sub hs, Nat.cast_mul] at he
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  apply le_of_mul_le_mul_left _ hb'
  rw [show (b:ℝ)*(a / (b:ℝ) * n * sqrt n * h) = (a:ℝ)*h*sqrt n*n by field_simp]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]

theorem datumCheck_sound (p : Nat.Partition n) (hμ : (YoungDiagram.ofPartition p).colLen 0 ≤ h)
    (hh : 0 < h) (hs : h * h ≤ n) (hw : n ≤ h * w) (hhw : h ≤ w)
    (hu : ∀ i < h, h ≤ (YoungDiagram.ofPartition p).rowLen i)
    (hwide : (YoungDiagram.ofPartition p).rowLen 0 ≤ w)
    {d : Data} (ht : datumCheck n h w d = true) :
    d.Spec p := by
  obtain ⟨hl,hh',ha,hU,hf,hg,h₁,h₂,h₃,h₄⟩ := of_decide_eq_true ht
  obtain ⟨hup,hq⟩ := moments_upper p hμ hs hw hhw hu hwide
  refine ⟨hl,hh',?_,?_,hup.trans (first_le hf h₃),?_⟩
  · exact (Nat.cast_le.mpr (Nat.sub_le_sub_right hwide 1)).trans (width_le ha h₁)
  · have he : ((totals n h w h).2:ℝ)*d.U.2 ≤ (6:ℝ)*d.U.1*(n:ℝ)^2 := by exact_mod_cast h₂
    rw [ratio, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hU)]
    linarith only [he, mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg d.U.2)]
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hh : (0:ℝ) < h)
    apply (last_le hh hs hg h₄).trans
    exact (moments_lower p hμ).trans_eq (by ring)

end LiebAll.Cycles.Shape
