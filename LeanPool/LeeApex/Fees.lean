/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Extension

/-! The three weights have cube roots so that the same four - degree
survives once in the product over all three centre pairs. -/

@[expose] public section

noncomputable section
open Finset
namespace Apex

variable {n : ℕ} {G : Host n} {a x y z w : Fin n} {X : ℝ}

private theorem mean_three {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ^ 2 ≤ ((u + 2 * v) / 3) ^ 3 := by
  linarith only [mul_nonneg (sq_nonneg (u - v)) (show 0 ≤ u + 8 * v by positivity)]

private theorem single_scale (hx : 0 < X) (he : E G a x y (z, w)) :
    L G x y z w * (X ^ 2 / (n : ℝ) ^ 7) ≤
      ((rootWt G x y (z, w) * D G a x y) * fee G X a x y) ^ 3 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr a.pos
  have hb := B_pos he
  have hd := D_pos he
  have hl := L_nonneg G x y z w
  have hm := mean_three (div_nonneg hb.le hn.le) (by positivity : 0 ≤ X / (n : ℝ) ^ 3)
  rw [mul_pow, mul_pow, rootWt_cube, fee, wt]
  simp only
  calc
    _ = L G x y z w / B G x y * (B G x y / n * (X / (n : ℝ) ^ 3) ^ 2) := by field_simp
    _ ≤ L G x y z w / B G x y * ((B G x y / n + 2 * (X / (n : ℝ) ^ 3)) / 3) ^ 3 :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp

private theorem edge_rest (he : E G a x y (z, w)) :
    E G a x z (y, w) ∧ E G a y z (x, w) := by
  constructor
  · change ({a, x, z, y, w} : Finset (Fin n)) ∈ G
    rw [insert_comm z y]
    exact he
  · change ({a, y, z, x, w} : Finset (Fin n)) ∈ G
    rw [insert_comm z x, insert_comm y x]
    exact he

private theorem product_scale (hx : 0 < X) (he : E G a x y (z, w)) :
    L G x y z w * (X ^ 2 / (n : ℝ) ^ 7) ≤
      (rootWt G x y (z, w) * D G a x y * fee G X a x y) *
      (rootWt G x z (y, w) * D G a x z * fee G X a x z) *
      (rootWt G y z (x, w) * D G a y z * fee G X a y z) := by
  obtain ⟨he₂, he₃⟩ := edge_rest he
  have h₁ := single_scale hx he
  have h₂ := single_scale hx he₂
  have h₃ := single_scale hx he₃
  have h₂' : L G x z y w = L G x y z w := by
    exact sum_congr rfl fun i _ => edge_eq G (by rw [insert_comm z y])
  have h₃' : L G y z x w = L G x y z w := by
    exact sum_congr rfl fun i _ => edge_eq G (by rw [insert_comm z x, insert_comm y x])
  rw [h₂'] at h₂
  rw [h₃'] at h₃
  have hl := mul_nonneg (L_nonneg G x y z w) (by positivity : 0 ≤ X ^ 2 / (n : ℝ) ^ 7)
  let nz (a x y z w : Fin n) := mul_nonneg
    (mul_nonneg (rootWt_nonneg G x y (z, w)) (D_nonneg G a x y)) (fee_nonneg G hx.le a x y)
  refine le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg (nz ..) (nz ..)) (nz ..)) ?_
  conv_rhs => rw [mul_pow, mul_pow]
  rw [show ∀ b : ℝ, b ^ 3=b * b * b from fun b => by ring]
  exact mul_le_mul (mul_le_mul h₁ h₂ hl (hl.trans h₁)) h₃ hl
    (mul_nonneg (hl.trans h₁) (hl.trans h₂))

theorem normalized (j : ℕ) (hx : 0 < X) (he : E G a x y (z, w)) (ho : loss G j a x y z w < 1) :
    L G x y z w * (X ^ 2 / (n : ℝ) ^ 7) ≤ score G j a x y z *
      fee G X a x y * fee G X a x z * fee G X a y z *
      toll G j a x y z w * toll G (3 * j) a x z y w * toll G (5 * j) a y z x w := by
  have hf := mul_nonneg (mul_nonneg (fee_nonneg G hx.le a x y) (fee_nonneg G hx.le a x z))
    (fee_nonneg G hx.le a y z)
  refine (product_scale hx he).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (extension j he ho) hf).trans_eq ?_)
  · ring
  · ring

end Apex
