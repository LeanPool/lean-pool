/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TrianglePartitionNative

/-! # Triangle Partition Envelope -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Sequence of open triangle sizes in the manuscript. -/
def triangleSize (s : ℕ) : ℕ :=
  4 * 2 ^ s - 3

theorem triangleSize_step (s : ℕ) : triangleSize (s + 1) = 2 * triangleSize s + 3 :=
  by
  have h : 0 < (2 : ℕ) ^ s := by positivity
  unfold triangleSize
  rw [pow_succ]
  omega

theorem trianglePartition_nonneg (M : ℕ) (τ : ℝ) : 0 ≤ trianglePartition M τ :=
  sum_nonneg fun _ _ => partitionAtom_nonneg _ _

theorem exp_neg_le_inverse (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) : Real.exp (-x) ≤ (1 + y)⁻¹ :=
  by
  rw [Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).2
  have h := Real.add_one_le_exp x
  linarith

theorem triangle_residual_factor (x : ℝ) (hx : 16384 ≤ x) :
    8*Real.exp (-x/32)^2 +48*Real.exp (-(3*x/2)/32) +
      24*Real.exp (-x/8) ≤ Real.exp (-x/32) := by
  have hs₀ := exp_neg_le_inverse (x/32) 512 (by norm_num) (by linarith)
  have hs₁ := exp_neg_le_inverse (x/64) 256 (by norm_num) (by linarith)
  have hs₂ := exp_neg_le_inverse (3*x/32) 1536 (by norm_num) (by linarith)
  have H : 8*Real.exp (-x/32)+48*Real.exp (-x/64)+24*Real.exp (-(3*x/32)) ≤ 1 := by
    have e₀ : Real.exp (-x/32) ≤ (513:ℝ)⁻¹ := by
      simpa [neg_div, show (1 : ℝ) + 512 = 513 by norm_num] using hs₀
    have e₁ : Real.exp (-x/64) ≤ (257:ℝ)⁻¹ := by
      simpa [neg_div, show (1 : ℝ) + 256 = 257 by norm_num] using hs₁
    have e₂ : Real.exp (-(3*x/32)) ≤ (1537:ℝ)⁻¹ := by
      simpa [show (1 : ℝ) + 1536 = 1537 by norm_num] using hs₂
    have e : 8*(513:ℝ)⁻¹+48*(257:ℝ)⁻¹+24*(1537:ℝ)⁻¹ ≤ 1 := by norm_num
    linarith
  rw [show -(3*x/2)/32 = -x/32 + -x/64 by ring, Real.exp_add,
      show -x/8 = -x/32 + -(3*x/32) by ring, Real.exp_add]
  calc
    _ = Real.exp (-x/32) *
      (8*Real.exp (-x/32)+48*Real.exp (-x/64)+24*Real.exp (-(3*x/32))) := by ring
    _ ≤ Real.exp (-x/32) * 1 := mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)
    _ = _ := mul_one _

/-- The native open triangle partition envelope at every dyadic size, with an explicit
sufficient x_*; the manuscript only requires existence of a large enough constant. -/
theorem trianglePartition_scaled (s : ℕ) (x : ℝ) (hx : 16384 ≤ x) :
    trianglePartition (triangleSize s) (x / (2 : ℝ) ^ s) ≤ Real.exp (-x / 32) := by
  induction s generalizing x with
  | zero =>
    have hbase := trianglePartition_base x (show 0 ≤ x by linarith)
    have hsmall : Real.exp (-(31 * x / 32)) ≤ (3 : ℝ)⁻¹ :=
      by
      have hp := exp_neg_le_inverse (31 * x / 32) 2 (by norm_num) (by linarith)
      norm_num at hp ⊢
      exact hp
    change trianglePartition 1 (x / (2 : ℝ) ^ 0) ≤ _
    rw [pow_zero, div_one]
    refine hbase.trans ?_
    have h := mul_le_mul_of_nonneg_left hsmall (Real.exp_nonneg (-x / 32))
    calc
      _ = 3 * (Real.exp (-x / 32) * Real.exp (-(31 * x / 32))) :=
        by
        rw [← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by linarith
  | succ s ih =>
    let d : ℝ := (2 : ℝ) ^ s
    have hd : 0 < d := by unfold d; positivity
    let t := x / (d * 2)
    have ht : 0 ≤ t := by exact div_nonneg (by linarith) (by positivity)
    have hSize : triangleSize (s + 1) = 2 * triangleSize s + 3 := triangleSize_step s
    have h := trianglePartition_step (triangleSize s) t ht
    have h₁ : 2 * t = x / d := by unfold t; field_simp
    have h₂ : 3 * t = (3 * x / 2) / d := by unfold t; field_simp
    have hb₀ : trianglePartition (triangleSize s) (2 * t) ≤ Real.exp (-x / 32) := by
      rw [h₁]
      exact ih x hx
    have hb₁ : trianglePartition (triangleSize s) (3 * t) ≤ Real.exp (-(3 * x / 2) / 32) := by
      rw [h₂]; exact ih (3 * x / 2) (by linarith)
    have hwidth : 2 * (d * 2) ≤ ((2 * triangleSize s + 4 : ℕ) : ℝ) :=
      by
      unfold d
      have e : 2 * ((2 : ℕ) ^ s * 2) ≤ 2 * triangleSize s + 4 :=
        by
        have hn : 0 < (2 : ℕ) ^ s := by positivity
        unfold triangleSize
        omega
      exact_mod_cast e
    have he : Real.exp (-t * ((2 * triangleSize s + 4 : ℕ) : ℝ) / 16) ≤ Real.exp (-x / 8) :=
      by
      apply Real.exp_le_exp.mpr
      have hn := mul_le_mul_of_nonneg_left hwidth ht
      have hm : t * (d * 2) = x := by unfold t; field_simp
      nlinarith only [hn, hm, show t * (2 * (d * 2)) = 2 * (t * (d * 2)) by ring]
    rw [hSize, pow_succ]
    refine h.trans ?_
    refine le_trans ?_ (triangle_residual_factor x hx)
    have hp := pow_le_pow_left₀ (trianglePartition_nonneg _ _) hb₀ 2
    linarith only [hp, hb₁, he]

/-- The manuscript's open-triangle partition lemma P_s(τ) ≤ 1. -/
theorem trianglePartition_le_one (s : ℕ) (τ : ℝ) (hτ : 16384 / (2 : ℝ) ^ s ≤ τ) :
    trianglePartition (triangleSize s) τ ≤ 1 :=
  by
  have hpos : 0 < (2 : ℝ) ^ s := by positivity
  have hx : 16384 ≤ τ * (2 : ℝ) ^ s := (div_le_iff₀ hpos).mp hτ
  have hb := trianglePartition_scaled s (τ * (2 : ℝ) ^ s) hx
  rw [mul_div_cancel_right₀ _ hpos.ne'] at hb
  exact hb.trans (Real.exp_le_one_iff.mpr (by linarith))

end
end U1.OpenFace
