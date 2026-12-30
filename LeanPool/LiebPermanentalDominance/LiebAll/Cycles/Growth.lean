/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Budget
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.RateNat
import Mathlib.Tactic.FieldSimp

/-! # Uniform control of the tableau moments on a support interval -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Tableau Finset Real

variable {n l k i j r N : ℕ} {A U p q s g Z : ℝ}

theorem intervalRate_mono_zero (hN : 0 < N) (hNn : N ≤ n)
    (hA : 0 ≤ A) (hU : 1 / 6 ≤ U) (hi : (i : ℝ) / n ≤ (k : ℝ) / N) (hk : k < N) :
    intervalRate n n A U 0 i ≤ intervalRate N N A U 0 k := by
  simp only [intervalRate, mul_zero, zero_div, sub_zero]
  apply growthRate_mono hA (add_nonneg (sub_nonneg.mpr hU) (by positivity))
    _ (by positivity) hi ((div_lt_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast hk))
  gcongr

private theorem ceil_le (hN : 0 < N) (hNn : N ≤ n) (hs : 0 ≤ s) :
    (⌈s*n⌉₊:ℝ) ≤ (s+1/N)*n := by
  have hn := hN.trans_le hNn
  rw [add_mul, one_div, inv_mul_eq_div]
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ s*n)).le.trans
    (by gcongr; exact (one_le_div (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast hNn))

private theorem rate_le (hN : 0 < N) (hNn : N ≤ n)
    (hA : 0 ≤ A) (hU : 1 / 6 ≤ U) (hr : 0 < r) (hs : 0 ≤ s)
    (hij : i * r < (j + 1) * ⌈s * n⌉₊)
    (hjk : (s * N + 1) * (j + 1) ≤ k * (r : ℝ)) (hk : k < N) :
    intervalRate n n A U 0 i ≤ intervalRate N N A U 0 k := by
  have hn := hN.trans_le hNn
  apply intervalRate_mono_zero hN hNn hA hU _ hk
  have hx : (i:ℝ)*r < (j+1:ℝ)*⌈s*n⌉₊ := by exact_mod_cast hij
  have he := hx.le.trans (mul_le_mul_of_nonneg_left (ceil_le hN hNn hs) (by positivity))
  field_simp at he ⊢
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
  linarith only [he, mul_le_mul_of_nonneg_right hjk (Nat.cast_nonneg n)]

theorem growth_interval (μ : Nat.Partition n) (hl : l ≤ n) (hl' : 220 ≤ l)
    (hN : 0 < N) (hNn : N ≤ n)
    (hp : 0 < p) (hpl : p * n ≤ l) (hq : (l : ℝ) ≤ q * n)
    (hq' : 0 ≤ q) (hs : q < s) (hs' : s ≤ 1)
    (hr : 0 < r) (hA : 0 ≤ A) (hU : 1 / 6 ≤ U)
    (hcap : ∀ x ∈ (YoungDiagram.ofPartition μ).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n)
    (hu : contentSq μ ≤ U * (n : ℝ) ^ 2)
    (K : ℕ → ℕ) (hk : ∀ j < r, (s * N + 1) * (j + 1) ≤ K j * (r : ℝ) ∧ K j < N)
    (G : ℕ → ℝ) (hG : ∀ j < r, 1 + intervalRate N N A U 0 (K j) ≤ G j)
    (hg : 0 ≤ g) (hg' : (∏ j ∈ range r, G j) ≤ exp (g * r)) :
    (supportMass μ hl * n^l)^r * (∏ j ∈ range r, floorRate q s r j)^l ≤
      exp (g*(s/p+1/220)*l*r) := by
  have hn := hN.trans_le hNn
  have hs₀ := hq'.trans hs.le
  have hc : (⌈s*n⌉₊:ℝ) ≤ (s/p+1/220)*l := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ s*n)).le.trans
    rw [add_mul]
    apply add_le_add
    · field_simp
      linarith only [mul_le_mul_of_nonneg_left hpl hs₀]
    · linarith only [show (220:ℝ) ≤ l by exact_mod_cast hl']
  have hk₁ : ⌈s * n⌉₊ ≤ n := Nat.ceil_le.mpr (by
    simpa using mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg n))
  have hk₂ := Nat.le_ceil (s*n)
  have hk₃ : l ≤ ⌈s*n⌉₊ := Nat.cast_le (α := ℝ) |>.mp
    ((hq.trans (mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg n))).trans hk₂)
  apply (normalized_support μ hl (by omega) hk₁ hk₃ hr hq hq' hs hk₂).trans
  have hstep (i : ℕ) (_ : i < ⌈s*n⌉₊) (j : ℕ) (hj : j < r)
      (h : i*r < (j+1)*⌈s*n⌉₊) : 1+intervalRate n n A U 0 i ≤ G j :=
    (add_le_add_right (rate_le hN hNn hA hU hr hs₀ h (hk j hj).1 (hk j hj).2) 1).trans (hG j hj)
  apply (moment_mesh μ hk₁ hr hA hcap hu G hstep).trans
  have hgn : 0 ≤ ∏ j ∈ range r, G j := by
    apply prod_nonneg
    intro j hj
    replace hj := mem_range.mp hj
    apply le_trans _ (hG j hj)
    simp only [intervalRate, mul_zero, zero_div, sub_zero]
    exact add_nonneg zero_le_one (growthRate_nonneg hA
      (add_nonneg (sub_nonneg.mpr hU) (by positivity)) (by positivity)
      ((div_lt_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast (hk j hj).2)))
  apply (pow_le_pow_left₀ hgn hg' _).trans
  rw [← exp_natCast_mul, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ g*r)]

theorem hook_interval (μ : Nat.Partition n) (hl : l ≤ n) (hl' : 0 < l)
    (hp : 0 < p) (hpl : p * n ≤ l) (hq : (l : ℝ) ≤ q * n)
    (hq' : 0 ≤ q) (hs : q < 1) (hr : 0 < r)
    (hZ : 0 ≤ Z) (hz : moment μ le_rfl ≤ exp (Z * n)) :
    (supportMass μ hl * n^l)^r * (∏ j ∈ range r, floorRate q 1 r j)^l ≤
      exp (Z/p*l*r) := by
  apply (normalized_support μ hl hl' le_rfl hl hr hq hq' hs (by simp)).trans
  apply (pow_le_pow_left₀ (moment_nonneg ..) hz _).trans
  rw [← exp_natCast_mul, exp_le_exp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hpl (by positivity : 0 ≤ Z)]

theorem final_interval (μ : Nat.Partition n) (hl : l ≤ n) (hl' : 0 < l)
    (hp : 0 < p) (hpl : p * n ≤ l) (r : ℕ)
    (hZ : 0 ≤ Z) (hz : moment μ le_rfl ≤ exp (Z * n)) :
    (supportMass μ hl * n^l)^r * (1:ℝ)^l ≤ exp ((Z+1)/p*l*r) := by
  rw [one_pow, mul_one]
  apply (pow_le_pow_left₀ (mul_nonneg (support_nonneg μ hl) (by positivity))
    (normalized_support_hook μ hl hl' hz) _).trans
  rw [← exp_natCast_mul, exp_le_exp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hpl (by positivity : 0 ≤ (r:ℝ))]

end LiebAll.Cycles.Mesh
