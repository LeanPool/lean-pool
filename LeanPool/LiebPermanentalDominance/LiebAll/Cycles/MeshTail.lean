/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.StripsSound
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Charge
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field

/-! # Geometric bound for the part of the series above support 220 -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Bands Real Finset

variable {n l : ℕ} {x : ℝ} {μ : Nat.Partition n}

private theorem remaining_nonneg (n : ℕ) (hx : 0 ≤ x) : 0 ≤ exp (envelope n x)-1 :=
  sub_nonneg.mpr (one_le_exp ((by positivity : 0 ≤ (279849/5000000:ℝ)*x).trans
    (le_max_of_le_left (le_max_left _ _))))

theorem paid_sum {b : Line} (hl : l ≤ n) (hn : 220 ≤ n) (hx : 0 ≤ x)
    (h : Paid μ hl (slope b) (cost b)) :
    (∑ j ∈ range (n/2), charCoeff μ hl (j+1) (15/4) (matchCap n (j+1)) *
      x^(j+1) / (j+1).factorial) ≤
      (30/31:ℝ)^l * (101/100) * (exp (envelope n x)-1) := by
  have he : exp (-(cost b*n)) * (exp (slope b*x)-1) ≤
      (101/100) * (exp (envelope n x)-1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (show b.penalty ≤ 101/100 by
      cases b <;> norm_num [Line.penalty]) (remaining_nonneg n hx))
    unfold cost
    rw [div_mul_eq_mul_div]
    exact b.charge hn hx
  apply le_trans _ (group_sum_le (n/2) (slope_pos b).le hx (by norm_num) (by positivity) he)
  rw [mul_div_cancel_right₀ _ (by norm_num : (101/100:ℝ) ≠ 0)]
  exact sum_le_sum fun i _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h _) (pow_nonneg hx _)) (Nat.cast_nonneg _)

private theorem geom_tail (n : ℕ) :
    (∑ l ∈ Icc 2 n with ¬l ≤ 220, (30/31:ℝ)^l) * (101/100) ≤ 1/20 := by
  have hs : (Icc 2 n).filter (fun l => ¬l ≤ 220) = Ico 221 (n+1) := by
    ext i
    simp only [mem_filter, mem_Icc, mem_Ico]
    omega
  rw [hs]
  apply le_trans (mul_le_mul_of_nonneg_right (geom_sum_Ico_le_of_lt_one
    (by norm_num) (by norm_num)) (by norm_num))
  norm_num

/-- The part of the infinite-tier coefficient sum from support sizes at most 220. -/
@[expose] noncomputable def front (μ : Nat.Partition n) (R : ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Icc 2 n with l ≤ 220, if hl : l ≤ n then charCoeff μ hl k (15/4) R else 0

theorem front_zero (μ : Nat.Partition n) (R : ℝ) {k : ℕ} (hk : 110 < k) :
    front μ R k = 0 := by
  apply sum_eq_zero
  intro l hl
  obtain ⟨h,h'⟩ := mem_filter.mp hl
  rw [dite_eq_left (mem_Icc.mp h).2, charCoeff, mass_impossible _ (by omega), mul_zero]

theorem immanant_le_of_front {t : Tier} (ht : t.Bounds μ)
    {as : List Strip} (ha : check t 5 as = true)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    {H : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (h : SignedHypothesis A H x (15 / 4) (matchCap n))
    (hf : (∑ j ∈ range (n / 2), front μ (matchCap n (j + 1)) (j + 1) *
      x ^ (j + 1) / (j + 1).factorial) ≤ 19 / 20 * (exp (envelope n x) - 1)) :
    (normImmanant μ A).re ≤ exp (H + envelope n x) := by
  rw [exp_add, ← inv_mul_le_iff₀ (exp_pos H), ← exp_neg]
  apply (immanant_le_series μ hdiag hH h).trans
  rw [add_comm, ← le_sub_iff_add_le]
  apply le_trans _ (show 19/20 * (exp (envelope n x)-1) + 1/20 * (exp (envelope n x)-1) ≤
    exp (envelope n x)-1 by linarith)
  simp only [seriesCoeff, ← sum_filter_add_sum_filter_not (Icc 2 n) (fun l : ℕ => l ≤ 220)
    , add_mul, add_div, sum_add_distrib]
  apply add_le_add hf
  simp only [sum_mul, Finset.sum_div]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (geom_tail n) (remaining_nonneg n hx))
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro l hl
  obtain ⟨hl,hbig⟩ := mem_filter.mp hl
  have hln := (mem_Icc.mp hl).2
  obtain ⟨b,hb⟩ := check_sound ht hln (by omega) ha
  simp only [dite_eq_left hln]
  exact paid_sum hln (by have := ht.hn; omega) hx hb

end LiebAll.Cycles.Mesh
