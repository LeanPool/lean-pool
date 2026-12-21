/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Scaled

/-!
# A uniform growth rate over an interval of orders

For the positive contributions use the smallest order in the interval. In the
negative correction from the first moment use the largest order.
-/

public section

namespace Lieb.Tableau

open Finset

variable {n k l lo hi : ℕ} {A U G : ℝ}

/-- Growth rate on an interval of orders. `A` and `G` are the squared scaled
absolute content cap and first-moment lower bound, respectively. -/
@[expose] noncomputable def intervalRate (lo hi : ℕ) (A U G : ℝ) (k : ℕ) : ℝ :=
  growthRate A (U - 1 / 6 + 1 / (6 * lo) - 4 * G / (7 - 4 * (k / (hi : ℝ)))) (k / (lo : ℝ))

theorem shapeConstant_le_interval (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hk : k < lo) (hU : contentSq p ≤ U * (n : ℝ) ^ 2)
    (hG : G * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2) :
    shapeConstant p k ≤ U - 1 / 6 + 1 / (6 * lo) - 4 * G / (7 - 4 * (k / (hi : ℝ))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hl : (0 : ℝ) < lo := Nat.cast_pos.2 (by omega)
  have hkn : (k : ℝ) / n < 1 := (div_lt_one hn).2 (Nat.cast_lt.2 (hk.trans_le hlo))
  have hden : 0 < 7 - 4 * (k / (n : ℝ)) := by linarith only [hkn]
  have hl' : (lo : ℝ) ≤ n := Nat.cast_le.2 hlo
  have hu' : (n : ℝ) ≤ hi := Nat.cast_le.2 hhi
  have h1 := (div_le_iff₀ (pow_pos hn 2)).2 hU
  have h2 := (le_div_iff₀ (pow_pos hn 3)).2 hG
  unfold shapeConstant
  refine sub_le_sub (add_le_add (sub_le_sub h1 le_rfl) ?_) ?_
  · gcongr
  · gcongr

theorem growthRate_le_intervalRate (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hk : k < lo) (hA : 0 ≤ A) (hU : contentSq p ≤ U * (n : ℝ) ^ 2)
    (hG : G * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2) :
    growthRate A (shapeConstant p k) (k / (n : ℝ)) ≤ intervalRate lo hi A U G k := by
  have hl : (0 : ℝ) < lo := Nat.cast_pos.2 (by omega)
  exact growthRate_mono hA (shapeConstant_nonneg p (hk.trans_le hlo))
    (shapeConstant_le_interval p hlo hhi hk hU hG) (by positivity)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl (Nat.cast_le.2 hlo))
    ((div_lt_one hl).2 (Nat.cast_lt.2 hk))

theorem intervalRate_nonneg (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hk : k < lo) (hA : 0 ≤ A) (hU : contentSq p ≤ U * (n : ℝ) ^ 2)
    (hG : G * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2) :
    0 ≤ intervalRate lo hi A U G k := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  exact (growthRate_nonneg hA (shapeConstant_nonneg p (hk.trans_le hlo)) (by positivity)
    ((div_lt_one hn).2 (Nat.cast_lt.2 (hk.trans_le hlo)))).trans
      (growthRate_le_intervalRate p hlo hhi hk hA hU hG)

theorem moment_succ_le_interval (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi) (hk : k < lo)
    (hA : 0 ≤ A) (hcap : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n)
    (hU : contentSq p ≤ U * (n : ℝ) ^ 2) (hG : G * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2) :
    moment p (hk.trans_le hlo) ≤ (1 + intervalRate lo hi A U G k) * moment p (hk.le.trans hlo) :=
  (moment_succ_le_scaled p (hk.trans_le hlo) hcap).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (growthRate_le_intervalRate p hlo hhi hk hA hU hG)) (moment_nonneg _ _))

theorem moment_le_interval_prod (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi) (hk : k ≤ lo)
    (hA : 0 ≤ A) (hcap : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n)
    (hU : contentSq p ≤ U * (n : ℝ) ^ 2) (hG : G * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2) :
    moment p (hk.trans hlo) ≤ ∏ j ∈ range k, (1 + intervalRate lo hi A U G j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_comm]
    exact (moment_succ_le_interval p hlo hhi hk hA hcap hU hG).trans (mul_le_mul_of_nonneg_left
      (ih (Nat.le_of_succ_le hk)) (add_nonneg zero_le_one
        (intervalRate_nonneg p hlo hhi hk hA hU hG)))

theorem supportMass_le_interval_prod (p : Nat.Partition n) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hk : k ≤ lo) (hl : l ≤ k) (hpos : 0 < l)
    (hA : 0 ≤ A) (hcap : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n)
    (hU : contentSq p ≤ U * (n : ℝ) ^ 2) (hG : G * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2) :
    supportMass p (hl.trans (hk.trans hlo)) ≤
      ((∏ j ∈ range k, (1 + intervalRate lo hi A U G j)) - 1) / (k.descFactorial l : ℝ) :=
  (supportMass_le p _ hl hpos).trans (div_le_div_of_nonneg_right
    (sub_le_sub (moment_le_interval_prod p hlo hhi hk hA hcap hU hG) le_rfl) (by positivity))

end Lieb.Tableau
