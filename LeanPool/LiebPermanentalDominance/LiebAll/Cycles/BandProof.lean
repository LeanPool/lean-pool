/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Cell

/-! # From a tested band to the permanent comparison -/

public section

namespace LiebAll.Cycles.Bands

open Finset Lieb Real

variable {n : ℕ}

private theorem shortCoeff_zero (p : Nat.Partition n) (R : ℝ) {k : ℕ} (hk : 10 < k) :
    shortCoeff p R k = 0 := by
  apply sum_eq_zero
  intro l hl
  obtain ⟨h,h'⟩ := mem_filter.mp hl
  rw [dite_eq_left (mem_Icc.mp h).2, charCoeff, mass_impossible _ (by omega), mul_zero]

/-- The polynomial for a band can have higher degree than the series at
the actual order. The additional coefficients are nonnegative. -/
theorem truncated_series (d : Band) (hd : d.check = true) (hn : n ≤ d.top)
    (c : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hc : ∀ j < n / 2, c (j + 1) ≤ (d.coeffs[j]?.getD 0 : ℕ) / (units : ℝ)) :
    1 + (∑ j ∈ range (n/2), c (j+1) * x^(j+1) / (j+1).factorial) ≤
      exp (envelope d.top x) := by
  obtain ⟨hlen,hv⟩ := Bool.and_eq_true_iff.mp hd
  let u (k : ℕ) := (d.coeffs[k-1]?.getD 0 : ℕ) / (units : ℝ)
  have hlen' : n/2 ≤ d.coeffs.length := by
    rw [of_decide_eq_true hlen]
    exact Nat.div_le_div_right hn
  have h := series_le_of_verify hv units_pos u hx
    (fun j _ => by simp only [u, Nat.add_sub_cancel, le_refl])
  apply le_trans _ h
  apply add_le_add_right
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hlen')
    (fun j _ _ => by unfold u; positivity))
  apply sum_le_sum
  intro j hj
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
  exact hc j (mem_range.mp hj)

/-- Once the tests on a cell are verified, only the shape and short
support estimates enter the character side of the inequality. -/
theorem immanant_le_band {d : Band} {t : Targets} {z : Cell}
    (hd : d.check = true) (hc : z.check t = true)
    (ht : ∀ j < d.top / 2, accepts d t j = true)
    (p : Nat.Partition n) (hn : 2 ≤ n) (hlo : z.lo ≤ n) (hhi : n ≤ z.hi) (hm : n ≤ d.top)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdiag : ∀ i, A i i = 1)
    {H x : ℝ} (hH : 0 ≤ H) (hx : 0 ≤ x)
    (h : SignedHypothesis A H x (15 / 4) (matchCap n))
    (hA : ∀ y ∈ (YoungDiagram.ofPartition p).cells,
      ((y.2 : ℝ) - y.1) ^ 2 ≤ z.A / (Cell.scale : ℝ) * n)
    (hU : Tableau.contentSq p ≤ z.U / (Cell.scale : ℝ) * (n : ℝ) ^ 2)
    (hG : z.G / (Cell.scale : ℝ) * (n : ℝ) ^ 3 ≤ (contentSum p : ℝ) ^ 2)
    (hZ : (n.factorial : ℝ) / (sytCount (YoungDiagram.ofPartition p) : ℝ) ^ 2 ≤
      exp (z.Z / (Cell.scale : ℝ) * n))
    (hE : ∀ j ≤ 20, Tableau.mass p j ≤ Tableau.ratio (z.initial j))
    (hs : ∀ k, 1 ≤ k → k ≤ 10 → units * shortCoeff p (matchCap n k) k ≤ t.head k) :
    (normImmanant p A).re ≤ exp (H + envelope d.top x) := by
  rw [exp_add, ← inv_mul_le_iff₀ (exp_pos H), ← exp_neg]
  apply (immanant_le_series p hdiag hH h).trans
  apply truncated_series d hd hm _ hx
  intro j hj
  refine accepts_sound d t p hm (hn.trans hm) (matchCap n) (matchCap_nonneg ..)
    (matchCap_mono hn hm hj) (Cell.support_le p hc hlo hhi hA hU hG hZ hE) ?_
    (ht j (hj.trans_le (Nat.div_le_div_right hm)))
  rcases le_or_gt (j+1) 10 with hle | hgt
  · exact hs (j+1) (Nat.succ_pos _) hle
  rw [shortCoeff_zero _ _ hgt, mul_zero]
  exact Nat.cast_nonneg _

end LiebAll.Cycles.Bands
