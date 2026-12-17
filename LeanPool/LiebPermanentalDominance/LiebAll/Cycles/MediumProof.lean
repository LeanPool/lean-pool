/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Medium

/-! # The comparison in the intermediate order bands -/

public section

namespace LiebAll.Cycles.Bands

open Lieb Real Finset

variable {n m : ℕ}

private theorem front_sum_le (d : Band) (p : Nat.Partition n) (R : ℕ → ℝ)
    (hn : 220 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (hlen : d.coeffs.length = 70)
    (hv : verify units d.coeffs d.top d.start d.blocks = true)
    (hc : ∀ j < 70, front p (R (j + 1)) (j + 1) ≤
      19 / 20 * ((d.coeffs[j]?.getD 0 : ℕ) / (units : ℝ))) :
    (∑ j ∈ range (n/2), front p (R (j+1)) (j+1) * x^(j+1) / (j+1).factorial) ≤
      19/20 * (exp (envelope d.top x) - 1) := by
  let c (k : ℕ) := (d.coeffs[k-1]?.getD 0 : ℕ) / (units : ℝ)
  have h := series_le_of_verify hv units_pos c hx
    (fun j _ => by simp only [c, Nat.add_sub_cancel, le_refl])
  rw [hlen, add_comm, ← le_sub_iff_add_le] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [mul_sum]
  rw [← sum_subset (range_mono (by omega : 70 ≤ n/2))]
  · apply sum_le_sum
    intro j hj
    rw [← mul_div_assoc, ← mul_assoc]
    dsimp only [c, Nat.add_sub_cancel]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hc j (mem_range.mp hj)) (pow_nonneg hx _)) (Nat.cast_nonneg _)
  · intro j _ hj
    rw [front_zero _ _ (by simp only [mem_range] at hj; omega), zero_mul, zero_div]

private theorem tail_sum_le (hm : 220 ≤ m) {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    (∑ j ∈ range r, (5/101 * exp (-(13*m/250)) * (7/50:ℝ)^(j+1)) *
        x^(j+1) / (j+1).factorial) ≤ 1/20 * (exp (envelope m x) - 1) := by
  have h := Line.high.charge hm hx
  norm_num [Line.cost, Line.slope, Line.penalty, denominator] at h
  rw [show (5/101:ℝ) = (1/20)/(101/100) by norm_num]
  apply group_sum_le _ (by norm_num) hx (by norm_num) (by norm_num)
  convert h using 3
  ring

private theorem head_le {p : Nat.Partition n} {t : Targets}
    (hs : ∀ k, 1 ≤ k → k ≤ 10 → units * shortCoeff p (matchCap n k) k ≤ t.head k)
    (i : ℕ) : units * shortCoeff p (matchCap n (i+1)) (i+1) ≤ t.head (i+1) := by
  rcases le_or_gt (i+1) 10 with hi | hi
  · exact hs _ (Nat.succ_pos _) hi
  have hz : shortCoeff p (matchCap n (i+1)) (i+1) = 0 := by
    apply sum_eq_zero
    intro l hl
    obtain ⟨h,h'⟩ := mem_filter.mp hl
    rw [dite_eq_left (mem_Icc.mp h).2, charCoeff, mass_impossible _ (by omega), mul_zero]
  rw [hz, mul_zero]
  exact Nat.cast_nonneg _

theorem immanant_le_medium {d : Band} {t : Targets} {z : Cell}
    (hd : mediumCheck d t = true) (hc : z.check t = true)
    (ht : ∀ j < 70, frontCheck d t j = true)
    (p : Nat.Partition n) (hn : 220 ≤ n) (hlo : z.lo ≤ n) (hhi : n ≤ z.hi) (hm : n ≤ d.top)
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
  obtain ⟨hv,htail⟩ := Bool.and_eq_true_iff.mp hd
  obtain ⟨hlen,hv⟩ := Bool.and_eq_true_iff.mp hv
  have he := Cell.support_le p hc hlo hhi hA hU hG hZ hE
  have hf := front_sum_le d p (matchCap n) hn hx (of_decide_eq_true hlen) hv
    (fun j hj => front_le d t p (by omega) (matchCap_nonneg ..)
      (matchCap_mono (by omega) hm (by omega)) he (head_le hs j) (ht j hj))
  have h₂ := tail_sum_le (hn.trans hm) hx (n/2)
  rw [add_comm, ← le_sub_iff_add_le]
  apply le_trans _ (show 19/20 * (exp (envelope d.top x) - 1) +
    1/20 * (exp (envelope d.top x) - 1) ≤ exp (envelope d.top x) - 1 by linarith)
  apply le_trans _ (add_le_add hf h₂)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [← add_div, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (seriesCoeff_le_front t p (hn.trans hm) hm (matchCap_nonneg ..)
      (matchCap_mono (by omega) hm (mem_range.mp hj)) he htail)
    (pow_nonneg hx _)) (Nat.cast_nonneg _)

end LiebAll.Cycles.Bands
