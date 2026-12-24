/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Fractions
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.StarTail

/-! # Soundness of the initial moment calculation -/

public section

namespace Lieb.Tableau
namespace Machine.Data

open Real YoungDiagram Frac

variable {n c : ℕ} {p : Nat.Partition (n + 1)} {d : Data} {z : ℝ}

/-- The support and moment inequalities for the recurred tableau measure on a fixed partition. -/
structure Bounds (d : Data) (p : Nat.Partition (n + 1)) (z : ℝ) : Prop where
  support : ∀ q ∈ parents p, lastContent p z q ∈ Set.Icc 0 (ratio d.a)
  low : ratio d.last ≤ starMean p z id
  high : starMean p z id ≤ ratio d.first
  sq : starMean p z (fun x => x ^ 2) ≤ d.second.val

private theorem ratio_nn (e : ℕ × ℕ) : 0 ≤ ratio e := by unfold ratio; positivity

theorem Spec.bounds (hd : d.Spec p) (hlo : 0 < d.lo)
    (hrow : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i) :
    d.Bounds p (√((n+1 : ℕ) : ℝ))⁻¹ := by
  have hr : 0 < √(n+1 : ℝ) := by positivity
  have hn : (0 : ℝ) < n+1 := by positivity
  let z := (√(n+1 : ℝ))⁻¹
  have hz : (n+1 : ℝ) * z^2 = 1 := by
    unfold z
    rw [inv_pow, Real.sq_sqrt hn.le, mul_inv_cancel₀ hn.ne']
  have ht : ∀ q ∈ parents p, lastContent p z q ∈ Set.Icc 0 (ratio d.a) := by
    intro q hq
    obtain ⟨h0,h1⟩ := lastContent_bounds p (inv_nonneg.mpr hr.le) hrow hq
    refine ⟨h0,h1.trans ?_⟩
    rw [inv_mul_le_iff₀ hr, mul_comm]
    simpa only [Nat.cast_add, Nat.cast_one] using hd.width
  have hv : starMean p z id ≤ ratio d.first := by
    apply le_of_mul_le_mul_left _ hn
    rw [starMean_id, show z = (√(n+1 : ℝ))⁻¹ from rfl, inv_mul_le_iff₀ hr]
    have h := hd.linear
    push_cast at h
    linarith only [h]
  have hu : ratio d.last ≤ starMean p z id := by
    apply le_of_mul_le_mul_left _ hn
    rw [starMean_id, show z = (√(n+1 : ℝ))⁻¹ from rfl, le_inv_mul_iff₀ hr]
    have h := hd.linear_lower
    push_cast at h
    linarith only [h]
  rw [Nat.cast_add, Nat.cast_one]
  refine ⟨ht, hu, hv, ?_⟩
  simp only [second, val_lower, val_mul, val_ofPair, val_ofNat, val_add, val_sub]
  refine le_min ((starMean_sq_upper ht (ratio_nn _) hv).trans (min_le_right ..)) ?_
  have hw : contentSq p ≤ ratio d.U * (n + 1 : ℝ)^2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hd.square
  simpa only [ratio, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    starMean_sq_content_bound p hz hlo hd.lower hw

theorem Bounds.tail (hb : d.Bounds p z) (hc : d.chord c = true) (j : ℕ) :
    |starMean p z (fun x => starValue x j)| ≤ 1 + (slope c).val * d.second.val := by
  have ha := ratio_nn d.a
  have hs : 0 ≤ (slope c).val := by rw [slope, val_ofPair]; exact ratio_nn _
  simp only [chord, Bool.and_eq_true, Bool.not_eq_true', le_iff,
    val_ofNat, val_mul, val_add, val_sub, val_ofPair, val_one] at hc
  obtain ⟨⟨hlt, hcap⟩, hle⟩ := hc
  have hneg : ¬(2 : ℝ) ≤ ratio d.a := by
    intro h
    have he : (2 : Frac).le (ofPair d.a) = true := by simpa using h
    exact Bool.noConfusion (he.symm.trans hlt)
  refine starMean_abs_le_small hb.support ha (lt_of_not_ge hneg)
    (b := 1 + (slope c).val * ratio d.a * ratio d.a) (by positivity)
    ?_ hs ?_ hb.sq j
  · simpa only [pow_two, mul_assoc] using hcap
  · simpa only [pow_two] using hle

theorem Bounds.moments (hb : d.Bounds p z) (hc : d.chord c = true) (j : ℕ) :
    (d.moments c j).Contains ↑(starMean p z (fun x => starValue x j)) := by
  have ht := abs_le.mp (hb.tail hc j)
  match j with
  | 0 =>
    have h : starMean p z (fun x => starValue x 0) = 1 := by
      simp [starMean, starValue, sum_parentWeight]
    rw [h]
    exact box_contains (by simp : (1 : Frac).val ≤ 1) (by simp : (1 : ℝ) ≤ (1 : Frac).val)
  | 1 =>
    change (box _ _).Contains _
    apply box_contains
    · rw [val_ofPair]; exact hb.low
    · rw [val_ofPair]; exact hb.high
  | 2 =>
    have h := starMean_degree_two hb.low (ratio_nn _) hb.sq
    change (box _ _).Contains _
    apply box_contains
    · simpa only [val_mul, val_sub, val_one, val_ofPair, pow_two] using h.1
    · simpa only [val_sub, val_one] using h.2
  | 3 =>
    have hl := starMean_degree_three_lower (fun q hq => (hb.support q hq).1) hb.high
    have hu := starMean_degree_three_upper hb.support (ratio_nn _) hb.low hb.high hb.sq
    change (box _ _).Contains _
    apply box_contains
    · simp only [val_upper, val_neg, val_ofPair, val_add, val_mul, val_one, val_ofNat]
      apply max_le ht.1
      rw [show ratio (109,100) = 1.09 by norm_num [ratio]]
      exact hl
    · simp only [val_lower, val_upper, val_mul, val_sub, val_add, val_ofNat, val_one, val_ofPair]
      exact le_min ht.2 (by simpa only [pow_two] using hu)
  | j+4 =>
    change (box _ _).Contains _
    apply box_contains
    · simpa only [val_neg, val_add, val_mul, val_one] using ht.1
    · simpa only [val_add, val_mul, val_one] using ht.2

end Machine.Data

end Lieb.Tableau
