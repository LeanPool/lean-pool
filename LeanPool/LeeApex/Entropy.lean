/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Density

/-! Entropy bounds for the pair and triple marginals of the ordered edge measure. -/

@[expose] public section

noncomputable section
open Finset

namespace Apex
variable {n : ℕ}

open scoped Classical in
private def deg (G : Host n) (x y z : Fin n) : ℝ := ∑ w, chord G x y z w

open scoped Classical in
private def pairLog (G : Host n) : ℝ := ∑ x, ∑ y, shadow G x y * Real.log (shadow G x y)

open scoped Classical in
private def tripleLog (G : Host n) : ℝ :=
  ∑ x, ∑ y, ∑ z, deg G x y z * Real.log (deg G x y z)

open scoped Classical in
private theorem deg_nonneg (G : Host n) (x y z : Fin n) : 0 ≤ deg G x y z :=
  sum_nonneg fun _ _ => chord_nonneg ..

open scoped Classical in
private theorem symm_last (G : Host n) (x y z w : Fin n) :
    chord G x y z w = chord G x y w z := by
  apply chord_eq
  ext i
  simp only [mem_insert, mem_singleton]
  tauto

open scoped Classical in
private theorem marginal_xy (G : Host n) (x y : Fin n) :
    ∑ z, deg G x y z = shadow G x y := rfl

open scoped Classical in
private theorem marginal_xz (G : Host n) (x z : Fin n) :
    ∑ y, deg G x y z = shadow G x z := by
  refine sum_congr rfl fun y _ => sum_congr rfl fun w _ => chord_eq G ?_
  ext i
  simp only [mem_insert, mem_singleton]
  tauto

open scoped Classical in
private theorem marginal_yz (G : Host n) (y z : Fin n) :
    ∑ x, deg G x y z = shadow G y z := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => chord_eq G ?_
  ext i
  simp only [mem_insert, mem_singleton]
  tauto

open scoped Classical in
private theorem supported (G : Host n) {x y z : Fin n} (h : 0 < deg G x y z) :
    0 < shadow G x y ∧ 0 < shadow G x z ∧ 0 < shadow G y z := by
  rw [← marginal_xy, ← marginal_xz G x z, ← marginal_yz G y z]
  exact ⟨h.trans_le (single_le_sum (f := deg G x y) (fun i _ => deg_nonneg G x y i) (mem_univ z)),
    h.trans_le (single_le_sum (f := fun i => deg G x i z)
      (fun i _ => deg_nonneg G x i z) (mem_univ y)),
    h.trans_le (single_le_sum (f := fun i => deg G i y z)
      (fun i _ => deg_nonneg G i y z) (mem_univ x))⟩

open scoped Classical in
private theorem trace_pos (G : Host n) (hv : 0 < volume G) : 0 < trace3 G := by
  have hex : ∃ x y z, 0 < deg G x y z := by
    by_contra! h
    exact hv.not_ge (sum_nonpos fun x _ => sum_nonpos fun y _ =>
      sum_nonpos fun z _ => h x y z)
  obtain ⟨x, y, z, h⟩ := hex
  obtain ⟨hx, hy, hz⟩ := supported G h
  have hn (i j k : Fin n) : 0 ≤ shadow G i j * shadow G i k * shadow G j k :=
    mul_nonneg (mul_nonneg (shadow_nonneg ..) (shadow_nonneg ..)) (shadow_nonneg ..)
  refine sum_pos' (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => hn i j k)
    ⟨x, mem_univ _, ?_⟩
  refine sum_pos' (fun j _ => sum_nonneg fun k _ => hn x j k) ⟨y, mem_univ _, ?_⟩
  exact sum_pos' (fun k _ => hn x y k) ⟨z, mem_univ _, mul_pos (mul_pos hx hy) hz⟩

open scoped Classical in
private theorem tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log b - a * Real.log a ≤ b - a := by
  rcases ha.eq_or_lt with h | h
  · simpa [← h] using hb.le
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb h)) ha
  rwa [Real.log_div hb.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at ht

open scoped Classical in
private theorem lower (G : Host n) (hn : 0 < n) (hv : 0 < volume G) :
    volume G * (Real.log (volume G) - 2 * Real.log n) ≤ pairLog G := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let b := volume G / (n : ℝ) ^ 2
  have hb : 0 < b := div_pos hv (by positivity)
  have hs : ∑ _x : Fin n, ∑ _y : Fin n, b = volume G := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← pow_two]
    exact mul_div_cancel₀ _ (by positivity)
  have h : (∑ x, ∑ y, (shadow G x y * Real.log b -
      shadow G x y * Real.log (shadow G x y))) ≤ ∑ x, ∑ y, (b - shadow G x y) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => tangent (shadow_nonneg ..) hb
  simp only [sum_sub_distrib, ← sum_mul, hs] at h
  change volume G * Real.log b - pairLog G ≤ volume G - volume G at h
  have hlog : Real.log b = Real.log (volume G) - 2 * Real.log n := by
    unfold b
    rw [Real.log_div hv.ne' (by positivity), Real.log_pow]
    norm_num
  rwa [hlog, sub_self, sub_nonpos] at h

open scoped Classical in
private theorem conditional_step (G : Host n) (x y z w : Fin n) :
    chord G x y z w * Real.log (deg G x y z) +
      chord G x y z w * Real.log (deg G x y w) -
      chord G x y z w * Real.log (shadow G x y) ≤
    deg G x y z * deg G x y w / shadow G x y - chord G x y z w := by
  have hzw : 0 ≤ deg G x y z * deg G x y w / shadow G x y :=
    div_nonneg (mul_nonneg (deg_nonneg ..) (deg_nonneg ..)) (shadow_nonneg ..)
  rcases (chord_nonneg G x y z w).eq_or_lt with h | h
  · simpa only [← h, zero_mul, add_zero, sub_zero] using hzw
  have hp (i j : Fin n) (he : 0 < chord G x y i j) : 0 < deg G x y i :=
    he.trans_le (single_le_sum (f := chord G x y i) (fun _ _ => chord_nonneg ..) (mem_univ j))
  have hz := hp z w h
  have hw := hp w z ((symm_last G x y z w) ▸ h)
  have hd := (supported G hz).1
  have ht := Real.log_le_sub_one_of_pos (div_pos (mul_pos hz hw) hd)
  rw [Real.log_div (mul_pos hz hw).ne' hd.ne', Real.log_mul hz.ne' hw.ne'] at ht
  have hm := mul_le_mul_of_nonneg_left ht h.le
  have hle := mul_le_of_le_one_left hzw (chord_le_one G x y z w)
  rw [mul_sub, mul_add, mul_sub, mul_one] at hm
  exact hm.trans (sub_le_sub hle le_rfl)

open scoped Classical in
private theorem conditional (G : Host n) (x y : Fin n) :
    2 * (∑ z, deg G x y z * Real.log (deg G x y z)) ≤
      shadow G x y * Real.log (shadow G x y) := by
  have h := sum_le_sum (s := univ) fun z _ =>
    sum_le_sum (s := univ) fun w _ => conditional_step G x y z w
  have hsym : (∑ z, ∑ w, chord G x y z w * Real.log (deg G x y w)) =
      ∑ z, ∑ w, chord G x y z w * Real.log (deg G x y z) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [symm_last G x y j i]
  have hprod : (∑ z, ∑ w, deg G x y z * deg G x y w) = shadow G x y * shadow G x y := by
    simp only [← mul_sum, ← sum_mul, marginal_xy]
  simp only [sum_sub_distrib, sum_add_distrib, hsym, ← sum_div, hprod, mul_self_div_self] at h
  simp only [← sum_mul] at h
  change (∑ z, deg G x y z * Real.log (deg G x y z)) +
    (∑ z, deg G x y z * Real.log (deg G x y z)) - shadow G x y * Real.log (shadow G x y) ≤
    shadow G x y - shadow G x y at h
  rwa [sub_self, sub_nonpos, ← two_mul] at h

open scoped Classical in
private theorem contraction (G : Host n) : 2 * tripleLog G ≤ pairLog G := by
  unfold tripleLog pairLog
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun y _ => conditional G x y

open scoped Classical in
private theorem trace_step (G : Host n) {r : ℝ} (hr : 0 < r) (x y z : Fin n) :
    deg G x y z * Real.log (shadow G x y) + deg G x y z * Real.log (shadow G x z) +
      deg G x y z * Real.log (shadow G y z) - deg G x y z * Real.log r -
      deg G x y z * Real.log (deg G x y z) ≤
    shadow G x y * shadow G x z * shadow G y z / r - deg G x y z := by
  rcases (deg_nonneg G x y z).eq_or_lt with h | h
  · simp only [← h, zero_mul, zero_add, sub_zero]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (shadow_nonneg ..) (shadow_nonneg ..)) (shadow_nonneg ..)) hr.le
  obtain ⟨hx, hy, hz⟩ := supported G h
  have ht := tangent h.le (div_pos (mul_pos (mul_pos hx hy) hz) hr)
  rwa [Real.log_div (mul_pos (mul_pos hx hy) hz).ne' hr.ne',
    Real.log_mul (mul_pos hx hy).ne' hz.ne', Real.log_mul hx.ne' hy.ne',
    mul_sub, mul_add, mul_add] at ht

open scoped Classical in
private theorem trace_log (G : Host n) (hv : 0 < volume G) (ht : 0 < trace3 G) :
    3 * pairLog G - tripleLog G ≤ volume G * (Real.log (trace3 G) - Real.log (volume G)) := by
  let r := trace3 G / volume G
  have hr : 0 < r := div_pos ht hv
  have hxy : (∑ x, ∑ y, ∑ z, deg G x y z * Real.log (shadow G x y)) = pairLog G := by
    simp only [← sum_mul, marginal_xy, pairLog]
  have hxz : (∑ x, ∑ y, ∑ z, deg G x y z * Real.log (shadow G x z)) = pairLog G := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp only [← sum_mul, marginal_xz]
  have hyz : (∑ x, ∑ y, ∑ z, deg G x y z * Real.log (shadow G y z)) = pairLog G := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    simp only [← sum_mul, marginal_yz]
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    sum_le_sum (s := univ) fun z _ => trace_step G hr x y z
  simp only [sum_add_distrib, sum_sub_distrib, hxy, hxz, hyz, ← sum_div] at h
  simp only [← sum_mul] at h
  change pairLog G + pairLog G + pairLog G - volume G * Real.log r - tripleLog G ≤
    trace3 G / r - volume G at h
  unfold r at h
  rw [Real.log_div ht.ne' hv.ne', div_div_cancel₀ ht.ne'] at h
  linarith

open scoped Classical in
theorem trace_bound (G : Host n) (hn : 0 < n) (hv : 0 < volume G) :
    0 < trace3 G ∧
      7 * Real.log (volume G) ≤ 2 * Real.log (trace3 G) + 10 * Real.log n := by
  have ht := trace_pos G hv
  refine ⟨ht, le_of_mul_le_mul_left ?_ hv⟩
  linarith [lower G hn hv, contraction G, trace_log G hv ht]

end Apex
