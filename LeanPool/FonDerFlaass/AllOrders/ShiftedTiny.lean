/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedDistance

/-!
# A single excess vertex at thresholds one through three

Share each point contribution equally among its other exterior vertices.
A zero - cost edge must have opposite signs and two positive missing counts.
A zero - cost nonedge has no missing counts at either endpoint.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2
variable {V : Type} {R : V → V → Prop} {A B C : Finset V} {t : ℤ}

open scoped Classical in
private def tinyBound (t a b p : ℤ) : Prop :=
  (b ≤ a ∧ a - b ≤ t - 2 ∧ a - b + 2 * t * b ≤ p) ∨
    (a < b ∧ b - a ≤ t ∧ t + 2 * t * a ≤ p)

open scoped Classical in
private theorem tiny_point (ha : (A.card : ℤ) = t) (hb : (B.card : ℤ) = t + 1)
    {i : V} (hi : 1 ≤ outerDelta R A B t i) :
    tinyBound t (outerMiss R A i) (outerMiss R B i) (outerPoint R A B t 0 1 i) := by
  have he := shifted_delta_formula R A B t 0 1 (by omega) hb i
  rw [he] at hi
  unfold outerType outerSize at hi
  unfold tinyBound outerPoint
  by_cases h : outerMiss R B i ≤ outerMiss R A i
  · rw [ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)] at hi
    refine Or.inl ⟨h, by omega, ?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ t - 2 - (outerMiss R A i - outerMiss R B i) by omega)]
  · rw [ite_eq_right h, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hi
    refine Or.inr ⟨by omega, by omega, ?_⟩
    nlinarith only [mul_nonneg (show 0 ≤ outerMiss R B i - outerMiss R A i - 1 by omega)
      (show 0 ≤ t - (outerMiss R B i - outerMiss R A i) by omega)]

open scoped Classical in
private theorem tiny_edge (t a b c d p q u v : ℤ) (ht : 0 < t) (ht3 : t ≤ 3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : tinyBound t a b p) (hq : tinyBound t c d q)
    (hu : u ≤ a + c ∧ u ≤ 2 * t - a - c) (hv : v ≤ b + d ∧ v ≤ 2 * (t + 1) - b - d) :
    0 ≤ (t + 2) * (t + 1 - (u + v)) + p + q ∧
    ((t + 2) * (t + 1 - (u + v)) + p + q = 0 → 0 < a + b ∧ 0 < c + d ∧ ¬(b ≤ a ↔ d ≤ c)) := by
  have hs : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hs with rfl | rfl | rfl <;>
    rcases hp with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
    rcases hq with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

open scoped Classical in
private theorem tiny_nonedge (t a b p : ℤ) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : tinyBound t a b p) : 0 ≤ p ∧ (p = 0 → a = 0 ∧ b = 0) := by
  rcases hp with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · have h1 := mul_nonneg (show 0 ≤ 2 * t - 1 by omega) hb
    have : a ≤ p := by nlinarith
    omega
  · have h1 := mul_nonneg (show 0 ≤ 2 * t by omega) ha
    omega

open scoped Classical in
private def tinyCost (R : V → V → Prop) (A B : Finset V) (t : ℤ) (i j : V) : ℤ :=
  (t + 2) * outerPair R (A ∪ B) t (0 + 1) i j +
    (if i = j then 0 else outerPoint R A B t 0 1 i + outerPoint R A B t 0 1 j)

open scoped Classical in
private theorem tiny_pair (ht : 0 < t) (ht3 : t ≤ 3) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t) (hb : (B.card : ℤ) = t + 1)
    {i j : V} (hi : 1 ≤ outerDelta R A B t i) (hj : 1 ≤ outerDelta R A B t j)
    (hne : i ≠ j) :
    0 ≤ tinyCost R A B t i j ∧
    (tinyCost R A B t i j = 0 →
      (¬R i j ∧ outerMiss R A i = 0 ∧ outerMiss R B i = 0) ∨
      (0 < outerMiss R A i + outerMiss R B i ∧ 0 < outerMiss R A j + outerMiss R B j ∧
        ¬ (outerType R A B i ↔ outerType R A B j))) := by
  have hpi := tiny_point ha hb hi
  have hpj := tiny_point ha hb hj
  have ai := outerMiss_nonneg R A i
  have bi := outerMiss_nonneg R B i
  have aj := outerMiss_nonneg R A j
  have bj := outerMiss_nonneg R B j
  rw [tinyCost, ite_eq_right hne, outerPair, ← add_assoc]
  by_cases he : R i j
  · have h1 := (shifted_diff_side R A i j).2
    have h2 := (shifted_diff_side R B i j).2
    rw [ha] at h1
    rw [hb] at h2
    have h := tiny_edge t _ _ _ _ _ _ _ _ ht ht3 ai bi aj bj hpi hpj h1 h2
    rw [ite_eq_left he, zero_add, outerDiff, sum_union hd]
    exact ⟨h.1, fun h0 => Or.inr (h.2 h0)⟩
  · rw [ite_eq_right he]
    obtain ⟨hp, hp0⟩ := tiny_nonedge _ _ _ _ ht ai bi hpi
    obtain ⟨hq, _⟩ := tiny_nonedge _ _ _ _ ht aj bj hpj
    have hpos : 0 ≤ (t + 2) * outerDiff R (A ∪ B) i j :=
      mul_nonneg (by omega) (sum_nonneg fun _ _ => bit_nonneg _)
    exact ⟨by omega, fun h => Or.inl ⟨he, hp0 (by omega)⟩⟩

open scoped Classical in
private theorem tiny_sum (C : Finset V) (p : V → ℤ) :
    (∑ i ∈ C, ∑ j ∈ C, if i = j then 0 else p i + p j) =
      2 * ((C.card : ℤ) - 1) * (∑ i ∈ C, p i) := by
  have h (i : V) (hi : i ∈ C) :
      (∑ j ∈ C, if i = j then 0 else p i + p j) =
        ((C.card : ℤ) - 2) * p i + ∑ j ∈ C, p j := by
    have he (j : V) : (if i = j then 0 else p i + p j) =
        (p i + p j) - if i = j then 2 * p i else 0 := by
      by_cases hij : i = j <;> simp [hij]; ring
    simp_rw [he]
    rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left hi, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

open scoped Classical in
private theorem tiny_full {T : Finset V} {i : V} (h : outerMiss R T i = 0)
    {v : V} (hv : v ∈ T) : R i v := by
  by_contra hn
  have hmem : v ∈ outerMissingSet R T i := mem_filter.mpr ⟨hv, hn⟩
  have hcard := card_pos.mpr ⟨v, hmem⟩
  rw [← outerMissingSet_card] at h
  omega

open scoped Classical in
theorem shiftedExterior_tiny (hr : symm0 R) (A B C : Finset V) (t : ℤ)
    (ht : 0 < t) (ht3 : t ≤ 3) (hd : Disjoint A B)
    (ha : (A.card : ℤ) = t) (hb : (B.card : ℤ) = t + 1) (hc : (C.card : ℤ) = t + 3)
    (hpos : ∀ i ∈ C, 1 ≤ outerDelta R A B t i) :
    0 < shiftedExterior6 R A B C t 0 1 ∨
      (∀ i ∈ C, ∀ v ∈ A ∪ B, R i v) ∧ (∀ i ∈ C, ∀ j ∈ C, ¬R i j) := by
  by_cases hplus : 0 < shiftedExterior6 R A B C t 0 1
  · exact Or.inl hplus
  right
  have h0 : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ tinyCost R A B t i j := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      simp [tinyCost, outerPair, hr.1 i, outerDiff, bit]
    · exact (tiny_pair ht ht3 hd ha hb (hpos i hi) (hpos j hj) hij).1
  have hsum : (∑ i ∈ C, ∑ j ∈ C, tinyCost R A B t i j) ≤ 0 := by
    have odd : 0 ≤ coreOdd6 R C :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Fdf.bit_nonneg _
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t + 2 by omega) (le_of_not_gt hplus)
    unfold shiftedExterior6 at hh
    have hodd := mul_nonneg (show 0 ≤ t + 2 by omega) odd
    simp only [tinyCost, sum_add_distrib, ← mul_sum]
    rw [tiny_sum, hc]
    linarith only [hh, hodd]
  have hpair (i : V) (hi : i ∈ C) (j : V) (hj : j ∈ C) (hne : i ≠ j) :=
    (tiny_pair ht ht3 hd ha hb (hpos i hi) (hpos j hj) hne).2 (by
      have hrow : ∀ u ∈ C, 0 ≤ ∑ v ∈ C, tinyCost R A B t u v :=
        fun u hu => sum_nonneg (h0 u hu)
      exact le_antisymm ((single_le_sum (h0 i hi) hj).trans
        ((single_le_sum hrow hi).trans hsum)) (h0 i hi j hj))
  have hm (i : V) (hi : i ∈ C) : outerMiss R A i = 0 ∧ outerMiss R B i = 0 := by
    by_contra hn
    have hC : 1 < (C.erase i).card := by have := card_erase_add_one hi; omega
    obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.mp hC
    obtain ⟨hji, hj⟩ := mem_erase.mp hj
    obtain ⟨hki, hk⟩ := mem_erase.mp hk
    obtain ⟨_, posj, hij⟩ := (hpair i hi j hj hji.symm).resolve_left (fun h => hn h.2)
    obtain ⟨_, _, hik⟩ := (hpair i hi k hk hki.symm).resolve_left (fun h => hn h.2)
    have hbad := (hpair j hj k hk hjk).resolve_left (fun h => by have := h.2; omega)
    apply hbad.2.2
    clear * - hij hik
    tauto
  constructor
  · intro i hi v hv
    rcases mem_union.mp hv with h | h
    · exact tiny_full (hm i hi).1 h
    · exact tiny_full (hm i hi).2 h
  · intro i hi j hj
    by_cases hij : i = j
    · subst j
      exact hr.1 i
    · exact ((hpair i hi j hj hij).resolve_right (fun h => by have := hm i hi; omega)).1

end FonDerFlaassV2
