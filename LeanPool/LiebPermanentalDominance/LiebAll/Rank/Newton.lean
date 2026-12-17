/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Shift
import Mathlib.Algebra.Polynomial.Roots

/-! # Extracting the first three Newton coefficients by reversing the spectral polynomial -/

public section
namespace LiebAll.Rank
open Lieb Lieb.SWD Lieb.Durfee Finset Polynomial

/-- The unit-constant linear factor for one shifted strip entry. -/
@[expose] noncomputable def lin (v : ℕ) : Polynomial ℚ := 1 + C (v : ℚ) * X

/-- The generating polynomial built from the shifted entries of a strip. -/
@[expose] noncomputable def poly (q : ℕ) (T : Finset ℕ) := ∏ x ∈ T, lin (q+x)

/-- The generating polynomial for the consecutive base entries. -/
@[expose] noncomputable def base (i : ℕ) := ∏ j ∈ range i, lin j

/-- The generating factors from k through i − 1 of the base product. -/
@[expose] noncomputable def tail (k i : ℕ) := ∏ j ∈ Ico k i, lin j

private theorem reverse_eval {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    {t : ℚ} (ht : t ≠ 0) :
    (tail S.card q * poly q (S.image (shift q))).eval t =
      (∑ k ∈ range (q + 1), tail k q * C (newtonCoeff q k S) * X ^ k).eval t := by
  let z := (t : ℂ)⁻¹
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hsq := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  have h := dual_skewContentProd_eq_sum_newtonCoeff rfl (hc.trans_lt hr) hw hs z
  rw [dual_skewContentProd_eq rfl (hc.trans_lt hr) hw hs z] at h
  have hh := congrArg (fun u => (t : ℂ)^q * u) h
  rw [mul_sum] at hh
  apply Rat.cast_injective (α := ℂ)
  simp only [tail, poly, lin, eval_mul, eval_prod, eval_add, eval_C, eval_X, eval_one,
    eval_finsetSum, eval_pow, Rat.cast_mul, Rat.cast_prod, Rat.cast_sum, Rat.cast_add,
    Rat.cast_one, Rat.cast_natCast, Rat.cast_pow]
  have htail (k : ℕ) : ∏ j ∈ Ico k q, (1+(j : ℂ)*t) =
      (t : ℂ)^(q-k) * ∏ j ∈ Ico k q, (z + (j : ℂ)) := by
    rw [← Nat.card_Ico k q, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    unfold z
    field_simp
  have hprod : ∏ x ∈ (S.image (shift q)), (1+((q+x : ℕ) : ℂ)*t) =
      (t : ℂ)^S.card * ∏ x ∈ S, (z + 2 * (q : ℂ) - 1 + (boxContent x : ℂ)) := by
    rw [prod_image (shift_inj hr hc hw hs), ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun x hx => ?_
    have hsc := congrArg (fun t : ℚ => (t : ℂ)) (shift_cast hr hc hw hs x hx)
    push_cast at hsc
    rw [Nat.cast_add, hsc]
    unfold z
    field_simp
    ring
  rw [htail, hprod, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hsq, hh]
  refine sum_congr rfl fun k hk => ?_
  rw [htail]
  have hkq : k ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show (t : ℂ)^q = (t : ℂ)^(q-k) * (t : ℂ)^k by rw [← pow_add, Nat.sub_add_cancel hkq]]
  ring

theorem reverse_poly {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S) :
    tail S.card q * poly q (S.image (shift q)) =
      ∑ k ∈ range (q + 1), tail k q * C (newtonCoeff q k S) * X ^ k := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℚ))).mono
  exact fun _ ht => reverse_eval hr hc hw hs ht.2


theorem tail_zero (k i : ℕ) : (tail k i).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [tail, lin, eval_prod]

theorem coeff_formula {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    {d : ℕ} (hd : d ≤ q) :
    (poly q (S.image (shift q))).coeff d =
      ∑ k ∈ range (d+1), (tail k S.card).coeff (d-k) * newtonCoeff q k S := by
  have hrev := reverse_poly hr hc hw hs
  have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  have hne : tail S.card q ≠ 0 := fun h => by
    have := tail_zero S.card q
    simp [h] at this
  have hpoly : poly q (S.image (shift q)) =
      ∑ k ∈ range (q+1), tail k S.card * C (newtonCoeff q k S) * X ^ k := by
    apply mul_left_cancel₀ hne
    rw [hrev, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k ≤ S.card
    · rw [← mul_assoc, ← mul_assoc, mul_comm (tail S.card q)]
      unfold tail
      rw [prod_Ico_consecutive _ h hi]
    simp only [newtonCoeff, ite_eq_right h, map_zero, mul_zero, zero_mul]
  rw [hpoly, finsetSum_coeff, ← sum_subset (range_mono (Nat.succ_le_succ hd))]
  · refine sum_congr rfl fun k hk => ?_
    rw [coeff_mul_X_pow', ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk)), coeff_mul_C]
  intro k _ hk
  rw [coeff_mul_X_pow', ite_eq_right (by simp only [mem_range] at hk; omega)]

/-- The degree-one correction after subtracting the base coefficients. -/
@[expose] noncomputable def first (i : ℕ) (P : Polynomial ℚ) := P.coeff 1 - (base i).coeff 1

/-- The degree-two correction after accounting for the base and degree-one terms. -/
@[expose] noncomputable def second (i : ℕ) (P : Polynomial ℚ) :=
  P.coeff 2 - (base i).coeff 2 - (base i).coeff 1 * first i P

/-- The adjusted degree-three correction after removing lower-degree contributions. -/
@[expose] noncomputable def third (i : ℕ) (P : Polynomial ℚ) :=
  P.coeff 3 - (base i).coeff 3 - (base i).coeff 2 * first i P -
    ((base i).coeff 1 - 1) * second i P

theorem poly_zero (q : ℕ) (T : Finset ℕ) : (poly q T).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [poly, lin, eval_prod]

theorem get_prices {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (hq : 3 ≤ q) (hi : 1 ≤ S.card) :
    newtonCoeff q 1 S = first S.card (poly q (S.image (shift q))) ∧
    newtonCoeff q 3 S = third S.card (poly q (S.image (shift q))) := by
  have h := fun d (hd : d ≤ q) => coeff_formula hr hc hw hs hd
  have h₀ := h 0 (by omega)
  have h₁ := h 1 (by omega)
  have h₂ := h 2 (by omega)
  have h₃ := h 3 hq
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, tail_zero, poly_zero,
    one_mul] at h₀
  have ht0 : tail 0 S.card = base S.card := by rw [tail, Nat.Ico_zero_eq_range, base]
  have ht1 : tail 1 S.card = base S.card := by
    rw [← ht0, tail, tail, ← prod_Ico_consecutive _ (Nat.zero_le 1) hi]
    simp [lin]
  have hb₀ : (base S.card).coeff 0 = 1 := ht0 ▸ tail_zero 0 S.card
  norm_num [sum_range_succ, tail_zero, ← h₀, ht0, ht1, hb₀] at h₁ h₂ h₃
  have ht : (tail 2 S.card).coeff 1 * newtonCoeff q 2 S =
      ((base S.card).coeff 1 - 1) * newtonCoeff q 2 S := by
    by_cases hi' : 2 ≤ S.card
    · have hb : base S.card = lin 1 * tail 2 S.card := by
        rw [← ht1, tail, tail, ← prod_Ico_consecutive _ (by decide : 1 ≤ 2) hi']
        simp
      rw [hb, lin, add_mul, coeff_add, one_mul, Nat.cast_one, C_1, one_mul,
        coeff_X_mul, tail_zero, add_sub_cancel_right]
    simp [newtonCoeff, hi']
  rw [ht] at h₃
  have hf : first S.card (poly q (S.image (shift q))) = newtonCoeff q 1 S := by
    unfold first
    linarith
  have he : second S.card (poly q (S.image (shift q))) = newtonCoeff q 2 S := by
    rw [second, hf]
    linarith
  refine ⟨hf.symm, ?_⟩
  rw [third, hf, he]
  linarith

end LiebAll.Rank
