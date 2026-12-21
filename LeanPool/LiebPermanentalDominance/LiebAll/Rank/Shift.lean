/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Full

/-! # Shifted content sets and the scalar tests -/

public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The shifted content of a cell, represented as a natural number. -/
def shift (q : ℕ) (x : ℕ × ℕ) : ℕ := ((q : ℤ) - 1 + boxContent x).toNat

theorem shift_spec {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (x : ℕ × ℕ) (hx : x ∈ S) :
    (shift q x : ℤ) = q - 1 + (boxContent x : ℤ) ∧ q-r ≤ shift q x ∧ shift q x ≤ 2*q-2 := by
  have hx' := subset_fullStrip_of_isLegalRemoval hs hx
  simp only [fullStrip, mem_image, mem_range] at hx'
  obtain ⟨j, hj, rfl⟩ := hx'
  have := γ.colLen_anti 0 j (Nat.zero_le _)
  have hpos : 0 < γ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
  simp only [shift, boxContent]
  omega

theorem shift_inj {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S) :
    Set.InjOn (shift q) S := by
  intro x hx y hy h
  apply boxContent_injOn_of_isLegalRemoval hs hx hy
  have := (shift_spec hr hc hw hs x hx).1
  have := (shift_spec hr hc hw hs y hy).1
  omega

theorem shift_bounds {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S) :
    ∀ t ∈ S.image (shift q), q-r ≤ t ∧ t ≤ 2*q-2 := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  exact (shift_spec hr hc hw hs x hx).2

theorem shift_cast {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (x : ℕ × ℕ) (hx : x ∈ S) :
    (shift q x : ℚ) = q - 1 + (boxContent x : ℚ) := by
  exact_mod_cast (shift_spec hr hc hw hs x hx).1

theorem mixedGap_shift {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S) :
    let T := S.image (shift q)
    mixedGap q r S =
      (∏ x ∈ T, (((r+q : ℕ) : ℚ) + x)) / up r T.card -
      (-1 : ℚ)^T.card * (∏ x ∈ T, (x : ℚ)) / down q T.card := by
  have h := shift_inj hr hc hw hs
  have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  dsimp only
  rw [card_image_of_injOn h, up_eq, down_eq hi, prod_image h, prod_image h, mixedGap]
  congr 1
  · congr 1
    refine prod_congr rfl fun x hx => ?_
    rw [shift_cast hr hc hw hs x hx, Nat.cast_add]
    ring
  · have hd : (∏ k ∈ range S.card, (-(q : ℚ) + k)) =
        (-1 : ℚ)^S.card * ∏ k ∈ range S.card, ((q : ℚ) - k) := by
      rw [← card_range S.card, ← prod_const, card_range, ← prod_mul_distrib]
      exact prod_congr rfl fun _ _ => by ring
    rw [hd, ← prod_congr (s₁ := S) rfl (shift_cast hr hc hw hs), div_mul_eq_div_div,
      div_eq_mul_inv _ ((-1 : ℚ)^S.card), ← inv_pow, inv_neg, inv_one, mul_comm]

theorem newton_le_sum {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S) :
    newtonCoeff q 1 S ≤ ∑ t ∈ S.image (shift q), ((q : ℚ)+t) := by
  rw [newton_one (hc.trans_lt hr) hw hs, sum_image (shift_inj hr hc hw hs)]
  apply le_trans (sub_le_self _ (sum_nonneg fun _ _ => Nat.cast_nonneg _))
  exact le_of_eq (sum_congr rfl fun x hx => by rw [shift_cast hr hc hw hs x hx]; ring)

theorem proper_price {q r D : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (hr' : 0 < r) (hD : 0 < D) (ht : properCheck q r D = true) (hi : S.card < q) :
    0 ≤ mixedGap q r S ∧ newtonCoeff q 1 S / D ≤ mixedGap q r S := by
  have h := proper_bound ht hr' hD (by rw [card_image_of_injOn (shift_inj hr hc hw hs)]; exact hi)
    (shift_bounds hr hc hw hs)
  rw [mixedGap_shift hr hc hw hs]
  exact ⟨le_trans (by positivity) h,
    le_trans (div_le_div_of_nonneg_right (newton_le_sum hr hc hw hs) (Nat.cast_nonneg _)) h⟩

end LiebAll.Rank
