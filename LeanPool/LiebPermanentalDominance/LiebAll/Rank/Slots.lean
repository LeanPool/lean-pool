/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Differences

/-! # Integer endpoint tests for an arbitrary single price -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The integer forward difference for an endpoint strip configuration. -/
@[expose] def intDiff (q i k lo hi l h : ℕ) : ℤ :=
  if k ≤ i then
    ∑ t ∈ range (i-k+1), (-1 : ℤ)^(i-k-t) * ((i-k).choose t : ℤ) *
      endsProd lo hi l h (q+1-i+t)
  else 0

theorem intDiff_eq (q i k lo hi l h : ℕ) :
    (intDiff q i k lo hi l h : ℚ) =
      diff q i k (fun a => endsProd lo hi l h a) := by
  unfold intDiff diff
  split <;> push_cast <;> rfl

/-- The denominator-cleared inequality for a specified pair of endpoint counts. -/
@[expose] def slot (q r k D E i l : ℕ) : Bool :=
  let h := i-l
  let F := D*(i-k).factorial
  let A := down q i * F
  let B := if i = q then 0 else (-1 : ℤ)^i * (up r i * F : ℕ)
  let C := (if i = q then E else 1) * up r i * down q i
  decide (B * endsProd (q-r) (2*q-2) l h 0 +
    (C : ℤ) * intDiff q i k (q-r) (2*q-2) l h ≤
      (A : ℤ) * endsProd (q-r) (2*q-2) l h (r+q))

/-- Checks the integer slot inequalities for all endpoint counts through width q. -/
@[expose] def slots (q r k D E : ℕ) : Bool :=
  (List.range (q+1)).all fun i => (List.range (i+1)).all fun l => slot q r k D E i l

theorem slots_sound {q r k D E : ℕ} {S : Finset (ℕ × ℕ)} {γ : YoungDiagram}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (ht : slots q r k D E = true) :
    let F : ℚ := D * ((S.card-k).factorial : ℚ)
    let B : ℚ := if S.card = q then 0 else (-1 : ℚ)^S.card * (up r S.card : ℚ) * F
    let C : ℚ := (if S.card = q then (E : ℚ) else 1) * up r S.card * down q S.card
    let T := S.image (shift q)
    B * evals T 0 + C * (((S.card-k).factorial : ℚ) * newtonCoeff q k S) ≤
      (down q S.card : ℚ) * F * evals T (r+q) := by
  dsimp only
  rw [← diff_eq hr hc hw hs k]
  apply diff_bound (shift_bounds hr hc hw hs)
  intro l h hh
  rw [card_image_of_injOn (shift_inj hr hc hw hs)] at hh
  have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw
  have h₁ := List.all_eq_true.mp (List.all_eq_true.mp ht S.card (List.mem_range.mpr (by omega)))
    l (List.mem_range.mpr (by omega))
  unfold slot at h₁
  have h₂ := Int.cast_le (R := ℚ) |>.mpr (of_decide_eq_true h₁)
  rw [show S.card-l = h by omega] at h₂
  split <;> rename_i hc' <;> simp only [hc', ite_true, ite_false] at h₂ ⊢ <;>
    push_cast at h₂ <;> rw [intDiff_eq] at h₂ <;> linarith only [h₂]

theorem proper_slot {q r k D E : ℕ} {S : Finset (ℕ × ℕ)} {γ : YoungDiagram}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (hr' : 0 < r) (hD : 0 < D) (hi : S.card < q) (ht : slots q r k D E = true) :
    newtonCoeff q k S / D ≤ mixedGap q r S := by
  have h := slots_sound hr hc hw hs ht
  dsimp only at h
  simp only [hi.ne, ite_false, evals, Nat.cast_zero, zero_add, one_mul] at h
  rw [mixedGap_shift hr hc hw hs, card_image_of_injOn (shift_inj hr hc hw hs)]
  have hu := up_pos hr' S.card
  have hd := down_pos hi.le
  field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (S.card-k).factorial by positivity)
  linarith only [h]

theorem full_slot {q r k D E : ℕ} {S : Finset (ℕ × ℕ)} {γ : YoungDiagram}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (hr' : 0 < r) (hD : 0 < D) (hi : S.card = q) (ht : slots q r k D E = true) :
    (E : ℚ) * newtonCoeff q k S / D ≤ evals (S.image (shift q)) (r+q) / up r q := by
  have h := slots_sound hr hc hw hs ht
  dsimp only at h
  simp only [hi, ite_true, zero_mul, zero_add] at h
  have hu := up_pos hr' q
  have hd := down_pos (le_refl q)
  rw [div_le_div_iff₀ (by positivity) hu]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (down q q : ℚ) * (q-k).factorial by positivity)
  linarith only [h]

end LiebAll.Rank
