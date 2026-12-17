/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Interpolation
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Shift

/-! # Searching the almost-full strips by affine endpoint tests -/
public section
namespace LiebAll.Rank
open Finset

/-- The recursive search for a direct inequality or a separately certified leaf. -/
@[expose] def treeCheck (a hi C : ℕ) (leaf : Finset ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Finset ℕ → Bool
  | 0, _, A, B, T => decide (B+C ≤ A) || leaf T
  | n+1, lo, A, B, T =>
      if (List.range (n+2)).all (fun i =>
        decide (B * endsProd lo hi i (n+1-i) 0 + C ≤ A * endsProd lo hi i (n+1-i) a))
      then true else
        (List.range (hi+1-n-lo)).all fun j =>
          let x := lo+j
          treeCheck a hi C leaf n (x+1) (A*(a+x)) (B*x) (insert x T)

theorem tree_sound {a hi C n lo A B : ℕ} {leaf : Finset ℕ → Bool} {S T : Finset ℕ}
    (hs : S.card = n) (hb : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi)
    (ht : treeCheck a hi C leaf n lo A B T = true) :
    (B : ℚ) * evals S 0 + C ≤ (A : ℚ) * evals S a ∨ leaf (T ∪ S) = true := by
  induction n generalizing lo A B S T with
  | zero =>
    rw [card_eq_zero.mp hs, union_empty]
    rw [treeCheck, Bool.or_eq_true] at ht
    rcases ht with h|h
    · left
      simpa only [evals, prod_empty, mul_one, Nat.cast_add] using
        (Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true h))
    exact Or.inr h
  | succ n ih =>
    rw [treeCheck] at ht
    split at ht
    · rename_i hc
      left
      apply of_endpoints (P := fun F => (B : ℚ)*F 0 + C ≤ (A : ℚ)*F a) _ hb
      · intro i j h
        have h' := of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_range.mpr (by omega)))
        rw [show n+1-i = j by omega] at h'
        dsimp only
        exact_mod_cast h'
      intro F l x h hl hh h₁ h₂
      have hx : (l : ℚ) < x := by exact_mod_cast hl
      have hy : (x : ℚ) < h := by exact_mod_cast hh
      apply le_of_mul_le_mul_left _ (sub_pos.mpr (hx.trans hy))
      linear_combination ((h : ℚ)-x)*h₁ + ((x : ℚ)-l)*h₂
    have hne := card_pos.mp (show 0 < S.card by omega)
    let x := S.min' hne
    have hx : x ∈ S := S.min'_mem _
    have hx' := hb x hx
    have hsub : S ⊆ Icc x hi := fun y hy => mem_Icc.mpr ⟨S.min'_le y hy, (hb y hy).2⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have ht' := List.all_eq_true.mp ht (x-lo) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le hx'.1] at ht'
    have he : (S.erase x).card = n := by have := card_erase_add_one hx; omega
    have hb' : ∀ y ∈ S.erase x, x+1 ≤ y ∧ y ≤ hi := by
      intro y hy
      obtain ⟨hne', hy'⟩ := mem_erase.mp hy
      exact ⟨lt_of_le_of_ne (S.min'_le y hy') hne'.symm, (hb y hy').2⟩
    rcases ih he hb' ht' with h|h
    · left
      unfold evals
      rw [← mul_prod_erase S _ hx, ← mul_prod_erase S (fun y => (a : ℚ)+y) hx]
      simpa only [evals, Nat.cast_mul, Nat.cast_add, mul_assoc, Nat.cast_zero, zero_add] using h
    right
    rwa [insert_union, ← union_insert, insert_erase hx] at h

/-- Initializes the strip search for the remaining almost-full odd-width cases. -/
@[expose] def oddTree (q : ℕ) (leaf : Finset ℕ → Bool) :=
  let i := q-1
  treeCheck (10+q) (2*q-2) (up 10 i * down q i * (i*(q+(2*q-2))))
    leaf i (q-10) (down q i*6) (up 10 i*6) ∅

theorem odd_tree_bound {q : ℕ} {Y : Finset ℕ} {leaf : Finset ℕ → Bool}
    (hc : Y.card = q - 1) (hb : ∀ x ∈ Y, q - 10 ≤ x ∧ x ≤ 2 * q - 2)
    (ht : oddTree q leaf = true) :
    (∑ x ∈ Y, ((q : ℚ)+x)) / 6 ≤ evals Y (10+q) / up 10 Y.card -
      evals Y 0 / down q Y.card ∨ leaf Y = true := by
  rcases tree_sound hc hb ht with h|h
  · left
    have hsum : (∑ x ∈ Y, ((q : ℚ)+x)) ≤ ((q-1 : ℕ) : ℚ) * (q + ((2*q-2 : ℕ) : ℚ)) := by
      rw [← hc, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x hx => add_le_add_right (Nat.cast_le.mpr (hb x hx).2) _
    rw [hc]
    have hu := up_pos (by decide : 0 < 10) (q-1)
    have hd := down_pos (show q-1 ≤ q by omega)
    apply le_trans (div_le_div_of_nonneg_right hsum (by norm_num))
    push_cast at h
    field_simp
    linarith only [h]
  right
  rwa [empty_union] at h

end LiebAll.Rank
