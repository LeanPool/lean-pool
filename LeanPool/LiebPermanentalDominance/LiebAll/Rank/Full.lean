/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Corners

/-!
# The full-strip test for the first Schmidt price

The ratio d/(a+d) is increasing. At any node, test the largest possible remaining
contents before branching over the smallest remaining content. A surviving leaf
uses the actual largest content to bound the gain.
-/

public section
namespace LiebAll.Rank
open Finset

/-- The shifted product obtained by taking successive values from the upper end of an interval. -/
@[expose] def top (hi a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => top (hi-1) a n * (a+hi)

theorem prune {a hi n A B : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hs : S.card = n) (hb : ∀ x ∈ S, x ≤ hi)
    (ht : B * top hi 0 n ≤ A * top hi a n) :
    B * (∏ x ∈ S, x) ≤ A * ∏ x ∈ S, (a+x) := by
  induction n generalizing A B hi S with
  | zero =>
    rw [card_eq_zero.mp hs]
    simpa [top] using ht
  | succ n ih =>
    have hne := card_pos.mp (show 0 < S.card by omega)
    let x := S.max' hne
    have hx : x ∈ S := S.max'_mem _
    have hx' := hb x hx
    rw [← mul_prod_erase S _ hx, ← mul_prod_erase S (fun y => a+y) hx,
      ← mul_assoc, ← mul_assoc]
    apply ih (show (S.erase x).card = n by have := card_erase_add_one hx; omega)
      (hi := hi-1)
    · intro y hy
      have hlt : y < x := lt_of_le_of_ne (S.le_max' y (mem_erase.mp hy).2) (mem_erase.mp hy).1
      omega
    simp only [top, zero_add] at ht
    apply le_of_mul_le_mul_left _ (show 0 < a + hi by omega)
    calc
      _ = (B * top (hi-1) 0 n) * ((a+hi) * x) := by ring
      _ ≤ (B * top (hi-1) 0 n) * ((a+x) * hi) := by apply Nat.mul_le_mul_left; nlinarith
      _ = (a+x) * (B * (top (hi-1) 0 n * hi)) := by ring
      _ ≤ (a+x) * (A * (top (hi-1) a n * (a+hi))) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring

/-- Recursively explores the full-strip configurations or certifies them with product bounds. -/
@[expose] def visit (a q hi D C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, A, B, U, V, W =>
      decide (B*D*V + C*W*V ≤ A*D*V + C*q*(hi+2-lo)*U)
  | n+1, lo, A, B, U, V, W =>
      if B * top hi 0 (n+1) ≤ A * top hi a (n+1) then true else
        (List.range (hi+1-n-lo)).all fun j =>
          let x := lo+j
          visit a q hi D C n (x+1) (A*(a+x)) (B*x) (U*(x+1)) (V*(hi+1-x)) (W+(q+x))

/-- Initializes the integer comparison over all full strips of width q. -/
@[expose] def fullCheck (q r D : ℕ) : Bool :=
  visit (r+q) q (2*q-2) D (up r q * down q q) q (q-r) (down q q) (up r q) 1 1 0

private theorem visit_sound {a q hi D C n lo A B U V W : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hlo : lo ≤ hi + 2) (hs : S.card = n) (hb : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi)
    (ht : visit a q hi D C n lo A B U V W = true) :
    B * (∏ x ∈ S, x) ≤ A * (∏ x ∈ S, (a+x)) ∨
      ∃ m : ℕ, m + lo ≤ hi+2 ∧ (∀ x ∈ S, m+x ≤ hi+1) ∧
        (B * (∏ x ∈ S, x))*D*(V * ∏ x ∈ S, (hi+1-x)) +
          C*(W + ∑ x ∈ S, (q+x))*(V * ∏ x ∈ S, (hi+1-x)) ≤
        (A * (∏ x ∈ S, (a+x)))*D*(V * ∏ x ∈ S, (hi+1-x)) +
          C*q*m*(U * ∏ x ∈ S, (x+1)) := by
  induction n generalizing lo A B U V W S with
  | zero =>
    rw [card_eq_zero.mp hs]
    rw [visit] at ht
    right
    refine ⟨hi+2-lo, by omega, by simp, ?_⟩
    simpa using of_decide_eq_true ht
  | succ n ih =>
    rw [visit] at ht
    split at ht
    · exact Or.inl (prune ha hs (fun x hx => (hb x hx).2) (by assumption))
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
    rw [← mul_prod_erase S _ hx, ← mul_prod_erase S (fun y => a+y) hx,
      ← mul_prod_erase S (fun y => hi+1-y) hx, ← mul_prod_erase S (fun y => y+1) hx,
      ← add_sum_erase S (fun y => q+y) hx]
    rcases ih (by omega : x+1 ≤ hi+2) he hb' ht' with h | ⟨m, hm, hm', hm''⟩
    · left
      simpa only [mul_assoc] using h
    · right
      refine ⟨m, by omega, ?_, ?_⟩
      · intro y hy
        by_cases hyx : y = x
        · omega
        exact hm' y (mem_erase.mpr ⟨hyx, hy⟩)
      simpa only [mul_assoc, add_assoc] using hm''


theorem full_bound {S : Finset ℕ} {q r D : ℕ}
    (hc : fullCheck q r D = true) (hr : 0 < r) (hD : 0 < D)
    (hi : S.card = q) (hb : ∀ x ∈ S, q - r ≤ x ∧ x ≤ 2 * q - 2) :
    let H := (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r q -
      (∏ x ∈ S, (x : ℚ)) / down q q
    0 ≤ H ∨ ∃ m : ℕ, (∀ x ∈ S, m+x ≤ 2*q-2+1) ∧
      (∑ x ∈ S, ((q : ℚ) + x)) / D ≤ H +
        (q * (m : ℚ) * ∏ x ∈ S, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) / D := by
  dsimp only
  have hu := up_pos hr q
  have hd := down_pos (le_refl q)
  unfold fullCheck at hc
  rcases visit_sound (by omega : 0 < r+q) (by omega : q-r ≤ 2*q-2+2) hi hb hc with
    h | ⟨m, _, hm, h⟩
  · left
    rw [sub_nonneg, div_le_div_iff₀ hd hu]
    have h' := Nat.cast_le (α := ℚ) |>.mpr h
    push_cast at h'
    simpa only [Nat.cast_add, mul_comm] using h'
  · right
    refine ⟨m, hm, ?_⟩
    have hv : 0 < ∏ x ∈ S, ((2*q-2+1-x : ℕ) : ℚ) := by
      refine prod_pos fun x hx => Nat.cast_pos.mpr ?_
      have := (hb x hx).2
      omega
    have h' := Nat.cast_le (α := ℚ) |>.mpr h
    push_cast at h'
    rw [prod_div_distrib]
    simp only [Nat.cast_add]
    field_simp
    linarith only [h']

end LiebAll.Rank
