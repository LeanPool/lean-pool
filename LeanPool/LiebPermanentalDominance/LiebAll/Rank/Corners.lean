/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Price

/-!
# Endpoint tests for the proper strips

We shift each content by q − 1. The inequality is affine in each shifted content.
-/

public section
namespace LiebAll.Rank
open Finset

/-- The product of the values at the first n offsets. -/
@[expose] def block (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => block f n * f n

/-- The sum of the values at the first n offsets. -/
@[expose] def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem block_prod (f : ℕ → ℕ) (n : ℕ) : (block f n : ℚ) = ∏ j ∈ range n, (f j : ℚ) := by
  induction n with
  | zero => simp [block]
  | succ n ih => rw [block, Nat.cast_mul, ih, prod_range_succ]

/-- The shifted product for a subset made of a lower prefix and upper suffix of an interval. -/
@[expose] def endsProd (lo hi l h a : ℕ) : ℕ :=
  block (fun j => a + (lo + j)) l * block (fun j => a + (hi - j)) h

/-- The shifted sum for the lower-prefix and upper-suffix configuration of a strip. -/
@[expose] def endsSum (lo hi l h q : ℕ) : ℕ :=
  total (fun j => q + (lo + j)) l + total (fun j => q + (hi - j)) h

private def fits (lo hi l h a q : ℕ) (A B C : ℚ) (S : Finset ℕ) : Prop :=
  A * endsProd lo hi l h a * (∏ x ∈ S, ((a : ℚ) + x)) -
  B * endsProd lo hi l h 0 * (∏ x ∈ S, (x : ℚ)) -
  C * (endsSum lo hi l h q + (∑ x ∈ S, ((q : ℚ) + x))) ≥ 0

private theorem fits_of_ends {lo hi l h a q : ℕ} {A B C : ℚ} {S : Finset ℕ}
    (hb : ∀ x ∈ S, lo + l ≤ x ∧ x + h ≤ hi)
    (hc : ∀ u v : ℕ, l ≤ u → h ≤ v → u + v = S.card + l + h →
      fits lo hi u v a q A B C ∅) :
    fits lo hi l h a q A B C S := by
  induction S using Finset.strongInductionOn generalizing l h with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact hc l h le_rfl le_rfl (by simp)
    let L := lo + l
    let H := hi - h
    have step (x : ℕ) (hx : x ∈ S) (hl : ∀ t ∈ S.erase x, L < t) :
        fits lo hi (l+1) h a q A B C (S.erase x) := by
      apply ih _ (erase_ssubset hx)
      · intro t ht
        have := hl t ht
        have := (hb t (mem_erase.mp ht).2).2
        unfold L at *
        omega
      intro u v hu hv huv
      have := card_erase_add_one hx
      exact hc u v (by omega) hv (by omega)
    have step' (x : ℕ) (hx : x ∈ S) (hh : ∀ t ∈ S.erase x, t < H) :
        fits lo hi l (h+1) a q A B C (S.erase x) := by
      apply ih _ (erase_ssubset hx)
      · intro t ht
        have := hh t ht
        have := (hb t (mem_erase.mp ht).2).1
        unfold H at *
        omega
      intro u v hu hv huv
      have := card_erase_add_one hx
      exact hc u v hu (by omega) (by omega)
    let F (T : Finset ℕ) (x : ℕ) :=
      A * endsProd lo hi l h a * ((a : ℚ) + x) * (∏ y ∈ T, ((a : ℚ) + y)) -
      B * endsProd lo hi l h 0 * x * (∏ y ∈ T, (y : ℚ)) -
      C * (endsSum lo hi l h q + ((q : ℚ) + x) + (∑ y ∈ T, ((q : ℚ) + y)))
    have key (x : ℕ) (hx : x ∈ S) : 0 ≤ F (S.erase x) x → fits lo hi l h a q A B C S := by
      unfold fits F
      rw [← mul_prod_erase S _ hx, ← mul_prod_erase S (fun y => (y : ℚ)) hx,
        ← add_sum_erase S _ hx]
      simp only [mul_assoc, add_assoc, ge_iff_le, imp_self]
    have left (x : ℕ) (hx : x ∈ S) (hl : ∀ t ∈ S.erase x, L < t) :
        0 ≤ F (S.erase x) L := by
      have h₁ := step x hx hl
      simpa only [fits, F, L, endsProd, endsSum, block, total, Nat.cast_mul, Nat.cast_add,
        Nat.cast_zero, add_zero, zero_add, ge_iff_le, mul_assoc, mul_comm, mul_left_comm, add_assoc,
        add_comm, add_left_comm] using h₁
    have right (x : ℕ) (hx : x ∈ S) (hh : ∀ t ∈ S.erase x, t < H) :
        0 ≤ F (S.erase x) H := by
      have h₁ := step' x hx hh
      simpa only [fits, F, H, endsProd, endsSum, block, total, Nat.cast_mul, Nat.cast_add,
        Nat.cast_zero, add_zero, zero_add, ge_iff_le, mul_assoc, mul_comm, mul_left_comm, add_assoc,
        add_comm, add_left_comm] using h₁
    by_cases hl : L ∈ S
    · exact key _ hl (left _ hl fun t ht => lt_of_le_of_ne (hb t (mem_erase.mp ht).2).1
        (mem_erase.mp ht).1.symm)
    have hH (t : ℕ) (ht : t ∈ S) : t ≤ H := Nat.le_sub_of_add_le (hb t ht).2
    by_cases hh : H ∈ S
    · exact key _ hh (right _ hh fun t ht => lt_of_le_of_ne (hH t (mem_erase.mp ht).2)
        (mem_erase.mp ht).1)
    obtain ⟨x, hx⟩ := hne
    apply key x hx
    have hl' (t : ℕ) (ht : t ∈ S) : L < t :=
      lt_of_le_of_ne (hb t ht).1 fun e => hl (e.symm ▸ ht)
    have hh' (t : ℕ) (ht : t ∈ S) : t < H :=
      lt_of_le_of_ne (hH t ht) fun e => hh (e ▸ ht)
    have h₁ := left x hx fun t ht => hl' t (mem_erase.mp ht).2
    have h₂ := right x hx fun t ht => hh' t (mem_erase.mp ht).2
    have hxL : (L : ℚ) < x := by exact_mod_cast hl' x hx
    have hxH : (x : ℚ) < H := by exact_mod_cast hh' x hx
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr (hxL.trans hxH))
    unfold F at *
    linear_combination (H - (x : ℚ)) * h₁ + ((x : ℚ) - L) * h₂


/-- The rising factorial with first term r and i factors. -/
@[expose] def up (r i : ℕ) := block (fun j => r + j) i
/-- The natural-number falling factorial with first term q and i factors. -/
@[expose] def down (q i : ℕ) := block (fun j => q - j) i

theorem up_eq (r i : ℕ) : (up r i : ℚ) = ∏ j ∈ range i, ((r : ℚ) + j) := by
  simp only [up, block_prod, Nat.cast_add]

theorem down_eq {q i : ℕ} (hi : i ≤ q) : (down q i : ℚ) = ∏ j ∈ range i, ((q : ℚ) - j) := by
  rw [down, block_prod]
  exact prod_congr rfl fun j hj => Nat.cast_sub (by have := mem_range.mp hj; omega)

theorem up_pos {r : ℕ} (hr : 0 < r) (i : ℕ) : 0 < (up r i : ℚ) := by
  rw [up_eq]
  exact prod_pos fun _ _ => by positivity

theorem down_pos {q i : ℕ} (hi : i ≤ q) : 0 < (down q i : ℚ) := by
  rw [down_eq hi]
  refine prod_pos fun j hj => sub_pos.mpr ?_
  exact_mod_cast (mem_range.mp hj).trans_le hi

/-- Checks the rank inequality for a strip supported at the two ends of the interval. -/
@[expose] def cornerCheck (q r D i l : ℕ) : Bool :=
  let hi := 2*q-2
  let lo := q-r
  let h := i-l
  let a := down q i * D * endsProd lo hi l h (r+q)
  let b := up r i * D * endsProd lo hi l h 0
  let c := up r i * down q i * endsSum lo hi l h q
  if i % 2 = 0 then decide (b + c ≤ a) else decide (c ≤ a + b)

/-- Checks the rank inequality for all endpoint configurations of a proper strip. -/
@[expose] def properCheck (q r D : ℕ) : Bool :=
  (List.range q).all fun i => (List.range (i+1)).all fun l => cornerCheck q r D i l

theorem corner_bound {S : Finset ℕ} {q r D : ℕ}
    (hc : (List.range (S.card + 1)).all (cornerCheck q r D S.card) = true) (hr : 0 < r) (hD : 0 < D)
    (hi : S.card ≤ q) (hb : ∀ x ∈ S, q - r ≤ x ∧ x ≤ 2 * q - 2) :
    (∑ x ∈ S, ((q : ℚ) + x)) / D ≤
      (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r S.card -
      (-1 : ℚ)^S.card * (∏ x ∈ S, (x : ℚ)) / down q S.card := by
  let i := S.card
  let A : ℚ := down q i * (D : ℚ)
  let B : ℚ := (-1)^i * (up r i : ℚ) * D
  let C : ℚ := up r i * (down q i : ℚ)
  have h : fits (q-r) (2*q-2) 0 0 (r+q) q A B C S := by
    apply fits_of_ends (by simpa using hb)
    intro l k _ _ hl
    have heq : i - l = k := by unfold i; omega
    have hh := List.all_eq_true.mp hc l (List.mem_range.mpr (by unfold i at *; omega))
    change cornerCheck q r D i l = true at hh
    simp only [cornerCheck, heq] at hh
    simp only [fits, A, B, C, prod_empty, sum_empty, mul_one, add_zero, ge_iff_le]
    split at hh
    · rename_i he
      have heven : Even i := Nat.even_iff.mpr he
      rw [heven.neg_one_pow]
      have hq := of_decide_eq_true hh
      have hq' := Nat.cast_le (α := ℚ) |>.mpr hq
      push_cast at hq'
      linarith only [hq']
    · rename_i he
      have hodd : Odd i := Nat.odd_iff.mpr (by omega)
      rw [hodd.neg_one_pow]
      have hq := of_decide_eq_true hh
      have hq' := Nat.cast_le (α := ℚ) |>.mpr hq
      push_cast at hq'
      linarith only [hq']
  simp only [fits, A, B, C, endsProd, endsSum, block, total, mul_one, zero_add, Nat.cast_one,
    Nat.cast_zero, ge_iff_le, i] at h
  have hu := up_pos hr S.card
  have hd := down_pos hi
  field_simp
  linarith only [h]

theorem proper_bound {S : Finset ℕ} {q r D : ℕ}
    (hc : properCheck q r D = true) (hr : 0 < r) (hD : 0 < D)
    (hi : S.card < q) (hb : ∀ x ∈ S, q - r ≤ x ∧ x ≤ 2 * q - 2) :
    (∑ x ∈ S, ((q : ℚ) + x)) / D ≤
      (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r S.card -
      (-1 : ℚ)^S.card * (∏ x ∈ S, (x : ℚ)) / down q S.card := by
  exact corner_bound (List.all_eq_true.mp hc S.card (List.mem_range.mpr hi)) hr hD hi.le hb

end LiebAll.Rank
