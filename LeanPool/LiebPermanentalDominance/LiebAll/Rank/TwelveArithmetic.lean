/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveFast

/-! # Correctness of the integer comparisons at width twelve -/
public section
namespace LiebAll.Rank.Twelve
open Finset

theorem prodN_eq (f : ℕ → ℕ) (T : List ℕ) (h : T.Nodup) :
    prodN f T = ∏ x ∈ T.toFinset, f x := by
  induction T with
  | nil => simp [prodN]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp h
    simp [prodN,ih hxs,prod_insert,hx]

theorem altern_eq (f : ℕ → ℕ) (n : ℕ) :
    (altern f n : ℚ) - (if n = 0 then 0 else (altern f (n-1) : ℚ)) =
      ∑ j ∈ range (n+1), (-1 : ℚ)^(n-j) * f j := by
  induction n with
  | zero => simp [altern]
  | succ n ih =>
    rw [sum_range_succ]
    have hn : (∑ j ∈ range (n+1), (-1 : ℚ)^(n+1-j) * f j) =
        -(∑ j ∈ range (n+1), (-1 : ℚ)^(n-j) * f j) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [show n+1-j = n-j+1 by have := mem_range.mp hj; omega, pow_succ]
      ring
    rw [hn,← ih]
    cases n <;> simp [altern] <;> ring

theorem coeffN_eq (T : List ℕ) (k : ℕ) (h : T.Nodup) :
    (coeffN T k : ℚ) = T.length.factorial * coeff T.toFinset k := by
  unfold coeffN coeff diff
  rw [List.toFinset_card_of_nodup h]
  dsimp only
  split
  · rename_i hk
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_natCast, apply_ite Int.cast,
      Int.cast_natCast, Int.cast_zero, altern_eq, ← Nat.factorial_mul_descFactorial hk,
        Nat.cast_mul]
    simp only [valN,prodN_eq _ _ h, Nat.cast_mul, value]
    field_simp
  · simp

theorem paymentN_eq (T : List ℕ) (P : Plan) (h : T.Nodup) (hi : T.length ≤ 12)
    (hb : ∀ x ∈ T.toFinset, x ≤ 22) :
    (paymentN T P : ℚ) = (adjDen T : ℚ) * T.length.factorial * payment T.toFinset P := by
  have hd : 0 < (prodN (23-·) T : ℚ) := by
    rw [prodN_eq _ _ h, Nat.cast_pos]
    exact prod_pos fun x hx => Nat.sub_pos_of_lt (Nat.lt_succ_of_le (hb x hx))
  have he : 0 < ((35-T.length : ℕ) : ℚ) := by rw [Nat.cast_pos]; omega
  induction P with
  | nil => simp [paymentN,payment]
  | cons v P ih =>
    obtain ⟨b,k,p⟩ := v
    simp only [paymentN,payment,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
      Int.cast_natCast, Nat.cast_mul, coeffN_eq _ _ h] at *
    rw [ih,mul_add]
    congr 1
    simp only [adjNum,adjDen,adjust,List.toFinset_card_of_nodup h,apply_ite Nat.cast,
      Nat.cast_mul,← prodN_eq (23-·) T h,← prodN_eq (22-·) T h]
    split <;> field_simp

theorem properOK_sound (T : List ℕ) (P : Plan) (h : T.Nodup) (hi : T.length ≤ 12)
    (hb : ∀ x ∈ T.toFinset, x ≤ 22) (hp : properOK T P) :
    payment T.toFinset P ≤ 10^12 * gap T.toFinset := by
  have hd : 0 < (adjDen T : ℚ) := by
    rw [adjDen,prodN_eq _ _ h, Nat.cast_pos]
    exact mul_pos (by omega) (prod_pos fun x hx => Nat.sub_pos_of_lt (Nat.lt_succ_of_le (hb x hx)))
  have ha := up_pos (by decide : 0 < 10) T.length
  have hc := down_pos hi
  have hh := (Int.cast_le (R := ℚ)).mpr (of_decide_eq_true hp)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    paymentN_eq _ _ h hi hb, valN, prodN_eq _ _ h] at hh
  rw [gap,List.toFinset_card_of_nodup h]
  unfold value
  field_simp
  apply le_of_mul_le_mul_left _ (mul_pos hd (show 0 < (T.length.factorial : ℚ) by positivity))
  linarith only [hh]

end LiebAll.Rank.Twelve
