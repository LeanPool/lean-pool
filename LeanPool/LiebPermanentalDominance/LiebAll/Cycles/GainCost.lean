/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.NewtonPool
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LevelsBound
import Mathlib.Tactic.FieldSimp

/-! # Computing the reflected coefficient at the upper end of a bin -/

public section

namespace LiebAll.Cycles.Width

open Finset Rank

variable {i a k p : ℕ} {e : Levels} {v : Prices}

theorem comb_eq (i k : ℕ) : comb i k = i.choose k := by
  rw [comb,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

theorem down_desc (i k : ℕ) : down i k = i.descFactorial k := by
  unfold down
  induction k with
  | zero => rfl
  | succ k ih => rw [block,ih,Nat.descFactorial_succ,Nat.mul_comm]

theorem Levels.integral_value (h : e.basic v i = true) (he : integral e = true) (p j : ℕ) :
    e.value p j = (↑(e.head/e.den:ℕ):ℚ) := by
  have hd := (Levels.basic_ok h).1
  simp only [integral,decide_eq_true_eq] at he
  rw [Levels.value,show e.entry p j = e.head by simp [Levels.entry, he.1],
    Nat.cast_div he.2 (by positivity : (e.den:ℚ) ≠ 0)]

theorem Levels.integral_le (h : e.basic v i = true) :
    e.head/e.den ≤ v.q-i+v.R :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact (Levels.basic_ok h).2.2.2)

/-- The shifted column heights used in the product estimate for a removal. -/
@[expose] def sites (i : ℕ) (f : ℕ → ℚ) (s : ℕ) : ℚ :=
  (↑(i-1-s:ℕ):ℚ) + f s

theorem Levels.site_pos (h : e.basic v i = true) (p : ℕ) :
    Positive i (sites i (e.value p)) := by
  intro j _
  have hd := (Levels.basic_ok h).1
  have he := (Levels.entry_ok h p j).1
  unfold sites Levels.value
  positivity

private theorem evaluation_eq (h : e.basic v i = true) (p a : ℕ) :
    (evaluation e p i a : ℚ) =
      diffProd (range i) (sites i (e.value p)) 0 a * e.den^i := by
  have hd := (Levels.basic_ok h).1
  rw [evaluation,block_prod,diffProd,Function.iterate_zero_apply,
    ← show ∏ _ ∈ range i, (e.den:ℚ) = e.den^i by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  unfold sites Levels.value
  push_cast
  field_simp
  ring

theorem difference_eq (h : e.basic v i = true) (p k a : ℕ) :
    (difference (evaluation e p i) k a : ℚ) =
      diffProd (range i) (sites i (e.value p)) k a * e.den^i := by
  induction k generalizing a with
  | zero => exact evaluation_eq h p a
  | succ k ih =>
    have h₁ : 0 ≤ diffProd (range i) (sites i (e.value p)) (k+1) a :=
      diffProd_nonneg (fun j hj => Levels.site_pos h p j (mem_range.mp hj)) _ (Nat.cast_nonneg _)
    rw [diffProd_succ] at h₁ ⊢
    have he := mul_le_mul_of_nonneg_right (sub_nonneg.mp h₁)
      (pow_nonneg (Nat.cast_nonneg e.den) i)
    rw [difference,Nat.cast_sub,ih,ih,Nat.cast_add,Nat.cast_one,sub_mul]
    apply Nat.cast_le (α := ℚ) |>.mp
    rw [ih,ih,Nat.cast_add,Nat.cast_one]
    exact he

theorem uniform_eq (h : e.basic v i = true) (he : integral e = true) (p a : ℕ)
    (hi : 0 < i) (hk : k ≤ i) :
    diffProd (range i) (sites i (e.value p)) k a =
      (i.factorial:ℚ) * ((i-1+e.head/e.den+a).choose (i-k):ℚ) := by
  induction k generalizing a with
  | zero =>
    have hd := (Levels.basic_ok h).1
    have hp := (Levels.entry_ok h p 0).1
    have hval : 0 < e.head/e.den := by
      apply Nat.cast_pos (α := ℚ) |>.mp
      rw [← Levels.integral_value h he p 0]
      unfold Levels.value
      positivity
    rw [Nat.sub_zero, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      ← down_desc, down_eq (by omega), diffProd, Function.iterate_zero_apply]
    apply prod_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [sites, Levels.integral_value h he, Nat.cast_sub (by omega : j ≤ i-1)]
    push_cast
    ring
  | succ k ih =>
    rw [diffProd_succ,← Nat.cast_add_one,ih _ (by omega), ih _ (by omega),
      show i-1+e.head/e.den+(a+1) = (i-1+e.head/e.den+a)+1 by omega,
      show i-k = (i-(k+1))+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
    ring

theorem reflectedCost_eq (h : e.basic v i = true) (p : ℕ)
    (hi : 0 < i) (hk : k ≤ i) :
    0 < (reflectedCost e p i k).2 ∧
      (reflectedCost e p i k).1 / ((reflectedCost e p i k).2:ℚ) =
        diffProd (range i) (sites i (e.value p)) k 0 / k.factorial := by
  have hd := (Levels.basic_ok h).1
  have hpos := Nat.factorial_pos k
  unfold reflectedCost
  split
  · rename_i he
    have hu := uniform_eq h he p 0 hi hk
    simp only [Nat.cast_zero,Nat.add_zero] at hu
    simp only [comb_eq,Nat.cast_mul,hu, and_iff_right hpos]
  simp only [difference_eq h, Nat.cast_zero,Nat.cast_mul,Nat.cast_pow]
  refine ⟨by positivity,?_⟩
  field_simp

end LiebAll.Cycles.Width
