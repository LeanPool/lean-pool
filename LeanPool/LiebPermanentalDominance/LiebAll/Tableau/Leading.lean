/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.CycleAverage

/-!
# The shorter marked recurrence

Subtracting the lower-degree term before the next insertion gives the auxiliary
quantity `leadingY`. The split that creates one fixed letter then cancels
except for a term proportional to the number of active labels.
-/

public section

namespace Lieb.Tableau

open Equiv Finset Polynomial

variable {n : ℕ}

/-- Chebyshev polynomials of the second kind at half the argument. -/
@[expose] noncomputable def starPoly : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | d + 2 => starPoly (d + 1) * X - starPoly d

/-- Preceding polynomial, with zero before the constant polynomial. -/
@[expose] noncomputable def prevPoly : ℕ → ℂ[X]
  | 0 => 0
  | d + 1 => starPoly d

theorem starPoly_mul_X (d : ℕ) : starPoly d * X = starPoly (d + 1) + prevPoly d := by
  cases d with
  | zero => simp [starPoly, prevPoly]
  | succ d =>
    change starPoly (d + 1) * X = (starPoly (d + 1) * X - starPoly d) + starPoly d
    rw [sub_add_cancel]

theorem markedY_add (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (Q R : ℂ[X]) (xs : List (Fin n)) (cs : List (List (Fin n))) :
    markedY p z i (Q + R) xs cs = markedY p z i Q xs cs + markedY p z i R xs cs := by
  simp only [markedY, cycleTrace, markedTrace, map_add, add_mul, trSpecht_add, add_div, mul_add]

@[simp] theorem markedY_zero (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (xs : List (Fin n)) (cs : List (List (Fin n))) : markedY p z i 0 xs cs = 0 := by
  simp [markedY, cycleTrace, markedTrace, trSpecht, trace_spechtAct]

theorem markedY_fixed_block (p : Nat.Partition n) (z : ℂ) (i a : Fin n)
    (Q : ℂ[X]) (xs : List (Fin n)) (cs : List (List (Fin n))) :
    markedY p z i Q xs ([a] :: cs) =
      ((n - ((i :: xs) ++ cs.flatten).length : ℕ) : ℂ) * z ^ 2 * markedY p z i Q xs cs := by
  have hl : ((i :: xs) ++ ([a] :: cs).flatten).length = ((i :: xs) ++ cs.flatten).length + 1 := by
    simp only [List.length_append, List.length_cons, List.flatten_cons, List.length_nil]
    omega
  unfold markedY
  dsimp only
  rw [hl, Nat.descFactorial_succ, Nat.cast_mul, List.length_cons,
    show ((i :: xs) ++ cs.flatten).length + 1 + 1 + (cs.length + 1) =
      ((i :: xs) ++ cs.flatten).length + 1 + cs.length + 2 by omega, pow_add _ _ 2,
    cycleTrace, cycles_cons, List.formPerm_singleton, one_mul, cycleTrace]
  ring

/-- The leading term in the signed recurrence. -/
@[expose] noncomputable def leadingY (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (d : ℕ) (xs : List (Fin n)) (cs : List (List (Fin n))) : ℂ :=
  markedY p z i (starPoly d) xs cs -
    if xs = [] then 0 else markedY p z i (prevPoly d) xs.dropLast cs

theorem leadingY_nil (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (d : ℕ) (cs : List (List (Fin n))) :
    leadingY p z i d [] cs = markedY p z i (starPoly d) [] cs := by simp [leadingY]

theorem leadingY_append (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (d : ℕ) (xs : List (Fin n)) (a : Fin n) (cs : List (List (Fin n))) :
    leadingY p z i d (xs ++ [a]) cs = markedY p z i (starPoly d) (xs ++ [a]) cs -
      markedY p z i (prevPoly d) xs cs := by simp [leadingY]

theorem leadingY_insert (p : Nat.Partition n) (z : ℂ) (i : Fin n) (d : ℕ)
    (xs : List (Fin n)) (cs : List (List (Fin n))) (h : ((i :: xs) ++ cs.flatten).Nodup)
    {b : Fin n} (hb : b ∉ (i :: xs) ++ cs.flatten) :
    leadingY p z i d (xs ++ [b]) cs = markedY p z i (starPoly (d + 1)) xs cs -
      (∑ j : Fin xs.length, markedY p z i (starPoly d) (xs.take j) (xs.drop j :: cs)) -
      z ^ 2 * ∑ j : Fin cs.length,
        (cs[j].length : ℂ) * markedY p z i (starPoly d) (xs ++ cs[j]) (cs.eraseIdx j) := by
  rw [leadingY_append, markedY_insert p z i _ xs cs h hb, starPoly_mul_X, markedY_add]
  ring

theorem split_append (p : Nat.Partition n) (z : ℂ) (i a : Fin n) (Q : ℂ[X])
    (xs : List (Fin n)) (cs : List (List (Fin n))) :
    ∑ j : Fin (xs ++ [a]).length, markedY p z i Q ((xs ++ [a]).take j) ((xs ++ [a]).drop j :: cs) =
      (∑ j : Fin xs.length, markedY p z i Q (xs.take j) ((xs.drop j ++ [a]) :: cs)) +
        markedY p z i Q xs ([a] :: cs) := by
  rw [Fin.sum_univ_eq_sum_range (fun j =>
      markedY p z i Q ((xs ++ [a]).take j) ((xs ++ [a]).drop j :: cs)),
    Fin.sum_univ_eq_sum_range (fun j =>
      markedY p z i Q (xs.take j) ((xs.drop j ++ [a]) :: cs)), List.length_append,
    List.length_singleton, sum_range_succ, List.take_left, List.drop_left]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [List.take_append_of_le_length (mem_range.mp hj).le,
    List.drop_append_of_le_length (mem_range.mp hj).le]

theorem leadingY_step (p : Nat.Partition n) (z : ℂ) (hz : n * z ^ 2 = 1)
    (i a : Fin n) (d : ℕ) (xs : List (Fin n)) (cs : List (List (Fin n)))
    (h : ((i :: (xs ++ [a])) ++ cs.flatten).Nodup)
    {b : Fin n} (hb : b ∉ (i :: (xs ++ [a])) ++ cs.flatten) :
    leadingY p z i d ((xs ++ [a]) ++ [b]) cs =
      leadingY p z i (d + 1) (xs ++ [a]) cs +
        ((i :: xs) ++ cs.flatten).length * z ^ 2 * markedY p z i (starPoly d) xs cs -
      (∑ j : Fin xs.length, markedY p z i (starPoly d) (xs.take j) ((xs.drop j ++ [a]) :: cs)) -
      z ^ 2 * ∑ j : Fin cs.length,
        (cs[j].length : ℂ) * markedY p z i (starPoly d) ((xs ++ [a]) ++ cs[j]) (cs.eraseIdx j) := by
  have hk : ((i :: xs) ++ cs.flatten).length ≤ n := by
    have hh := Finset.card_le_univ ((i :: (xs ++ [a])) ++ cs.flatten).toFinset
    rw [List.toFinset_card_of_nodup h, Fintype.card_fin] at hh
    simp only [List.length_append, List.length_cons, List.length_nil] at hh ⊢
    omega
  rw [leadingY_insert p z i d _ cs h hb, split_append, markedY_fixed_block, Nat.cast_sub hk,
    leadingY_append, prevPoly]
  linear_combination -(markedY p z i (starPoly d) xs cs) * hz

end Lieb.Tableau
