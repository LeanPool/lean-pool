/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.CycleRecursion

/-!
# Normalized branching at the end of a marked cycle

The last label is fixed. Removing it decreases the falling-factorial order
and the number of cycles by one.
-/

public section

namespace Lieb.Tableau

open Equiv Finset Polynomial

variable {n m : ℕ}

/-- Normalized character on a list of cycles, including explicitly listed fixed labels. -/
@[expose] noncomputable def unmarkedY (p : Nat.Partition n) (z : ℂ)
    (cs : List (List (Fin n))) : ℂ :=
  let k := cs.flatten.length
  (n.descFactorial k : ℂ) * z ^ (k + cs.length) * (spechtChar p (cycles cs) / spechtChar p 1)

@[simp] theorem unmarkedY_nil (p : Nat.Partition n) (z : ℂ) : unmarkedY p z [] = 1 := by
  simp [unmarkedY, div_self (spechtChar_one_ne_zero' p)]

@[simp] theorem markedY_one (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (xs : List (Fin n)) (cs : List (List (Fin n))) :
    markedY p z i 1 xs cs = unmarkedY p z ((i :: xs) :: cs) := by
  simp only [markedY, cycleTrace, markedTrace_one, unmarkedY, List.flatten_cons, cycles_cons,
    List.length_cons]
  rw [add_right_comm _ 1, add_assoc]

theorem formPerm_map_castLE (h : n ≤ m) (xs : List (Fin n)) :
    (xs.map (Fin.castLE h)).formPerm = embedPerm h xs.formPerm := by
  induction xs with
  | nil => simp [embedPerm_one]
  | cons a xs ih =>
    cases xs with
    | nil => simp [embedPerm_one]
    | cons b ys =>
      rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons a,
        embedPerm_mul, embedPerm_swap, ← ih]
      rfl

theorem cycles_map_castLE (h : n ≤ m) (cs : List (List (Fin n))) :
    cycles (cs.map (List.map (Fin.castLE h))) = embedPerm h (cycles cs) := by
  induction cs with
  | nil => simp [embedPerm_one]
  | cons xs cs ih =>
    rw [List.map_cons, cycles_cons, cycles_cons, ih, formPerm_map_castLE, embedPerm_mul]

theorem markedY_last (p : Nat.Partition (n + 1)) (z : ℂ) (Q : ℂ[X])
    (cs : List (List (Fin n))) :
    markedY p z (Fin.last n) Q [] (cs.map (List.map (Fin.castLE (Nat.le_succ n)))) =
      ((n + 1 : ℕ) : ℂ) * z ^ 2 *
        ∑ q ∈ parents p, (spechtChar q 1 / spechtChar p 1) *
          Q.eval (z * ((contentSum p : ℂ) - contentSum q)) * unmarkedY q z cs := by
  have hf : (cs.map (List.map (Fin.castLE (Nat.le_succ n)))).flatten.length =
    cs.flatten.length := by
    rw [← List.map_flatten, List.length_map]
  simp only [markedY, List.singleton_append, List.length_cons, hf, List.length_map,
    cycleTrace, List.formPerm_singleton, one_mul, cycles_map_castLE, markedTrace_last,
    Nat.succ_descFactorial_succ, Nat.cast_mul]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  unfold unmarkedY
  dsimp only
  rw [show cs.flatten.length + 1 + 1 + cs.length = 2 + (cs.flatten.length + cs.length) by omega,
    pow_add]
  have hq := spechtChar_one_ne_zero' q
  have hp := spechtChar_one_ne_zero' p
  field_simp

end Lieb.Tableau
