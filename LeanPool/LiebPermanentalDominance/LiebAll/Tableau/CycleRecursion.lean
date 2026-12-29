/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.CycleTrace

/-!
# Signed recursion for a marked cycle

The scaling variable `z` stands for the
inverse square root of the ambient order. The blocks themselves record the
labels, so repeated cycle lengths contribute with multiplicity.
-/

public section

namespace Lieb.Tableau

open Equiv Finset Polynomial

variable {n : ℕ}

theorem cycleTrace_insert (p : Nat.Partition n) (z : ℂ) (i : Fin n) (Q : ℂ[X])
    (xs : List (Fin n)) (cs : List (List (Fin n))) (h : ((i :: xs) ++ cs.flatten).Nodup)
    {b : Fin n} (hb : b ∉ (i :: xs) ++ cs.flatten) :
    cycleTrace p z i (Q * X) xs cs =
      z * (((n - ((i :: xs) ++ cs.flatten).length : ℕ) : ℂ) *
        cycleTrace p z i Q (xs ++ [b]) cs +
        ((∑ j : Fin xs.length, cycleTrace p z i Q (xs.take j) (xs.drop j :: cs)) +
        ∑ j : Fin cs.length,
          (cs[j].length : ℂ) * cycleTrace p z i Q (xs ++ cs[j]) (cs.eraseIdx j))) := by
  let A := ((i :: xs) ++ cs.flatten).toFinset
  have hi : i ∈ A := by simp [A]
  have hb' : b ∉ A := by simpa only [A, List.mem_toFinset] using hb
  have hs : ((i :: xs).formPerm * cycles cs).supportFinset ⊆ A := by
    intro a ha
    by_contra hnot
    have hni : a ∉ (i :: xs) ++ cs.flatten := fun e => hnot (List.mem_toFinset.mpr e)
    rw [List.mem_append, not_or] at hni
    apply Perm.mem_supportFinset_iff.mp ha
    rw [Perm.mul_apply, cycles_fixed hni.2, List.formPerm_apply_of_notMem hni.1]
  have hA : A.erase i = xs.toFinset ∪ cs.flatten.toFinset := by
    have hni : i ∉ xs ++ cs.flatten := by rw [List.cons_append] at h; exact h.notMem
    have hu : i ∉ (xs ++ cs.flatten).toFinset := fun e => hni (List.mem_toFinset.mp e)
    rw [show A = insert i (xs ++ cs.flatten).toFinset by simp only [A, List.cons_append,
      List.toFinset_cons], erase_insert hu, List.toFinset_append]
  have hd : Disjoint xs.toFinset cs.flatten.toFinset := by
    refine disjoint_left.2 fun a ha he => h.disjoint ?_ (List.mem_toFinset.mp he)
    exact List.mem_cons_of_mem i (List.mem_toFinset.mp ha)
  have he : swap b i * ((i :: xs).formPerm * cycles cs) =
      (i :: (xs ++ [b])).formPerm * cycles cs := by
    have hj := formPerm_join i b xs [] (fun e => hb (List.mem_append_left _ e))
    rw [List.formPerm_singleton, mul_one] at hj
    rw [← mul_assoc, hj]
  obtain ⟨hx, _, _⟩ := List.nodup_append'.mp h
  rw [cycleTrace, markedTrace_insert p z i Q _ A hi hs hb', hA, sum_union hd,
    sum_cycle_splits p z i Q xs cs hx, sum_cycle_joins p z i Q xs cs h, he,
    show A.card = _ from List.toFinset_card_of_nodup h]
  rfl

/-- The marked trace normalization at scale `z`. -/
@[expose] noncomputable def markedY (p : Nat.Partition n) (z : ℂ) (i : Fin n)
    (Q : ℂ[X]) (xs : List (Fin n)) (cs : List (List (Fin n))) : ℂ :=
  let k := ((i :: xs) ++ cs.flatten).length
  (n.descFactorial k : ℂ) * z ^ (k + 1 + cs.length) * cycleTrace p z i Q xs cs

theorem length_eraseIdx_flatten (cs : List (List (Fin n))) (j : Fin cs.length) :
    cs[j].length + (cs.eraseIdx j).flatten.length = cs.flatten.length := by
  induction cs with
  | nil => exact Fin.elim0 j
  | cons xs cs ih =>
    cases j using Fin.cases with
    | zero => exact (List.length_append (as := xs) (bs := cs.flatten)).symm
    | succ j =>
      change cs[j].length + (xs ++ (cs.eraseIdx j).flatten).length = (xs ++ cs.flatten).length
      rw [List.length_append, List.length_append, add_left_comm, ih j]

theorem markedY_insert (p : Nat.Partition n) (z : ℂ) (i : Fin n) (Q : ℂ[X])
    (xs : List (Fin n)) (cs : List (List (Fin n))) (h : ((i :: xs) ++ cs.flatten).Nodup)
    {b : Fin n} (hb : b ∉ (i :: xs) ++ cs.flatten) :
    markedY p z i Q (xs ++ [b]) cs = markedY p z i (Q * X) xs cs -
      (∑ j : Fin xs.length, markedY p z i Q (xs.take j) (xs.drop j :: cs)) -
      z ^ 2 * ∑ j : Fin cs.length,
        (cs[j].length : ℂ) * markedY p z i Q (xs ++ cs[j]) (cs.eraseIdx j) := by
  let k := ((i :: xs) ++ cs.flatten).length
  let d := (n.descFactorial k : ℂ) * z ^ (k + 1 + cs.length)
  have hb' : markedY p z i Q (xs ++ [b]) cs =
      d * z * (n - k : ℕ) * cycleTrace p z i Q (xs ++ [b]) cs := by
    have hlen : ((i :: (xs ++ [b])) ++ cs.flatten).length = k + 1 := by
      simp only [k, List.length_append, List.length_cons, List.length_nil]
      omega
    unfold markedY
    dsimp only
    rw [hlen, Nat.descFactorial_succ, Nat.cast_mul,
      show k + 1 + 1 + cs.length = k + 1 + cs.length + 1 by omega, pow_succ]
    unfold d
    ring
  have hsplit : ∀ j : Fin xs.length,
      markedY p z i Q (xs.take j) (xs.drop j :: cs) =
        d * z * cycleTrace p z i Q (xs.take j) (xs.drop j :: cs) := by
    intro j
    have hl : ((i :: xs.take j) ++ (xs.drop j :: cs).flatten).length = k := by
      simp only [k, List.length_append, List.length_cons, List.flatten_cons, List.length_take,
        List.length_drop]
      omega
    unfold markedY
    dsimp only
    rw [hl, List.length_cons, ← add_assoc, pow_succ]
    unfold d
    ring
  have hjoin : ∀ j : Fin cs.length, z ^ 2 *
      ((cs[j].length : ℂ) * markedY p z i Q (xs ++ cs[j]) (cs.eraseIdx j)) =
        d * z * ((cs[j].length : ℂ) * cycleTrace p z i Q (xs ++ cs[j]) (cs.eraseIdx j)) := by
    intro j
    have hl : ((i :: (xs ++ cs[j])) ++ (cs.eraseIdx j).flatten).length = k := by
      have := length_eraseIdx_flatten cs j
      simp only [k, List.length_append, List.length_cons]
      omega
    have he : k + 1 + cs.length + 1 = k + 1 + (cs.eraseIdx j).length + 2 := by
      rw [List.length_eraseIdx_of_lt j.isLt]
      have := j.isLt
      omega
    unfold markedY d
    dsimp only
    rw [hl]
    have hh := congrArg (fun m => z ^ m) he
    rw [pow_succ, pow_add _ _ 2] at hh
    linear_combination -(cs[j].length : ℂ) * (n.descFactorial k : ℂ) *
      cycleTrace p z i Q (xs ++ cs[j]) (cs.eraseIdx j) * hh
  rw [hb', mul_sum, sum_congr rfl (fun j _ => hjoin j),
    sum_congr rfl (fun j _ => hsplit j), ← mul_sum, ← mul_sum]
  change _ = d * cycleTrace p z i (Q * X) xs cs - _ - _
  rw [cycleTrace_insert p z i Q xs cs h hb]
  unfold k
  ring

end Lieb.Tableau
