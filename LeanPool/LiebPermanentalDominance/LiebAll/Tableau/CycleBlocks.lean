/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.MarkedAverage

/-!
# Splitting and joining cycles in the marked recurrence

A cycle is written as a list starting at its chosen label. Concatenating two
disjoint cycles swaps the two starting labels on the left. This description
also covers cycles of length one.
-/

public section

namespace Lieb.Tableau

open Equiv Finset

variable {n : ℕ}

theorem formPerm_join (i a : Fin n) (xs ys : List (Fin n)) (ha : a ∉ i :: xs) :
    swap a i * ((i :: xs).formPerm * (a :: ys).formPerm) =
      (i :: (xs ++ a :: ys)).formPerm := by
  induction xs generalizing i with
  | nil => rw [List.nil_append, List.formPerm_singleton, one_mul, swap_comm,
      List.formPerm_cons_cons]
  | cons b xs ih =>
    have hab : a ≠ b := fun e => ha (e.symm ▸ by simp)
    have hai : a ≠ i := fun e => ha (e.symm ▸ by simp)
    have hnot : a ∉ b :: xs := fun h => ha (List.mem_cons_of_mem _ h)
    rw [List.formPerm_cons_cons, mul_assoc (swap i b), ← mul_assoc, swap_mul_eq_mul_swap, swap_inv,
      swap_apply_of_ne_of_ne hai hab, swap_apply_left, List.cons_append,
      List.formPerm_cons_cons, mul_assoc, ih b hnot]

theorem formPerm_split (i a : Fin n) (xs ys : List (Fin n)) (ha : a ∉ i :: xs) :
    swap a i * (i :: (xs ++ a :: ys)).formPerm =
      (i :: xs).formPerm * (a :: ys).formPerm := by
  rw [← formPerm_join _ _ _ _ ha, swap_mul_self_mul]

theorem commute_formPerm {xs ys : List (Fin n)} (h : xs.Disjoint ys) :
    Commute xs.formPerm ys.formPerm := by
  apply Perm.Disjoint.commute
  intro a
  by_cases ha : a ∈ xs
  · exact Or.inr (List.formPerm_apply_of_notMem (h ha))
  · exact Or.inl (List.formPerm_apply_of_notMem ha)

/-- Product of the cycles in a list of blocks. -/
@[expose] noncomputable def cycles (cs : List (List (Fin n))) : Perm (Fin n) :=
  (cs.map List.formPerm).prod

@[simp] theorem cycles_nil : cycles ([] : List (List (Fin n))) = 1 := rfl

theorem cycles_cons (xs : List (Fin n)) (cs : List (List (Fin n))) :
    cycles (xs :: cs) = xs.formPerm * cycles cs := rfl

theorem cycles_fixed {cs : List (List (Fin n))} {i : Fin n} (hi : i ∉ cs.flatten) :
    cycles cs i = i := by
  induction cs with
  | nil => rfl
  | cons xs cs ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at hi
    rw [cycles_cons, Perm.mul_apply, ih hi.2, List.formPerm_apply_of_notMem hi.1]

theorem cycles_extract (cs : List (List (Fin n))) (h : cs.flatten.Nodup) (j : Fin cs.length) :
    cycles cs = cs[j].formPerm * cycles (cs.eraseIdx j) := by
  induction cs with
  | nil => exact Fin.elim0 j
  | cons xs cs ih =>
    rw [List.flatten_cons, List.nodup_append'] at h
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hd : xs.Disjoint cs[j] := fun _ hx hy =>
        h.2.2 hx (List.mem_flatten.2 ⟨cs[j], List.getElem_mem _, hy⟩)
      rw [cycles_cons, ih h.2.1 j, ← mul_assoc, (commute_formPerm hd).eq, mul_assoc]
      rfl

theorem cycles_disjoint {xs : List (Fin n)} {cs : List (List (Fin n))}
    (h : xs.Disjoint cs.flatten) : Commute xs.formPerm (cycles cs) := by
  apply Perm.Disjoint.commute
  intro a
  by_cases ha : a ∈ xs
  · exact Or.inr (cycles_fixed (h ha))
  · exact Or.inl (List.formPerm_apply_of_notMem ha)

theorem cycles_commute (cs : List (List (Fin n))) (h : cs.flatten.Nodup)
    {xs : List (Fin n)} (hx : xs ∈ cs) : Commute xs.formPerm (cycles cs) := by
  induction cs with
  | nil => simp at hx
  | cons ys cs ih =>
    rw [List.flatten_cons, List.nodup_append'] at h
    rw [cycles_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (Commute.refl _).mul_right (cycles_disjoint h.2.2)
    · have hd : ys.Disjoint xs := fun _ hy ha =>
        h.2.2 hy (List.mem_flatten.2 ⟨xs, hx, ha⟩)
      exact (commute_formPerm hd).symm.mul_right (ih h.2.1 hx)

theorem sum_over_flatten (cs : List (List (Fin n))) (h : cs.flatten.Nodup) (f : Fin n → ℂ) :
    ∑ a ∈ cs.flatten.toFinset, f a = ∑ j : Fin cs.length, ∑ a ∈ cs[j].toFinset, f a := by
  induction cs with
  | nil => simp
  | cons xs cs ih =>
    rw [List.flatten_cons, List.nodup_append'] at h
    have hd : Disjoint xs.toFinset cs.flatten.toFinset :=
      disjoint_left.2 fun a hx hy => h.2.2 (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    rw [List.flatten_cons, List.toFinset_append, sum_union hd, ih h.2.1]
    change _ = ∑ j : Fin (cs.length + 1), ∑ a ∈ (xs :: cs)[j].toFinset, f a
    rw [Fin.sum_univ_succ]
    rfl

theorem formPerm_moves_head {i a : Fin n} {xs : List (Fin n)}
    (h : (i :: xs).Nodup) (ha : a ∈ i :: xs) :
    ∃ d : ℕ, ((i :: xs).formPerm ^ d) i = a := by
  obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem ha
  exact ⟨d, by simp only [List.formPerm_pow_apply_head _ _ h, Nat.mod_eq_of_lt hd]⟩

end Lieb.Tableau
