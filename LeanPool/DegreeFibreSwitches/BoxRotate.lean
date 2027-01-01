/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxTransport
public import LeanPool.DegreeFibreSwitches.BoxArcs
public import LeanPool.DegreeFibreSwitches.BoxOrder

/-! # Apply the two-arc test to any positions in the cyclic order -/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {a s : Fin n} {l w r : List (Fin n)}

theorem Critical.restart (h : Critical c a w) (eq : a :: w = l ++ s :: r) :
    Critical c s (r ++ l) ∧ (walk a w a).Perm (walk s (r ++ l) s) := by
  cases l with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rw [List.append_nil]
    exact ⟨h,List.Perm.refl _⟩
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    refine ⟨h.rotate, ?_⟩
    rw [walk_split, walk_split s r]
    exact List.perm_append_comm

theorem Critical.regular (h : Critical c a w) : Regular c a w := by
  apply regular_of_positions
  intro pre s u t v eq
  obtain ⟨rot, p⟩ := h.restart eq
  rw [List.append_assoc, List.cons_append] at rot p
  have pair := rot.at_pair
  exact ⟨pair.1, fun he hn hc => p.mem_iff.mpr (pair.2 he hn hc)⟩

theorem repeat_split {α : Type} (xs : List α) (h : ¬ xs.Nodup) :
    ∃ (pre : List α) (s : α) (u v : List α), xs = pre ++ s :: (u ++ s :: v) := by
  induction xs with
  | nil => exact False.elim (h List.nodup_nil)
  | cons s xs ih =>
    by_cases hs : s ∈ xs
    · obtain ⟨u,v,eq⟩ := List.append_of_mem hs
      exact ⟨[],s,u,v,by simp only [eq,List.nil_append]⟩
    · obtain ⟨pre,t,u,v,eq⟩ := ih (fun nd => h (List.nodup_cons.mpr ⟨hs,nd⟩))
      exact ⟨s :: pre,t,u,v,congrArg (List.cons s) eq⟩

end DegreeBox
