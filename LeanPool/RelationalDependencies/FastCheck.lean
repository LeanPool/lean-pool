/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Defs.LinearOrder
public import LeanPool.RelationalDependencies.Basic

/-!
# Checking a dependency by sorting

`check` compares every pair of rows. With linearly ordered keys and decidable equality on values,
`checkFast` sorts the rows by key and compares neighbours. `checkFast_eq_check` proves that the two
give the same answer on every list of rows.
-/

@[expose] public section

namespace LeanPool.RelationalDependencies

variable {K V : Type*} [DecidableEq V]

/-- Compare each row with the next one. -/
def checkNeighbours [DecidableEq K] : List (K × V) → Bool
  | [] => true
  | [_] => true
  | p :: q :: l => (!(p.1 == q.1) || p.2 == q.2) && checkNeighbours (q :: l)

/-- Sort the rows by key, then compare neighbours. -/
def checkFast [LinearOrder K] (rows : List (K × V)) : Bool :=
  checkNeighbours (rows.mergeSort fun p q ↦ decide (p.1 ≤ q.1))

/-- On rows sorted by key, comparing neighbours is enough. -/
theorem checkNeighbours_iff [PartialOrder K] [DecidableEq K] (l : List (K × V))
    (hl : l.Pairwise fun p q ↦ p.1 ≤ q.1) :
    checkNeighbours l = true ↔ l.Pairwise fun p q ↦ p.1 = q.1 → p.2 = q.2 := by
  induction l with
  | nil => simp [checkNeighbours]
  | cons p l ih =>
    cases l with
    | nil => simp [checkNeighbours]
    | cons q l =>
      obtain ⟨hp, hl'⟩ := List.pairwise_cons.1 hl
      rw [checkNeighbours, Bool.and_eq_true, ih hl', List.pairwise_cons (a := p)]
      have hpq : (!(p.1 == q.1) || p.2 == q.2) = true ↔ (p.1 = q.1 → p.2 = q.2) := by
        simp [imp_iff_not_or]
      rw [hpq]
      refine and_congr_left fun hrest ↦ ?_
      refine Iff.intro (fun h r hr hkey ↦ ?_) (fun h ↦ h q List.mem_cons_self)
      rcases List.mem_cons.1 hr with rfl | hr'
      · exact h hkey
      · have hqr : q.1 ≤ r.1 := (List.pairwise_cons.1 hl').1 r hr'
        have hpq' : p.1 = q.1 := le_antisymm (hp q List.mem_cons_self) (hkey ▸ hqr)
        exact (h hpq').trans ((List.pairwise_cons.1 hrest).1 r hr' (hpq'.symm.trans hkey))

/-- **The fast check is correct.** It accepts exactly the lists on which the dependency holds. -/
theorem checkFast_iff [LinearOrder K] (rows : List (K × V)) :
    checkFast rows = true ↔ ∀ p ∈ rows, ∀ q ∈ rows, p.1 = q.1 → p.2 = q.2 := by
  have hsorted : (rows.mergeSort fun p q ↦ decide (p.1 ≤ q.1)).Pairwise
      fun p q ↦ p.1 ≤ q.1 := by
    refine (List.pairwise_mergeSort (le := fun p q : K × V ↦ decide (p.1 ≤ q.1))
      (fun a b c hab hbc ↦ ?_) (fun a b ↦ ?_) rows).imp fun h ↦ of_decide_eq_true h
    · exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
    · simpa using le_total a.1 b.1
  rw [checkFast, checkNeighbours_iff _ hsorted]
  constructor
  · intro h p hp q hq
    have : Std.Symm fun p q : K × V ↦ p.1 = q.1 → p.2 = q.2 :=
      ⟨fun _ _ hxy hkey ↦ (hxy hkey.symm).symm⟩
    exact h.forall_of_forall (fun _ _ _ ↦ rfl)
      (List.mem_mergeSort.2 hp) (List.mem_mergeSort.2 hq)
  · intro h
    exact List.pairwise_of_forall_mem_list fun p hp q hq ↦
      h p (List.mem_mergeSort.1 hp) q (List.mem_mergeSort.1 hq)

/-- The two checks agree on every list of rows. -/
theorem checkFast_eq_check [LinearOrder K] (rows : List (K × V)) :
    checkFast rows = check rows :=
  Bool.eq_iff_iff.2 ((checkFast_iff rows).trans (check_iff rows).symm)

end LeanPool.RelationalDependencies
