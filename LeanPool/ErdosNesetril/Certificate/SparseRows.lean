/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.DegreeTable
public import LeanPool.ErdosNesetril.Certificate.SparseSum

/-! Sorting sparse rows and removing zero entries preserves all
coefficients. -/

@[expose] public section

namespace EN.Certificate

variable {K R : Type*} [DecidableEq K] [AddCommMonoid R]

private theorem sparseCoefficient_none (p : K) (l : List (K × R))
    (h : ∀ x ∈ l, x.1 ≠ p) : sparseCoefficient p l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [sparseCoefficient, List.map_cons, List.sum_cons]
    rw [ite_eq_right (h x (List.mem_cons_self ..)), zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- With one entry per key, the sparse coefficient is the value in that entry. -/
theorem sparseCoefficient_some (p : K) (v : R) (l : List (K × R))
    (h : (l.map Prod.fst).Nodup) (hm : (p, v) ∈ l) :
    sparseCoefficient p l = v := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    have hc := List.nodup_cons.mp (show (x.1 :: l.map Prod.fst).Nodup from h)
    rcases List.mem_cons.mp hm with he | he
    · subst x
      simp only [sparseCoefficient, List.map_cons, List.sum_cons]
      have hz : sparseCoefficient p l = 0 := sparseCoefficient_none p l (fun z hz hzp =>
        hc.1 (List.mem_map.mpr ⟨z, hz, hzp⟩))
      rw [show (l.map fun x => if x.1 = p then x.2 else 0).sum = 0 from hz, add_zero]
      simp
    · have hn : x.1 ≠ p := fun hx => hc.1 (List.mem_map.mpr ⟨(p, v), he, hx.symm⟩)
      simp only [sparseCoefficient, List.map_cons, List.sum_cons, ite_eq_right hn, zero_add]
      exact ih hc.2 he

variable [BEq K] [LawfulBEq K] [Hashable K]

/-- The entries of a hash map are an exact sparse representation. -/
theorem sparseCoefficient_toList (m : Std.HashMap K R) (p : K) :
    sparseCoefficient p m.toList = m.getD p 0 := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases hp : m[p]? with
  | none =>
    apply sparseCoefficient_none
    intro x hx he
    obtain ⟨k, v⟩ := x
    change k = p at he
    subst k
    have hh := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hx
    rw [hp] at hh
    contradiction
  | some v =>
    apply sparseCoefficient_some
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      simpa only [beq_eq_false_iff_ne] using m.distinct_keys_toList
    · exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hp

omit [BEq K] [Hashable K] [LawfulBEq K] in
private theorem sparseCoefficient_removeZero [DecidableEq R] (p : K) (l : List (K × R)) :
    sparseCoefficient p (l.filter (fun x => decide (x.2 ≠ 0))) = sparseCoefficient p l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x.2 = 0
    · simpa [hx, sparseCoefficient] using ih
    · simpa [hx, sparseCoefficient] using congrArg ((if x.1 = p then x.2 else 0) + ·) ih

/-- Reading a sorted row recovers the coefficients of the map. -/
theorem sparseRow_coefficient (m : Std.HashMap PatternKey Int) (p : PatternKey) :
    sparseCoefficient p (sparseRow m).toList = m.getD p 0 := by
  unfold sparseRow
  rw [List.toList_toArray]
  unfold sparseCoefficient
  rw [((List.mergeSort_perm _ _).map _).sum_eq]
  change sparseCoefficient p (m.toList.filter fun x => x.2 != 0) = _
  have he : (fun x : PatternKey × Int => x.2 != 0) = fun x => decide (x.2 ≠ 0) := by
    funext x
    by_cases h : x.2 = 0 <;> simp [h, bne_iff_ne]
  rw [he, sparseCoefficient_removeZero, sparseCoefficient_toList]

end EN.Certificate
