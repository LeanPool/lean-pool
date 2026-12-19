/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.CachedDegree
public import LeanPool.ErdosNesetril.Certificate.LinearTables

/-! A supplied multiplier can only be applied to a row obtained from the
proved degree identity. Sparse equality is tested in both directions. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- Check equality of the sparse rational coefficient tables. -/
def equalTables (a b : CoefficientTable) : Bool :=
  a.toList.all (fun (k, c) => b.getD k 0 == c) &&
    b.toList.all (fun (k, c) => a.getD k 0 == c)

/-- A successful sparse comparison gives pointwise equality without any
assumption about missing entries or the order of the keys. -/
theorem equalTables_sound (a b : CoefficientTable) (h : equalTables a b = true)
    (p : PatternKey) : a.getD p 0 = b.getD p 0 := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  cases hp : a[p]? with
  | some c =>
    have hm := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hp
    have hc := List.all_eq_true.mp ha (p, c) hm
    simpa [Std.HashMap.getD_eq_getD_getElem?, hp] using (eq_of_beq hc).symm
  | none =>
    cases hq : b[p]? with
    | some c =>
      have hm := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hq
      have hc := List.all_eq_true.mp hb (p, c) hm
      simpa [Std.HashMap.getD_eq_getD_getElem?, hq] using eq_of_beq hc
    | none => simp [Std.HashMap.getD_eq_getD_getElem?, hp, hq]

/-- Check a row by choosing its original pattern from its positive entry and
trying each of the original pattern's possible attachment positions. -/
def checkDegreeRowWith (findPattern : PatternKey → Option Pattern) (caches : ∀ n : Fin 6,
    MaskCache n) (row : WeightedRow) : Bool :=
  let table := rowTable row.terms
  match row.terms.find? (fun x => x.2 == 1) with
  | none => false
  | some term => match findPattern term.1 with
    | none => false
    | some K =>
      if h : size K ≤ 6 then
        (List.finRange _).any fun i =>
          (cachedSerialize (caches K.val.1) (leafExtensionData K h i)).any fun key =>
            (table.getD key 0 == -1) &&
              (cachedDegreeRecipe caches K h i).any fun terms =>
                equalTables table (terms.foldl addSparseTerm ∅)
      else false

theorem checkDegreeRowWith_zero (findPattern : PatternKey → Option Pattern) (row : WeightedRow)
    (h : checkDegreeRowWith findPattern allMaskCaches row = true)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  unfold checkDegreeRowWith at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next K hk =>
    split at h <;> try contradiction
    next hsize =>
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
      cases hl : cachedSerialize (allMaskCaches K.val.1) (leafExtensionData K hsize i) with
      | none => simp [hl] at hi
      | some key =>
        rw [hl] at hi
        have hi := (Bool.and_eq_true_iff.mp hi).2
        rw [cachedDegreeRecipe_eq] at hi
        have hEq := equalTables_sound _ _ hi
        change (∑ L, ((rowTable row.terms).getD (serialize L) 0 : ℝ) * tK L H w D) = 0
        rw [← degreeRecipe_table_zero K hsize i H w D hD]
        exact Finset.sum_congr rfl fun L _ => by
          rw [hEq]
          rfl

/-- Look up original patterns in the already enumerated, verified universe. -/
def indexedPatterns : Std.HashMap PatternKey Pattern :=
  verifiedPatterns.foldl (fun out K => out.insert (serialize K) K) ∅

/-- Verify that the stored weighted row agrees with the computed degree identity. -/
def checkDegreeRow (caches : ∀ n : Fin 6, MaskCache n) (row : WeightedRow) : Bool :=
  checkDegreeRowWith (fun key => indexedPatterns[key]?) caches row

theorem checkDegreeRow_zero (row : WeightedRow)
    (h : checkDegreeRow allMaskCaches row = true)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 :=
  checkDegreeRowWith_zero _ row h H w D hD

end EN.Certificate
