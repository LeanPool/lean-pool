/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayStagedMerge
public import LeanPool.ErdosNesetril.Certificate.ReplayWitnessApplications

/-! Collect a degree row once using integer coefficients. The resulting
comparison implies the coefficientwise equality used by the degree proof. -/

@[expose] public section

namespace EN.Certificate

/-- Check the degree row via the sorted list of witnessed pattern keys. -/
def degreeRowSortedWitnessOK (targets : Array PatternKey)
    (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (ℕ × ReplayPermutation)) (row : WeightedRow) : Bool :=
  (replayGluingWithWitnesses targets (replayDegreeInputs K h i) witnesses).any fun keys =>
    decide (replayCollect replayPatternDescending ((serialize K, (1 : ℤ)) :: keys.map fun k =>
      (k, -1)) =
      replayCollect replayPatternDescending row.terms.toList)

private theorem rationalSparseCoefficient (p : PatternKey) (rows : List (PatternKey × ℤ)) :
    (↑(sparseCoefficient p rows : ℤ) : ℚ) =
      sparseCoefficient p (rows.map fun (k, c) => (k, (c : ℚ))) := by
  induction rows with
  | nil => simp [sparseCoefficient]
  | cons a rows ih =>
    obtain ⟨k, c⟩ := a
    change (((if k = p then c else 0) + sparseCoefficient p rows : ℤ) : ℚ) =
      (if k = p then (c : ℚ) else 0) + sparseCoefficient p (rows.map fun (k, c) => (k, (c : ℚ)))
    rw [Int.cast_add, ih]
    by_cases h : k = p <;> simp [h]

theorem replayEqualRows_of_collectInt (base : PatternKey) (keys : List PatternKey)
    (terms : List (PatternKey × ℤ))
    (hc : replayCollect replayPatternDescending ((base, (1 : ℤ)) :: keys.map fun k => (k, -1)) =
      replayCollect replayPatternDescending terms) :
    replayEqualRows ((base, 1) :: keys.map fun k => (k, (-1 : ℚ)))
      (terms.map fun (k, c) => (k, (c : ℚ))) = true := by
  have hs (p : PatternKey) :
      sparseCoefficient p ((base, (1 : ℤ)) :: keys.map fun k => (k, -1)) =
        sparseCoefficient p terms := by
    rw [← coefficient_replayCollect replayPatternDescending _ p, hc, coefficient_replayCollect]
  have hu (p : PatternKey) :
      sparseCoefficient p ((base, (1 : ℚ)) :: keys.map fun k => (k, -1)) =
        sparseCoefficient p (terms.map fun (k, c) => (k, (c : ℚ))) := by
    have hq := congrArg (fun n : ℤ => (n : ℚ)) (hs p)
    rw [rationalSparseCoefficient, rationalSparseCoefficient] at hq
    simpa only [List.map_cons, List.map_map, Function.comp_def, Int.cast_one, Int.cast_neg] using hq
  simp only [replayEqualRows, List.all_eq_true]
  exact fun p _ => decide_eq_true (hu p.1)

theorem degreeRowWitnessOK_of_sorted (targets : Array PatternKey)
    (K : Pattern) (h : size K ≤ 6) (i : K.Active)
    (witnesses : List (ℕ × ReplayPermutation)) (row : WeightedRow)
    (hc : degreeRowSortedWitnessOK targets K h i witnesses row = true) :
    degreeRowWitnessOK targets K h i witnesses row = true := by
  unfold degreeRowSortedWitnessOK at hc
  unfold degreeRowWitnessOK
  cases he : replayGluingWithWitnesses targets (replayDegreeInputs K h i) witnesses with
  | none => simp [he] at hc
  | some keys =>
    simp only [he, Option.any_some, decide_eq_true_eq] at hc
    simpa only [Option.any_some] using replayEqualRows_of_collectInt _ keys _ hc

end EN.Certificate
