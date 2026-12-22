/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku, Lean Pool contributors
-/
/- Adapted from RunCollect by Lean Pool contributors. -/
module

public import LeanPool.ErdosNesetril.Replay.RunCollectOrder

/-! Collect weighted pattern rows by merging numerical runs. Equal keys combine during
the merge, and checked rows recover the original collector's exact result. -/

@[expose] public section
namespace EN.Certificate.RankedCollect

/-- Merge ascending runs and add coefficients at equal pattern keys. -/
def mergeByOrderKey (rank : PatternKey → Nat) : Nat → ReplayTerms → ReplayTerms → ReplayTerms
  | 0, l, r => l ++ r
  | _ + 1, [], r => r
  | _ + 1, l, [] => l
  | fuel + 1, a :: l, b :: r =>
    match compare (rank a.1) (rank b.1) with
    | .lt => a :: mergeByOrderKey rank fuel l (b :: r)
    | .gt => b :: mergeByOrderKey rank fuel (a :: l) r
    | .eq => if a.1 = b.1 then (a.1, a.2 + b.2) :: mergeByOrderKey rank fuel l r
             else a :: mergeByOrderKey rank fuel l (b :: r)

/-- Merge runs using the serialized pattern order. -/
abbrev mergeByRanks := mergeByOrderKey replayPatternOrderKey

/-- Collect the next bounded run and return the unused terms. -/
def rankedTakeRuns : Nat → ReplayTerms → ReplayTerms × ReplayTerms
  | 0, [] => ([], [])
  | 0, a :: t => ([a], t)
  | _ + 1, [] => ([], [])
  | n + 1, a :: t =>
    let l := rankedTakeRuns n (a :: t)
    let r := rankedTakeRuns n l.2
    (mergeByRanks (2 ^ (n + 1)) l.1 r.1, r.2)

/-- Collect all terms into one list in descending pattern order. -/
def rankedCollect (terms : ReplayTerms) : ReplayTerms :=
  (rankedTakeRuns (Nat.log2 terms.length + 1) terms).1.reverse

private theorem mergeByOrderKey_eq (rank : PatternKey → Nat) (fuel : Nat)
    (left right : ReplayTerms) :
    mergeByOrderKey rank fuel left right = mergeCollected (fun p q => decide (rank p ≤ rank q))
      fuel left right := by
  induction fuel generalizing left right with
  | zero => rfl
  | succ fuel ih =>
    cases left with
    | nil => rfl
    | cons a l =>
      cases right with
      | nil => rfl
      | cons b r =>
        simp only [mergeByOrderKey, mergeCollected, DataOnlyMerge.mergeCollected]
        by_cases he : a.1 = b.1
        · simp [he, ih]
        · by_cases ht : rank a.1 < rank b.1
          · rw [Nat.compare_eq_lt.mpr ht]
            simp [he, Nat.le_of_lt ht, ih]
          · by_cases hsame : rank a.1 = rank b.1
            · simp [hsame, he, ih]
            · have hg := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hsame)
              rw [Nat.compare_eq_gt.mpr hg]
              simp [he, not_le_of_gt hg, ih]

private theorem mergeByRanks_eq (fuel : Nat) (left right : ReplayTerms) :
    mergeByRanks fuel left right = mergeCollected (fun p q => replayPatternDescending q p)
      fuel left right :=
  mergeByOrderKey_eq replayPatternOrderKey fuel left right

private theorem rankedTakeRuns_tail (depth : Nat) (terms : ReplayTerms) :
    (rankedTakeRuns depth terms).2 = terms.drop (2 ^ depth) := by
  induction depth generalizing terms with
  | zero => cases terms <;> rfl
  | succ depth ih =>
    cases terms with
    | nil => simp [rankedTakeRuns]
    | cons a terms =>
      change (rankedTakeRuns depth (rankedTakeRuns depth (a :: terms)).2).2 =
        (a :: terms).drop (2 ^ (depth + 1))
      rw [ih, ih, List.drop_drop, pow_succ]
      congr 1
      omega

private theorem rankedTakeRuns_coefficient (depth : Nat) (terms : ReplayTerms) (p : PatternKey) :
    sparseCoefficient p (rankedTakeRuns depth terms).1 +
        sparseCoefficient p (rankedTakeRuns depth terms).2 =
      sparseCoefficient p terms := by
  induction depth generalizing terms with
  | zero => cases terms <;> simp [rankedTakeRuns, sparseCoefficient]
  | succ depth ih =>
    cases terms with
    | nil => simp [rankedTakeRuns, sparseCoefficient]
    | cons a terms =>
      let l := rankedTakeRuns depth (a :: terms)
      let r := rankedTakeRuns depth l.2
      change sparseCoefficient p (mergeByRanks (2 ^ (depth + 1)) l.1 r.1) +
        sparseCoefficient p r.2 = sparseCoefficient p (a :: terms)
      rw [mergeByRanks_eq, mergeCollected_coefficient, add_assoc,
        show sparseCoefficient p r.1 + sparseCoefficient p r.2 =
          sparseCoefficient p l.2 from ih l.2]
      exact ih (a :: terms)

private theorem rankedTakeRuns_support (depth : Nat) (terms : ReplayTerms) (p : PatternKey) :
    p ∈ (rankedTakeRuns depth terms).1.map Prod.fst ∨
        p ∈ (rankedTakeRuns depth terms).2.map Prod.fst ↔ p ∈ terms.map Prod.fst := by
  induction depth generalizing terms with
  | zero => cases terms <;> simp [rankedTakeRuns]
  | succ depth ih =>
    cases terms with
    | nil => simp [rankedTakeRuns]
    | cons a terms =>
      let l := rankedTakeRuns depth (a :: terms)
      let r := rankedTakeRuns depth l.2
      change p ∈ (mergeByRanks (2 ^ (depth + 1)) l.1 r.1).map Prod.fst ∨
        p ∈ r.2.map Prod.fst ↔ p ∈ (a :: terms).map Prod.fst
      rw [mergeByRanks_eq, mem_mergeCollected_keys, or_assoc,
        show p ∈ r.1.map Prod.fst ∨ p ∈ r.2.map Prod.fst ↔ p ∈ l.2.map Prod.fst from ih l.2]
      exact ih (a :: terms)

private theorem rankedCollect_coefficient (terms : ReplayTerms) (p : PatternKey) :
    sparseCoefficient p (rankedCollect terms) = sparseCoefficient p terms := by
  have h := rankedTakeRuns_coefficient (terms.length.log2 + 1) terms p
  rw [rankedTakeRuns_tail, List.drop_eq_nil_of_le Nat.lt_log2_self.le] at h
  change _ + 0 = _ at h
  unfold rankedCollect sparseCoefficient
  rw [List.map_reverse, List.sum_reverse]
  simpa only [add_zero, sparseCoefficient] using h

private theorem rankedCollect_support (terms : ReplayTerms) (p : PatternKey) :
    p ∈ (rankedCollect terms).map Prod.fst ↔ p ∈ terms.map Prod.fst := by
  have h := rankedTakeRuns_support (terms.length.log2 + 1) terms p
  rw [rankedTakeRuns_tail, List.drop_eq_nil_of_le Nat.lt_log2_self.le] at h
  simpa [rankedCollect] using h

/-- The checked ranked replay proves exactly the original run-collection equality. -/
theorem replayCollect_eq_of_rankedRows (terms rows : ReplayTerms)
    (ranked : rankedCollect terms = rows)
    (rowsSorted : replayKeysDescending (rows.map Prod.fst) = true) :
    RunCollect.replayCollect (fun p q => replayPatternDescending q p) terms = rows := by
  apply RunCollect.replayCollect_eq_of_sorted_rows terms rows
  · intro p
    rw [← ranked, rankedCollect_coefficient]
  · intro p
    rw [← ranked, rankedCollect_support]
  · exact replayKeysDescending_pairwise _ rowsSorted

end EN.Certificate.RankedCollect
