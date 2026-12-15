/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.DistinctDistances.S4CertificateCachedRows

/-!
# Shared entry replay for large certificate subtrees

Check cost and packed tries from the same weighted entries, with a reusable
unit-weight summary for the long layer row.
-/

@[expose] public section

namespace Esgk.S4

open FarkasPackedCheck

/-- Compute the cost and packed trie of the same signed entry list in one balanced fold. -/
noncomputable def summarizeWeightedEntries (weight : Nat) (entries : List (Nat × Nat)) :
    Nat × PackTrie :=
  let length := chunkLen params.nv 4
  let summarize (entry : Nat × Nat) :=
    let amount := weight * entry.2
    (amount + (bif Nat.blt entry.1 params.nv then 0 else 2 ^ 256),
      PackTrie.single 4 (entry.1 / length) (amount <<< (256 * (entry.1 % length))))
  balFold (fun left right ↦ (left.1 + right.1, left.2.add right.2)) (0, .zero) 64
    (listMap summarize entries)

private theorem summarizeEntries_eq (weight : Nat) (entries : List (Nat × Nat)) :
    summarizeWeightedEntries weight entries =
      (costEntries 256 params.nv weight entries,
        packEntries 256 (chunkLen params.nv 4) 4 weight entries) := by
  apply Prod.ext
  · unfold summarizeWeightedEntries
    rw [map_balFold_listMap _ Nat.add Prod.fst (fun _ _ ↦ rfl)]
    rfl
  · unfold summarizeWeightedEntries
    rw [map_balFold_listMap _ PackTrie.add Prod.snd (fun _ _ ↦ rfl)]
    rfl

/-- Summarize a row by sharing weighted entries between its cost and packed tries. -/
noncomputable def rowSummaryWithSharedEntries (weight : Nat) : Option Row → PackedSummary
  | none => ⟨2 ^ 256, 0, .zero, .zero⟩
  | some row =>
    match summarizeWeightedEntries weight row.pos, summarizeWeightedEntries weight row.neg with
    | (positiveCost, positive), (negativeCost, negative) =>
      ⟨positiveCost + negativeCost, (weight : Int) * row.rhs, positive, negative⟩

private theorem rowSummaryWithSharedEntries_eq (weight : Nat) (row : Option Row) :
    rowSummaryWithSharedEntries weight row =
      replaySummary 256 params.box (fun _ : Unit ↦ row) (.leaf weight ()) := by
  cases row with
  | none => rfl
  | some entries =>
    rw [rowSummaryWithSharedEntries, summarizeEntries_eq, summarizeEntries_eq]
    rfl

/-- The checked unit-weight summary of the layer row used in the first ten cases. -/
noncomputable def layerUnitSummary : PackedSummary :=
  s4_summary% 0, (s4_rows% "1 layer 0 1251")

private theorem layerUnitSummary_eq :
    replaySummary 256 params.box (fun _ : Unit ↦
      buildIntWithSharedDenominator params 0 0 (.layer 0 1251)) (.leaf 1 ()) =
        layerUnitSummary := by
  rw [← rowSummaryWithSharedEntries_eq]
  s4_check_equality

private theorem layerUnitSummary_cost_lt : layerUnitSummary.cost < 2 ^ 256 := by decide

/-- Summarize a single leaf, reusing the checked unit summaries of the long fixed rows. -/
noncomputable def replayLeafWithSharedEntries (lower upper : ℚ) (weight : Nat)
    (tag : Tag) : PackedSummary :=
  let summarize := rowSummaryWithSharedEntries weight (buildIntWithSharedDenominator params
    lower upper tag)
  match tag with
  | .mlo | .caselo | .casehi => replaySummaryWithCachedRows lower upper (.leaf weight tag)
  | .layer first last =>
    if first = 0 ∧ last = 1251 then layerUnitSummary.scaleWeight weight else summarize
  | _ => summarize

private theorem replayLeafWithSharedEntries_eq (lower upper : ℚ) (weight : Nat) (tag : Tag) :
    replayLeafWithSharedEntries lower upper weight tag =
      replaySummaryWithCachedRows lower upper (.leaf weight tag) := by
  cases tag
  case mlo => rfl
  case caselo => rfl
  case casehi => rfl
  case layer first last =>
    change (if first = 0 ∧ last = 1251 then _ else _) = _
    split
    · rename_i indices
      obtain ⟨rfl, rfl⟩ := indices
      exact scaleWeight_eq_replaySummary_of_cost_lt
        layerUnitSummary_eq layerUnitSummary_cost_lt weight
    · exact rowSummaryWithSharedEntries_eq weight _
  all_goals exact rowSummaryWithSharedEntries_eq weight _

/-- Replay with a joint cost and trie fold for each sign, reusing the unit summary of
the long layer row that occurs in the first ten cases. -/
noncomputable def replaySummaryWithSharedEntries (lower upper : ℚ) (rows : WTree Tag) :
    PackedSummary :=
  rows.rec (motive := fun _ ↦ PackedSummary) (replayLeafWithSharedEntries lower upper)
    (fun _ _ left right ↦ left.combine right)

/-- Independently checked children certify the shared-entry replay of their parent. -/
theorem replaySummaryWithSharedEntries_of_children {lower upper : ℚ} {rows left right : WTree Tag}
    {summary leftSummary rightSummary : PackedSummary} (split : rows = .node left right)
    (leftChecked : replaySummaryWithSharedEntries lower upper left = leftSummary)
    (rightChecked : replaySummaryWithSharedEntries lower upper right = rightSummary)
    (combined : leftSummary.combine rightSummary = summary) :
    replaySummaryWithSharedEntries lower upper rows = summary := by
  subst rows
  exact (congrArg₂ PackedSummary.combine leftChecked rightChecked).trans combined

/-- A replay that shares entry computations gives the same exact summary as cached replay. -/
theorem replaySummaryWithCachedRows_of_sharedEntries {lower upper : ℚ} {rows : WTree Tag}
    {summary : PackedSummary}
    (verified : replaySummaryWithSharedEntries lower upper rows = summary) :
    replaySummaryWithCachedRows lower upper rows = summary := by
  have same (tree : WTree Tag) :
      replaySummaryWithSharedEntries lower upper tree =
        replaySummaryWithCachedRows lower upper tree :=
    tree.rec (motive := fun subtree ↦
      replaySummaryWithSharedEntries lower upper subtree =
        replaySummaryWithCachedRows lower upper subtree)
      (replayLeafWithSharedEntries_eq lower upper)
      (fun _ _ left right ↦ congrArg₂ PackedSummary.combine left right)
  exact (same rows).symm.trans verified

end Esgk.S4
