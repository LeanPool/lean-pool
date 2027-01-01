/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayFinSlices
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts2Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part004

/-! Verify the flag representatives and action routes used to replay the gluing sums for block
99. -/

@[expose] public section

/- EN.Certificate.ReplayFlagActions.Block099.Actions -/
section
namespace EN.Certificate.ReplayFlagActions.Block099


open EN.Certificate.ReplayGluingRows.Block099

/-- The stored relabeling for action 0 on the root vertices. -/
def action0Witness : ReplayPermutation :=
  ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩

/-- The permutation of root vertices induced by action 0. -/
def action0Perm : Equiv.Perm (Fin root.size) := replayRootPerm _ action0Witness (by decide +kernel)

/-- The flag-position images stored for generating action 0. -/
def action0Images : Array ℕ := #[1, 0, 4, 5, 2, 3, 6, 18, 19, 16, 17, 20, 22, 21, 23, 24, 9, 10,
    7, 8, 11, 13, 12, 14, 15, 26, 25, 28, 27, 30, 29, 31, 33, 32, 35, 34]

/-- The condition identifying the stored images with action 0 at each flag position. -/
abbrev action0Check (i : Fin block.flags.size) : Prop :=
  flagRootMoveOK root action0Perm block.flags[i.val]
    block.flags[(replayFinImage action0Images i).val] (flagsPresent i)
    (flagsPresent (replayFinImage action0Images i)) = true

theorem action0Part0 (i : Fin (indexSliceWidth 36 (0 : Fin ((36 + 15) / 16)))) :
    action0Check (indexFromSlice (0 : Fin ((36 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 36 (0 : Fin ((36 + 15) / 16))),
      action0Check (indexFromSlice (0 : Fin ((36 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part1 (i : Fin (indexSliceWidth 36 (1 : Fin ((36 + 15) / 16)))) :
    action0Check (indexFromSlice (1 : Fin ((36 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 36 (1 : Fin ((36 + 15) / 16))),
      action0Check (indexFromSlice (1 : Fin ((36 + 15) / 16)) j) := by decide +kernel
  exact h i

theorem action0Part2 (i : Fin (indexSliceWidth 36 (2 : Fin ((36 + 15) / 16)))) :
    action0Check (indexFromSlice (2 : Fin ((36 + 15) / 16)) i) := by
  have h : ∀ j : Fin (indexSliceWidth 36 (2 : Fin ((36 + 15) / 16))),
      action0Check (indexFromSlice (2 : Fin ((36 + 15) / 16)) j) := by decide +kernel
  exact h i

/-- The checked permutation and flag-image data for action 0. -/
def action0 : VerifiedFlagAction block root flagsPresent where
  perm := action0Perm
  status := by decide +kernel
  adj := by decide +kernel
  images := action0Images
  valid := by
    change ∀ i : Fin 36, action0Check i
    apply forallFin_of_slices
    intro i
    fin_cases i
    · exact action0Part0
    · exact action0Part1
    · exact action0Part2

/-- The verified flag permutations in the order used by the route digits. -/
def actions : Fin 1 → VerifiedFlagAction block root flagsPresent := ![action0]

end EN.Certificate.ReplayFlagActions.Block099
end

/- EN.Certificate.ReplayFlagActions.Block099.Targets -/
section
namespace EN.Certificate.ReplayFlagActions.Block099


end EN.Certificate.ReplayFlagActions.Block099
end
