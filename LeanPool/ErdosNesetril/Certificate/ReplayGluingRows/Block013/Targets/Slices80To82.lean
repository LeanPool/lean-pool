/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Masks144To147
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Check more canonical target slices for gluing block 13. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block013


/-- Slice 80 of the finite list of target pattern keys. -/
def targetPart80 : List PatternKey := [⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 3, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem targetsMatch80 : canonicalTargetsOK (7100 : ActiveMask 4) targetPart80 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK144, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 80 of the target serialization, with a pattern for every listed key. -/
def certifiedPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart80, canonicalTargetsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch80⟩

/-- Slice 81 of the finite list of target pattern keys. -/
def targetPart81 : List PatternKey := [⟨6, 7101, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 4, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 7101, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101,
    3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 3, 8, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 7101, 3, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch81 : canonicalTargetsOK (7101 : ActiveMask 4) targetPart81 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK145, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 81 of the target serialization, with a pattern for every listed key. -/
def certifiedPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart81, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch81⟩

/-- Slice 82 of the finite list of target pattern keys. -/
def targetPart82 : List PatternKey := [⟨6, 7103, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 3, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 11, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 7103, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103,
    2, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 8, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 7103, 8, 11, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch82 : canonicalTargetsOK (7103 : ActiveMask 4) targetPart82 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK146, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 82 of the target serialization, with a pattern for every listed key. -/
def certifiedPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart82, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch82⟩

end EN.Certificate.ReplayGluingRows.Block013
