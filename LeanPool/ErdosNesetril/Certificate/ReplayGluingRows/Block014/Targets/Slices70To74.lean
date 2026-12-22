/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Masks144To147
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Part17
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Parts15To16
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Check more canonical target slices for gluing block 14. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block014

/-- Slice 70 of the finite list of target pattern keys. -/
def targetPart70 : List PatternKey := [⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 6, #[
    0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010,
    3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6010, 3, 10, #[0, 0,
    0, 0, 1, 0]⟩, ⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch70 : canonicalTargetsOK (6010 : ActiveMask 4) targetPart70 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK135, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 70 of the target serialization, with a pattern for every listed key. -/
def certifiedPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart70, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch70⟩

/-- Slice 71 of the finite list of target pattern keys. -/
def targetPart71 : List PatternKey := [⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 1, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0, 1
    ]⟩, ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7071, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 0,
    7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 0, 11, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem targetsMatch71 : canonicalTargetsOK (7071 : ActiveMask 4) targetPart71 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK143, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 71 of the target serialization, with a pattern for every listed key. -/
def certifiedPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart71, canonicalTargetsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch71⟩

end EN.Certificate.ReplayGluingRows.Block014

namespace EN.Certificate.ReplayGluingRows.Block014


/-- Slice 72 of the finite list of target pattern keys. -/
def targetPart72 : List PatternKey := [⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 3, #[
    0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2,
    5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 7, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 1]⟩]

theorem targetsMatch72 : canonicalTargetsOK (7100 : ActiveMask 4) targetPart72 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK144, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 72 of the target serialization, with a pattern for every listed key. -/
def certifiedPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart72, canonicalTargetsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch72⟩

/-- Slice 73 of the finite list of target pattern keys. -/
def targetPart73 : List PatternKey := [⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 8, #[
    0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101,
    3, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7101, 4, 9, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩]

theorem targetsMatch73 : canonicalTargetsOK (7101 : ActiveMask 4) targetPart73 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK145, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 73 of the target serialization, with a pattern for every listed key. -/
def certifiedPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart73, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch73⟩

/-- Slice 74 of the finite list of target pattern keys. -/
def targetPart74 : List PatternKey := [⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 3, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103,
    2, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 4, 8, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 1]⟩]

theorem targetsMatch74 : canonicalTargetsOK (7103 : ActiveMask 4) targetPart74 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK146, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 74 of the target serialization, with a pattern for every listed key. -/
def certifiedPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart74, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch74⟩

end EN.Certificate.ReplayGluingRows.Block014

namespace EN.Certificate.ReplayGluingRows.Block014


end EN.Certificate.ReplayGluingRows.Block014
