/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Part17
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Parts15To16
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Check a group of canonical target slices for gluing block 13. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block013


/-- Slice 72 of the finite list of target pattern keys. -/
def targetPart72 : List PatternKey := [⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 0, 4, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 5911, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5911,
    1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 1, 12, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 5911, 9, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch72 : canonicalTargetsOK (5911 : ActiveMask 4) targetPart72 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK126, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 72 of the target serialization, with a pattern for every listed key. -/
def certifiedPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart72, canonicalTargetsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch72⟩

/-- Slice 73 of the finite list of target pattern keys. -/
def targetPart73 : List PatternKey := [⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 0, 4, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 1, 1, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 5919, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 1,
    12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5919, 9, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch73 : canonicalTargetsOK (5919 : ActiveMask 4) targetPart73 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK127, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 73 of the target serialization, with a pattern for every listed key. -/
def certifiedPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart73, canonicalTargetsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch73⟩

/-- Slice 74 of the finite list of target pattern keys. -/
def targetPart74 : List PatternKey := [⟨6, 5941, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5941, 0, 2, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 5941, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5941, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5941, 2,
    4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 4, 12, #[0, 0, 0,
    1, 0, 0]⟩]

theorem targetsMatch74 : canonicalTargetsOK (5941 : ActiveMask 4) targetPart74 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK128, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 74 of the target serialization, with a pattern for every listed key. -/
def certifiedPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart74, canonicalTargetsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch74⟩

/-- Slice 75 of the finite list of target pattern keys. -/
def targetPart75 : List PatternKey := [⟨6, 5943, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 0, 2, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 0, 5, #[0, 0, 1, 0, 0, 0
    ]⟩, ⟨6, 5943, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5943, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5943, 1,
    2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5943, 2, 2, #[1, 0, 0, 0,
    0, 0]⟩, ⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    5943, 4, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch75 : canonicalTargetsOK (5943 : ActiveMask 4) targetPart75 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK129, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 75 of the target serialization, with a pattern for every listed key. -/
def certifiedPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart75, canonicalTargetsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch75⟩

/-- Slice 76 of the finite list of target pattern keys. -/
def targetPart76 : List PatternKey := [⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 4, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2,
    9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 12, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 5949, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 9, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch76 : canonicalTargetsOK (5949 : ActiveMask 4) targetPart76 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK131, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 76 of the target serialization, with a pattern for every listed key. -/
def certifiedPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart76, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch76⟩

/-- Slice 77 of the finite list of target pattern keys. -/
def targetPart77 : List PatternKey := [⟨6, 5951, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 2, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 0, 9, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 5951, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951,
    2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 4, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 5951, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    5951, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 9, 12,
    #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch77 : canonicalTargetsOK (5951 : ActiveMask 4) targetPart77 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK133, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 77 of the target serialization, with a pattern for every listed key. -/
def certifiedPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart77, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch77⟩

/-- Slice 78 of the finite list of target pattern keys. -/
def targetPart78 : List PatternKey := [⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 3, #[
    0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 5, #[0, 0, 1, 0, 0, 0
    ]⟩, ⟨6, 6010, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 1,
    10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 3, 9, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 6010, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem targetsMatch78 : canonicalTargetsOK (6010 : ActiveMask 4) targetPart78 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK135, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 78 of the target serialization, with a pattern for every listed key. -/
def certifiedPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart78, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch78⟩

/-- Slice 79 of the finite list of target pattern keys. -/
def targetPart79 : List PatternKey := [⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 1, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch79 : canonicalTargetsOK (7071 : ActiveMask 4) targetPart79 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK143, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 79 of the target serialization, with a pattern for every listed key. -/
def certifiedPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart79, canonicalTargetsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch79⟩

end EN.Certificate.ReplayGluingRows.Block013
