/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Parts15To16
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6

public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Check the canonical target keys for six gluing slices of block 14. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block014

/-- Slice 64 of the finite list of target pattern keys. -/
def targetPart64 : List PatternKey := [⟨6, 5875, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 4, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch64 : canonicalTargetsOK (5875 : ActiveMask 4) targetPart64 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK121, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 64 of the target serialization, with a pattern for every listed key. -/
def certifiedPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart64, canonicalTargetsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch64⟩

/-- Slice 65 of the finite list of target pattern keys. -/
def targetPart65 : List PatternKey := [⟨6, 5919, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5919, 0, 1, #[
    0, 0, 1, 0, 0, 0]⟩, ⟨6, 5919, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 5919, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5919, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5919, 1,
    2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5919, 1, 12, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 5919, 9, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem targetsMatch65 : canonicalTargetsOK (5919 : ActiveMask 4) targetPart65 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK127, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 65 of the target serialization, with a pattern for every listed key. -/
def certifiedPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart65, canonicalTargetsOK_sound (5919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch65⟩

/-- Slice 66 of the finite list of target pattern keys. -/
def targetPart66 : List PatternKey := [⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5941, 0, 2, #[
    0, 1, 0, 0, 0, 0]⟩, ⟨6, 5941, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0
    ]⟩, ⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5941,
    2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5941, 2, 8, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 5941, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    5941, 4, 12, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch66 : canonicalTargetsOK (5941 : ActiveMask 4) targetPart66 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK128, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 66 of the target serialization, with a pattern for every listed key. -/
def certifiedPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart66, canonicalTargetsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch66⟩

/-- Slice 67 of the finite list of target pattern keys. -/
def targetPart67 : List PatternKey := [⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5948, 2, 3, #[
    0, 0, 0, 0, 1, 0]⟩, ⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5948, 2, 5, #[0, 0, 0, 0, 1, 0
    ]⟩, ⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5948, 2,
    10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5948, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5948, 4, 5, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 5948, 4, 12, #[0, 0, 0, 0, 1, 0]⟩]

theorem targetsMatch67 : canonicalTargetsOK (5948 : ActiveMask 4) targetPart67 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK130, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 67 of the target serialization, with a pattern for every listed key. -/
def certifiedPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart67, canonicalTargetsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch67⟩

/-- Slice 68 of the finite list of target pattern keys. -/
def targetPart68 : List PatternKey := [⟨6, 5949, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5949, 2, 9, #[
    0, 0, 0, 1, 0, 0]⟩, ⟨6, 5949, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 5949, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5949, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5949,
    4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5949, 5, 9, #[0, 0,
    0, 1, 0, 0]⟩, ⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨
    6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch68 : canonicalTargetsOK (5949 : ActiveMask 4) targetPart68 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK131, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 68 of the target serialization, with a pattern for every listed key. -/
def certifiedPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart68, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch68⟩

/-- Slice 69 of the finite list of target pattern keys. -/
def targetPart69 : List PatternKey := [⟨6, 5951, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 0, 2, #[
    0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 0, 9, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 5951, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 1,
    12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 2, 3, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 5951, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 2, 12, #[
    0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0,
    0]⟩]

theorem targetsMatch69 : canonicalTargetsOK (5951 : ActiveMask 4) targetPart69 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK133, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 69 of the target serialization, with a pattern for every listed key. -/
def certifiedPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart69, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch69⟩

end EN.Certificate.ReplayGluingRows.Block014
