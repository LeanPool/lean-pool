/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block001.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayBlockSlices
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block009Matrix

/-! Check gluing witnesses and assemble the verified table for block 012. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block012.Targets -/
section
/- EN.Certificate.ReplayGluingRows.Block012.Targets00 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block012


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 3, 0, 1, #[1, 0, 1]⟩, ⟨3, 3,
    0, 1, #[1, 1, 1]⟩, ⟨3, 3, 0, 1, #[2, 0, 0]⟩, ⟨3, 3, 0, 1, #[2, 0, 1]⟩, ⟨3, 3, 0, 1, #[3, 0,
    0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩, ⟨3, 7,
    0, 1, #[1, 1, 1]⟩, ⟨3, 7, 0, 1, #[2, 0, 0]⟩, ⟨3, 7, 0, 1, #[2, 0, 1]⟩, ⟨3, 7, 0, 1, #[3, 0,
    0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

/-- Slice 2 of the finite list of target pattern keys. -/
def targetPart2 : List PatternKey := [⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩,
    ⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩]

theorem targetsMatch2 : canonicalTargetsOK (7 : ActiveMask 2) targetPart2 = true := by
  decide +kernel

/-- Slice 2 of the target serialization, with a pattern for every listed key. -/
def certifiedPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart2, canonicalTargetsOK_sound (7 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch2⟩

/-- Slice 3 of the finite list of target pattern keys. -/
def targetPart3 : List PatternKey := [⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 13, 0, 2, #[1, 0, 0, 1]
    ⟩, ⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, ⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, ⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩,
    ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩]

theorem targetsMatch3 : canonicalTargetsOK (13 : ActiveMask 2) targetPart3 = true := by
  decide +kernel

/-- Slice 3 of the target serialization, with a pattern for every listed key. -/
def certifiedPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart3, canonicalTargetsOK_sound (13 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch3⟩

/-- Slice 4 of the finite list of target pattern keys. -/
def targetPart4 : List PatternKey := [⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 1, 0]
    ⟩, ⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩,
    ⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, ⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, ⟨
    4, 15, 0, 3, #[0, 1, 1, 0]⟩, ⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4,
    15, 2, 3, #[0, 0, 2, 0]⟩, ⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, ⟨4,
    15, 2, 3, #[1, 0, 0, 1]⟩, ⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩]

theorem targetsMatch4 : canonicalTargetsOK (15 : ActiveMask 2) targetPart4 = true := by
  decide +kernel

/-- Slice 4 of the target serialization, with a pattern for every listed key. -/
def certifiedPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart4, canonicalTargetsOK_sound (15 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch4⟩

/-- Slice 5 of the finite list of target pattern keys. -/
def targetPart5 : List PatternKey := [⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 1]
    ⟩, ⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩,
    ⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩]

theorem targetsMatch5 : canonicalTargetsOK (30 : ActiveMask 2) targetPart5 = true := by
  decide +kernel

/-- Slice 5 of the target serialization, with a pattern for every listed key. -/
def certifiedPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart5, canonicalTargetsOK_sound (30 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch5⟩

/-- Slice 6 of the finite list of target pattern keys. -/
def targetPart6 : List PatternKey := [⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 1, 0]
    ⟩, ⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, ⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩,
    ⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, ⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, ⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, ⟨
    4, 31, 1, 3, #[0, 0, 2, 0]⟩, ⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, ⟨4,
    31, 1, 4, #[0, 0, 0, 2]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, ⟨4,
    31, 1, 4, #[0, 2, 0, 0]⟩]

theorem targetsMatch6 : canonicalTargetsOK (31 : ActiveMask 2) targetPart6 = true := by
  decide +kernel

/-- Slice 6 of the target serialization, with a pattern for every listed key. -/
def certifiedPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart6, canonicalTargetsOK_sound (31 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch6⟩

/-- Slice 7 of the finite list of target pattern keys. -/
def targetPart7 : List PatternKey := [⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 63, 0, 1, #[1, 0, 1, 0]
    ⟩, ⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, ⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩,
    ⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩]

theorem targetsMatch7 : canonicalTargetsOK (63 : ActiveMask 2) targetPart7 = true := by
  decide +kernel

/-- Slice 7 of the target serialization, with a pattern for every listed key. -/
def certifiedPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart7, canonicalTargetsOK_sound (63 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch7⟩

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012


/-- Slice 8 of the finite list of target pattern keys. -/
def targetPart8 : List PatternKey := [⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch8 : canonicalTargetsOK (15 : ActiveMask 3) targetPart8 = true := by
  decide +kernel

/-- Slice 8 of the target serialization, with a pattern for every listed key. -/
def certifiedPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart8, canonicalTargetsOK_sound (15 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch8⟩

/-- Slice 9 of the finite list of target pattern keys. -/
def targetPart9 : List PatternKey := [⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 4, #[1, 0, 0,
    0, 0]⟩]

theorem targetsMatch9 : canonicalTargetsOK (29 : ActiveMask 3) targetPart9 = true := by
  decide +kernel

/-- Slice 9 of the target serialization, with a pattern for every listed key. -/
def certifiedPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart9, canonicalTargetsOK_sound (29 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch9⟩

/-- Slice 10 of the finite list of target pattern keys. -/
def targetPart10 : List PatternKey := [⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 2, #[1, 0, 0,
    0, 0]⟩, ⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch10 : canonicalTargetsOK (31 : ActiveMask 3) targetPart10 = true := by
  decide +kernel

/-- Slice 10 of the target serialization, with a pattern for every listed key. -/
def certifiedPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart10, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch10⟩

/-- Slice 11 of the finite list of target pattern keys. -/
def targetPart11 : List PatternKey := [⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 58, 1, 5, #[0, 0, 1,
    0, 0]⟩, ⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩]

theorem targetsMatch11 : canonicalTargetsOK (58 : ActiveMask 3) targetPart11 = true := by
  decide +kernel

/-- Slice 11 of the target serialization, with a pattern for every listed key. -/
def certifiedPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart11, canonicalTargetsOK_sound (58 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch11⟩

/-- Slice 12 of the finite list of target pattern keys. -/
def targetPart12 : List PatternKey := [⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[1, 0, 0,
    0, 0]⟩, ⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 5, #[1,
    0, 0, 0, 0]⟩, ⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩]

theorem targetsMatch12 : canonicalTargetsOK (59 : ActiveMask 3) targetPart12 = true := by
  decide +kernel

/-- Slice 12 of the target serialization, with a pattern for every listed key. -/
def certifiedPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart12, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch12⟩

/-- Slice 13 of the finite list of target pattern keys. -/
def targetPart13 : List PatternKey := [⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 3, #[1, 0, 0,
    0, 0]⟩, ⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 5, #[1,
    0, 0, 0, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 3,
    4, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch13 : canonicalTargetsOK (62 : ActiveMask 3) targetPart13 = true := by
  decide +kernel

/-- Slice 13 of the target serialization, with a pattern for every listed key. -/
def certifiedPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart13, canonicalTargetsOK_sound (62 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch13⟩

/-- Slice 14 of the finite list of target pattern keys. -/
def targetPart14 : List PatternKey := [⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 3, #[1, 0, 0,
    0, 0]⟩, ⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[1,
    0, 0, 0, 0]⟩, ⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1,
    5, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5,
    63, 3, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch14 : canonicalTargetsOK (63 : ActiveMask 3) targetPart14 = true := by
  decide +kernel

/-- Slice 14 of the target serialization, with a pattern for every listed key. -/
def certifiedPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart14, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch14⟩

/-- Slice 15 of the finite list of target pattern keys. -/
def targetPart15 : List PatternKey := [⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 4, #[0, 0,
    1, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 126, 1,
    5, #[0, 1, 0, 0, 0]⟩]

theorem targetsMatch15 : canonicalTargetsOK (126 : ActiveMask 3) targetPart15 = true := by
  decide +kernel

/-- Slice 15 of the target serialization, with a pattern for every listed key. -/
def certifiedPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart15, canonicalTargetsOK_sound (126 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch15⟩

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012


/-- Slice 16 of the finite list of target pattern keys. -/
def targetPart16 : List PatternKey := [⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 2, #[1, 0,
    0, 0, 0]⟩, ⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 127, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 127, 1,
    5, #[0, 0, 0, 1, 0]⟩, ⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩]

theorem targetsMatch16 : canonicalTargetsOK (127 : ActiveMask 3) targetPart16 = true := by
  decide +kernel

/-- Slice 16 of the target serialization, with a pattern for every listed key. -/
def certifiedPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart16, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch16⟩

/-- Slice 17 of the finite list of target pattern keys. -/
def targetPart17 : List PatternKey := [⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 0, 7, #[0, 1,
    0, 0, 0]⟩, ⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩]

theorem targetsMatch17 : canonicalTargetsOK (185 : ActiveMask 3) targetPart17 = true := by
  decide +kernel

/-- Slice 17 of the target serialization, with a pattern for every listed key. -/
def certifiedPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart17, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch17⟩

/-- Slice 18 of the finite list of target pattern keys. -/
def targetPart18 : List PatternKey := [⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0,
    7, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨
    5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[1, 0, 0,
    0, 0]⟩]

theorem targetsMatch18 : canonicalTargetsOK (187 : ActiveMask 3) targetPart18 = true := by
  decide +kernel

/-- Slice 18 of the target serialization, with a pattern for every listed key. -/
def certifiedPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart18, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch18⟩

/-- Slice 19 of the finite list of target pattern keys. -/
def targetPart19 : List PatternKey := [⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 191, 0,
    7, #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨
    5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch19 : canonicalTargetsOK (191 : ActiveMask 3) targetPart19 = true := by
  decide +kernel

/-- Slice 19 of the target serialization, with a pattern for every listed key. -/
def certifiedPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart19, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch19⟩

/-- Slice 20 of the finite list of target pattern keys. -/
def targetPart20 : List PatternKey := [⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch20 : canonicalTargetsOK (207 : ActiveMask 3) targetPart20 = true := by
  decide +kernel

/-- Slice 20 of the target serialization, with a pattern for every listed key. -/
def certifiedPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart20, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch20⟩

/-- Slice 21 of the finite list of target pattern keys. -/
def targetPart21 : List PatternKey := [⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 220, 2, 4, #[0, 0,
    0, 0, 1]⟩, ⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩]

theorem targetsMatch21 : canonicalTargetsOK (220 : ActiveMask 3) targetPart21 = true := by
  decide +kernel

/-- Slice 21 of the target serialization, with a pattern for every listed key. -/
def certifiedPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart21, canonicalTargetsOK_sound (220 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch21⟩

/-- Slice 22 of the finite list of target pattern keys. -/
def targetPart22 : List PatternKey := [⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 2,
    4, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, ⟨
    5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 1, 0,
    0, 0]⟩, ⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 3, 6,
    #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5,
    221, 3, 7, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch22 : canonicalTargetsOK (221 : ActiveMask 3) targetPart22 = true := by
  decide +kernel

/-- Slice 22 of the target serialization, with a pattern for every listed key. -/
def certifiedPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart22, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch22⟩

/-- Slice 23 of the finite list of target pattern keys. -/
def targetPart23 : List PatternKey := [⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 0,
    0, 0, 0]⟩, ⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0,
    6, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨
    5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 2, 4, #[0, 0, 0,
    1, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 2, 4,
    #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩, ⟨5,
    223, 2, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 7, #[0, 0, 0, 1,
    0]⟩, ⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 6, 7, #[1,
    0, 0, 0, 0]⟩]

theorem targetsMatch23 : canonicalTargetsOK (223 : ActiveMask 3) targetPart23 = true := by
  decide +kernel

/-- Slice 23 of the target serialization, with a pattern for every listed key. -/
def certifiedPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart23, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch23⟩

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012


/-- Slice 24 of the finite list of target pattern keys. -/
def targetPart24 : List PatternKey := [⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 254, 1,
    5, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, ⟨
    5, 254, 1, 6, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 1, 0,
    0, 0]⟩, ⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 3, 6,
    #[0, 0, 0, 0, 1]⟩, ⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5,
    254, 3, 7, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch24 : canonicalTargetsOK (254 : ActiveMask 3) targetPart24 = true := by
  decide +kernel

/-- Slice 24 of the target serialization, with a pattern for every listed key. -/
def certifiedPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart24, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch24⟩

/-- Slice 25 of the finite list of target pattern keys. -/
def targetPart25 : List PatternKey := [⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 0, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1,
    3, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨
    5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0,
    0, 1]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 6,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, ⟨5,
    255, 3, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 3, 7, #[0, 1, 0, 0,
    0]⟩, ⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch25 : canonicalTargetsOK (255 : ActiveMask 3) targetPart25 = true := by
  decide +kernel

/-- Slice 25 of the target serialization, with a pattern for every listed key. -/
def certifiedPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart25, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch25⟩

/-- Slice 26 of the finite list of target pattern keys. -/
def targetPart26 : List PatternKey := [⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 2, #[1, 0,
    0, 0, 0]⟩, ⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩, ⟨5, 495, 0,
    7, #[0, 0, 0, 1, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨
    5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 495, 5, 8, #[0, 0, 0,
    0, 1]⟩, ⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch26 : canonicalTargetsOK (495 : ActiveMask 3) targetPart26 = true := by
  decide +kernel

/-- Slice 26 of the target serialization, with a pattern for every listed key. -/
def certifiedPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart26, canonicalTargetsOK_sound (495 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch26⟩

/-- Slice 27 of the finite list of target pattern keys. -/
def targetPart27 : List PatternKey := [⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 2, #[1, 0,
    0, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 511, 0,
    7, #[0, 0, 1, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨
    5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 511, 2, 6, #[0, 0, 1,
    0, 0]⟩, ⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩]

theorem targetsMatch27 : canonicalTargetsOK (511 : ActiveMask 3) targetPart27 = true := by
  decide +kernel

/-- Slice 27 of the target serialization, with a pattern for every listed key. -/
def certifiedPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart27, canonicalTargetsOK_sound (511 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch27⟩

/-- Slice 28 of the finite list of target pattern keys. -/
def targetPart28 : List PatternKey := [⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 1023, 0, 7, #[0,
    0, 0, 0, 1]⟩, ⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩]

theorem targetsMatch28 : canonicalTargetsOK (1023 : ActiveMask 3) targetPart28 = true := by
  decide +kernel

/-- Slice 28 of the target serialization, with a pattern for every listed key. -/
def certifiedPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart28, canonicalTargetsOK_sound (1023 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch28⟩

end EN.Certificate.ReplayGluingRows.Block012
end
end

/- EN.Certificate.ReplayGluingRows.Block012.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block012

/-- The target keys grouped into the checked enumeration slices. -/
def targetParts :
    List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} := [certifiedPart0,
      certifiedPart1, certifiedPart2, certifiedPart3, certifiedPart4, certifiedPart5,
      certifiedPart6, certifiedPart7, certifiedPart8, certifiedPart9, certifiedPart10,
      certifiedPart11, certifiedPart12, certifiedPart13, certifiedPart14, certifiedPart15,
      certifiedPart16, certifiedPart17, certifiedPart18, certifiedPart19, certifiedPart20,
      certifiedPart21, certifiedPart22, certifiedPart23, certifiedPart24, certifiedPart25,
      certifiedPart26, certifiedPart27, certifiedPart28]

/-- Consecutive entries of targets, part 0. -/
def targetsChunk0 : Array PatternKey := #[
  ⟨3, 3, 0, 1, #[1, 0, 0]⟩,
  ⟨3, 3, 0, 1, #[1, 0, 1]⟩,
  ⟨3, 3, 0, 1, #[1, 1, 1]⟩,
  ⟨3, 3, 0, 1, #[2, 0, 0]⟩,
  ⟨3, 3, 0, 1, #[2, 0, 1]⟩,
  ⟨3, 3, 0, 1, #[3, 0, 0]⟩,
  ⟨3, 7, 0, 1, #[1, 0, 0]⟩,
  ⟨3, 7, 0, 1, #[1, 0, 1]⟩,
  ⟨3, 7, 0, 1, #[1, 1, 1]⟩,
  ⟨3, 7, 0, 1, #[2, 0, 0]⟩,
  ⟨3, 7, 0, 1, #[2, 0, 1]⟩,
  ⟨3, 7, 0, 1, #[3, 0, 0]⟩,
  ⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩,
  ⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩,
  ⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩,
  ⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩,
  ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩,
  ⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩,
  ⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩,
  ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩,
  ⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩,
  ⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩,
  ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩,
  ⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩,
  ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩,
  ⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩,
  ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩,
  ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩,
  ⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩,
  ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩,
  ⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩,
  ⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩,
  ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩,
  ⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩,
  ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩,
  ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩,
  ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩,
  ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩,
  ⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩,
  ⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩,
  ⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩,
  ⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 31, 2, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 127, 1, 5, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 4, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 254, 1, 6, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩
]

/-- Consecutive entries of targets, part 1. -/
def targetsChunk1 : Array PatternKey := #[
  ⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 495, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩
]

/-- The canonical keys against which the rows are compared. -/
def targets : Array PatternKey :=
  targetsChunk0 ++ targetsChunk1

theorem targetsMatch : targets.toList = targetParts.flatMap Subtype.val := by
  decide +kernel

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  have hmem := List.mem_flatMap.mp (targetsMatch ▸ hk)
  obtain ⟨part, _, hpart⟩ := hmem
  exact part.property k hpart

end EN.Certificate.ReplayGluingRows.Block012
end
end

/- ENReplay.Batches.GluingBlock012.B0000 -/
section
/- ENReplay.Batches.GluingBlock012.B0000 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩], [(0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (6, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩], [(0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (6, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨3, 3, 0, 1, #[2, 0, 0]⟩, ⟨3, 7, 0, 1, #[2, 0, 0]⟩], [(3, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (9, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4,
    31, 0, 1, #[1, 0, 0, 0]⟩], [(12, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (21, ⟨#[0, 1, 2, 3], #[0,
    1, 2, 3]⟩), (24, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (43, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩], [(0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (6, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 1]⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩], [(1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (7, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, ⟨
    4, 31, 1, 3, #[0, 0, 1, 0]⟩], [(15, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (28, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (37, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (50, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩)]),
  ([⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, ⟨
    4, 31, 1, 4, #[0, 0, 0, 1]⟩], [(18, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (31, ⟨#[2, 1, 0, 3], #[
    2, 1, 0, 3]⟩), (40, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩), (53, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩)]),
  ([⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, ⟨
    4, 63, 0, 1, #[1, 0, 0, 0]⟩], [(24, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (43, ⟨#[0, 2, 1, 3], #[
    0, 2, 1, 3]⟩), (47, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (58, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨
    4, 63, 0, 5, #[0, 0, 0, 1]⟩], [(34, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (55, ⟨#[1, 3, 0, 2], #[
    2, 0, 3, 1]⟩), (55, ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩), (61, ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 000. -/
def Row000From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row000From000Check : ∀ j : Fin 10,
    0 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000[j.val]?.getD ([], [])).2 (Row000From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row000From000OK (j : Fin 10) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row000From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩], [(0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (6, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨3, 3, 0, 1, #[2, 0, 0]⟩, ⟨3, 7, 0, 1, #[2, 0, 0]⟩], [(3, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (9, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4,
    31, 0, 1, #[1, 0, 0, 0]⟩], [(12, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (21, ⟨#[0, 1, 2, 3], #[0,
    1, 2, 3]⟩), (24, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (43, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩], [(0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (6, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 1]⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩], [(1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (7, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, ⟨
    4, 31, 1, 3, #[0, 0, 1, 0]⟩], [(15, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (28, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (37, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (50, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩)]),
  ([⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, ⟨
    4, 31, 1, 4, #[0, 0, 0, 1]⟩], [(18, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (31, ⟨#[2, 1, 0, 3], #[
    2, 1, 0, 3]⟩), (40, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩), (53, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩)]),
  ([⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, ⟨
    4, 63, 0, 1, #[1, 0, 0, 0]⟩], [(24, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (43, ⟨#[0, 2, 1, 3], #[
    0, 2, 1, 3]⟩), (47, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (58, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨
    4, 63, 0, 5, #[0, 0, 0, 1]⟩], [(34, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (55, ⟨#[1, 3, 0, 2], #[
    2, 0, 3, 1]⟩), (55, ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩), (61, ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 001. -/
def Row001From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row001From000Check : ∀ j : Fin 10,
    1 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000[j.val]?.getD ([], [])).2 (Row001From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row001From000OK (j : Fin 10) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row001From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([⟨3, 3, 0, 1, #[3, 0, 0]⟩, ⟨3, 7, 0, 1, #[3, 0, 0]⟩], [(5, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (11, ⟨
    #[0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, ⟨4,
    31, 0, 1, #[2, 0, 0, 0]⟩], [(14, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (23, ⟨#[0, 1, 2, 3], #[0,
    1, 2, 3]⟩), (27, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (46, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨3, 3, 0, 1, #[2, 0, 0]⟩, ⟨3, 7, 0, 1, #[2, 0, 0]⟩], [(3, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (9, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨3, 3, 0, 1, #[2, 0, 1]⟩, ⟨3, 7, 0, 1, #[2, 0, 1]⟩], [(4, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (10, ⟨
    #[0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, ⟨4, 30, 1, 2, #[2, 0, 0, 0]⟩, ⟨
    4, 31, 1, 3, #[0, 0, 2, 0]⟩], [(17, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (30, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (39, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (51, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩)]),
  ([⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, ⟨
    4, 31, 1, 4, #[0, 0, 0, 2]⟩], [(20, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (32, ⟨#[2, 1, 0, 3], #[
    2, 1, 0, 3]⟩), (41, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩), (54, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩)]),
  ([⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, ⟨
    4, 63, 0, 1, #[2, 0, 0, 0]⟩], [(27, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (46, ⟨#[0, 2, 1, 3], #[
    0, 2, 1, 3]⟩), (49, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (60, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, ⟨
    4, 63, 0, 5, #[0, 0, 0, 2]⟩], [(36, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (57, ⟨#[1, 3, 0, 2], #[
    2, 0, 3, 1]⟩), (57, ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩), (62, ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 002. -/
def Row002From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row002From000Check : ∀ j : Fin 10,
    2 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000[j.val]?.getD ([], [])).2 (Row002From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row002From000OK (j : Fin 10) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row002From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([⟨5, 15, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 2, #[1, 0, 0,
    0, 0]⟩, ⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 1, #[1,
    0, 0, 0, 0]⟩, ⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 2,
    3, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5,
    223, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 3, #[1, 0, 0, 0,
    0]⟩, ⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩], [(64, ⟨#[0, 1, 3,
    2, 4], #[0, 1, 3, 2, 4]⟩), (67, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (68, ⟨#[0, 1, 4, 3, 2
    ], #[0, 1, 4, 3, 2]⟩), (89, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (68, ⟨#[0, 3, 2, 1, 4],
    #[0, 3, 2, 1, 4]⟩), (89, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (134, ⟨#[0, 1, 3, 2, 4], #[
    0, 1, 3, 2, 4]⟩), (157, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (69, ⟨#[0, 3, 1, 4, 2], #[0,
    2, 4, 1, 3]⟩), (135, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (93, ⟨#[0, 2, 3, 4, 1], #[0, 4,
    1, 2, 3]⟩), (159, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (93, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3,
    4, 1]⟩), (159, ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩), (164, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1,
    3]⟩), (214, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩)]),
  ([⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4,
    31, 0, 1, #[1, 0, 0, 0]⟩], [(12, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (21, ⟨#[0, 1, 3, 2], #[0,
    1, 3, 2]⟩), (24, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (43, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]),
  ([⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, ⟨4,
    31, 0, 1, #[1, 1, 0, 0]⟩], [(13, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (22, ⟨#[0, 1, 3, 2], #[0,
    1, 3, 2]⟩), (26, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (45, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]),
  ([⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 2, #[1, 0, 0,
    0, 0]⟩, ⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 4, #[
    0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 62,
    1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩,
    ⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 6, #[0, 1,
    0, 0, 0]⟩, ⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 5, #[0, 1, 0, 0, 0]⟩], [(65, ⟨#[0,
    3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (74, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (81, ⟨#[0, 2,
    4, 3, 1], #[0, 4, 1, 3, 2]⟩), (116, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (75, ⟨#[0, 4, 2,
    1, 3], #[0, 3, 2, 4, 1]⟩), (91, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (141, ⟨#[0, 3, 4, 1,
    2], #[0, 3, 4, 1, 2]⟩), (160, ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩), (82, ⟨#[0, 4, 3, 2, 1],
    #[0, 4, 3, 2, 1]⟩), (142, ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩), (101, ⟨#[0, 2, 4, 3, 1], #[
    0, 4, 1, 3, 2]⟩), (178, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (117, ⟨#[0, 4, 2, 1, 3], #[0,
    3, 2, 4, 1]⟩), (161, ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩), (179, ⟨#[0, 4, 3, 2, 1], #[0, 4,
    3, 2, 1]⟩), (215, ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩)]),
  ([⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 5, #[1, 0, 0,
    0, 0]⟩, ⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[
    0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 62,
    3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩,
    ⟨5, 254, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 6, #[0, 1,
    0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 1, 0, 0]⟩], [(66, ⟨#[0,
    3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (78, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (85, ⟨#[0, 2,
    4, 3, 1], #[0, 4, 1, 3, 2]⟩), (121, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (80, ⟨#[1, 3, 2,
    0, 4], #[3, 0, 2, 1, 4]⟩), (99, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (147, ⟨#[1, 2, 4, 0,
    3], #[3, 0, 1, 4, 2]⟩), (168, ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩), (88, ⟨#[0, 4, 3, 2, 1],
    #[0, 4, 3, 2, 1]⟩), (150, ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩), (105, ⟨#[1, 3, 4, 2, 0], #[
    4, 0, 3, 1, 2]⟩), (183, ⟨#[1, 3, 4, 2, 0], #[4, 0, 3, 1, 2]⟩), (125, ⟨#[0, 4, 2, 1, 3], #[0,
    3, 2, 4, 1]⟩), (172, ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩), (187, ⟨#[1, 4, 3, 2, 0], #[4, 0,
    3, 2, 1]⟩), (218, ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩)]),
  ([⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 2, #[1, 0, 0,
    0, 0]⟩, ⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 0, 1, #[
    1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 63,
    1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩,
    ⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 0, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩], [(68, ⟨#[0,
    3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (89, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (92, ⟨#[0, 2,
    4, 3, 1], #[0, 4, 1, 3, 2]⟩), (126, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (90, ⟨#[0, 4, 2,
    1, 3], #[0, 3, 2, 4, 1]⟩), (106, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (158, ⟨#[0, 3, 4, 1,
    2], #[0, 3, 4, 1, 2]⟩), (194, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (93, ⟨#[0, 4, 3, 2, 1],
    #[0, 4, 3, 2, 1]⟩), (159, ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩), (107, ⟨#[0, 2, 4, 3, 1], #[
    0, 4, 1, 3, 2]⟩), (197, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (127, ⟨#[0, 4, 2, 1, 3], #[0,
    3, 2, 4, 1]⟩), (195, ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩), (198, ⟨#[0, 4, 3, 2, 1], #[0, 4,
    3, 2, 1]⟩), (225, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩)]),
  ([⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[1, 0, 0,
    0, 0]⟩, ⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 5, #[
    0, 1, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 63,
    3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩,
    ⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 1,
    0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 0, 1, 0, 0]⟩], [(70, ⟨#[0,
    3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (96, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (96, ⟨#[0, 2,
    4, 3, 1], #[0, 4, 1, 3, 2]⟩), (130, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (100, ⟨#[0, 4, 3,
    1, 2], #[0, 3, 4, 2, 1]⟩), (111, ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩), (169, ⟨#[0, 3, 4, 1,
    2], #[0, 3, 4, 1, 2]⟩), (202, ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩), (100, ⟨#[0, 4, 3, 2, 1
    ], #[0, 4, 3, 2, 1]⟩), (169, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩), (111, ⟨#[1, 3, 4, 2, 0],
    #[4, 0, 3, 1, 2]⟩), (202, ⟨#[1, 3, 4, 2, 0], #[4, 0, 3, 1, 2]⟩), (133, ⟨#[0, 4, 3, 2, 1], #[
    0, 4, 3, 2, 1]⟩), (206, ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩), (206, ⟨#[1, 4, 3, 2, 0], #[4,
    0, 3, 2, 1]⟩), (228, ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩)])
]

/-- The block column at an offset from column 000 in row 003. -/
def Row003From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row003From000Check : ∀ j : Fin 10,
    3 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000[j.val]?.getD ([], [])).2 (Row003From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row003From000OK (j : Fin 10) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row003From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩], [(0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (6, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 1]⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩], [(1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (7, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, ⟨
    4, 31, 1, 3, #[0, 0, 1, 0]⟩], [(15, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (28, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (37, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (50, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩)]),
  ([⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, ⟨
    4, 31, 1, 4, #[0, 0, 0, 1]⟩], [(18, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (31, ⟨#[2, 1, 0, 3], #[
    2, 1, 0, 3]⟩), (40, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩), (53, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩)]),
  ([⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, ⟨
    4, 63, 0, 1, #[1, 0, 0, 0]⟩], [(24, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (43, ⟨#[0, 2, 1, 3], #[
    0, 2, 1, 3]⟩), (47, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (58, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨
    4, 63, 0, 5, #[0, 0, 0, 1]⟩], [(34, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (55, ⟨#[1, 3, 0, 2], #[
    2, 0, 3, 1]⟩), (55, ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩), (61, ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 004. -/
def Row004From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row004From000Check : ∀ j : Fin 10,
    4 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000[j.val]?.getD ([], [])).2 (Row004From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row004From000OK (j : Fin 10) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row004From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨3, 3, 0, 1, #[1, 1, 1]⟩, ⟨3, 7, 0, 1, #[1, 1, 1]⟩], [(2, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (8, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, ⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, ⟨
    4, 31, 1, 3, #[0, 1, 1, 0]⟩], [(16, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (29, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (38, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (52, ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩)]),
  ([⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, ⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, ⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩, ⟨
    4, 31, 1, 4, #[0, 1, 0, 1]⟩], [(19, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (33, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (42, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩), (56, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩)]),
  ([⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, ⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, ⟨
    4, 63, 0, 1, #[1, 0, 1, 0]⟩], [(25, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (44, ⟨#[0, 2, 1, 3], #[
    0, 2, 1, 3]⟩), (48, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (59, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩)]),
  ([⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, ⟨
    4, 63, 0, 5, #[0, 0, 1, 1]⟩], [(35, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (56, ⟨#[1, 3, 0, 2], #[
    2, 0, 3, 1]⟩), (56, ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩), (63, ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩)])
]

/-- The block column at an offset from column 000 in row 005. -/
def Row005From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row005From000Check : ∀ j : Fin 10,
    5 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000[j.val]?.getD ([], [])).2 (Row005From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row005From000OK (j : Fin 10) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row005From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end
end

/- ENReplay.Batches.GluingBlock012.B0001 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 4, #[0, 0, 1,
    0, 0]⟩, ⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 4, #[0,
    0, 1, 0, 0]⟩, ⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 220,
    2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩,
    ⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 7, #[0, 0,
    0, 1, 0]⟩, ⟨5, 254, 3, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 255, 3, 6, #[0, 0, 0, 0, 1]⟩], [(71, ⟨#[2,
    0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (76, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (83, ⟨#[2, 0,
    4, 1, 3], #[1, 3, 0, 4, 2]⟩), (94, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (83, ⟨#[2, 1, 3,
    0, 4], #[3, 1, 0, 2, 4]⟩), (94, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (102, ⟨#[2, 0, 3, 1,
    4], #[1, 3, 0, 2, 4]⟩), (108, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (138, ⟨#[0, 4, 1, 3, 2
    ], #[0, 2, 4, 3, 1]⟩), (153, ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩), (152, ⟨#[3, 0, 4, 2, 1],
    #[1, 4, 3, 0, 2]⟩), (174, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (152, ⟨#[3, 2, 1, 0, 4], #[
    3, 2, 1, 0, 4]⟩), (174, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (190, ⟨#[4, 0, 2, 1, 3], #[1,
    3, 2, 4, 0]⟩), (209, ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩)]),
  ([⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 5, #[0, 0, 1,
    0, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 3, 4, #[0,
    0, 1, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 220,
    2, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩,
    ⟨5, 223, 2, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 6, #[0, 0,
    0, 0, 1]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 0, 1]⟩], [(72, ⟨#[2,
    0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (77, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (84, ⟨#[2, 0,
    4, 1, 3], #[1, 3, 0, 4, 2]⟩), (95, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (87, ⟨#[2, 1, 3,
    0, 4], #[3, 1, 0, 2, 4]⟩), (98, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (104, ⟨#[3, 1, 4, 0,
    2], #[3, 1, 4, 0, 2]⟩), (110, ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩), (140, ⟨#[3, 0, 4, 2, 1
    ], #[1, 4, 3, 0, 2]⟩), (148, ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩), (146, ⟨#[3, 0, 4, 2, 1],
    #[1, 4, 3, 0, 2]⟩), (166, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (154, ⟨#[3, 2, 1, 0, 4], #[
    3, 2, 1, 0, 4]⟩), (170, ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩), (184, ⟨#[4, 1, 3, 0, 2], #[3,
    1, 4, 2, 0]⟩), (203, ⟨#[4, 1, 3, 0, 2], #[3, 1, 4, 2, 0]⟩)]),
  ([⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 5, #[0, 1,
    0, 0, 0]⟩, ⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0,
    4, #[0, 1, 0, 0, 0]⟩, ⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨
    5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 4, 6, #[0, 1, 0,
    0, 0]⟩, ⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 5,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 511, 2, 5, #[0, 0, 0, 1, 0]⟩], [
    (112, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (118, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
    (119, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (128, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
    (141, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (160, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩),
    (180, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (199, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩),
    (144, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (189, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩),
    (175, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩), (208, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩),
    (179, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (215, ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩),
    (221, ⟨#[1, 3, 2, 4, 0], #[4, 0, 2, 1, 3]⟩), (231, ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩)]),
  ([⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 1,
    0, 0, 0]⟩, ⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2,
    4, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨
    5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 1,
    0, 0]⟩, ⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7,
    #[0, 0, 0, 1, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 1, 0]⟩], [
    (113, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (120, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
    (120, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (129, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
    (151, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (167, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩),
    (182, ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩), (201, ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩),
    (151, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (182, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
    (167, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (201, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
    (193, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (217, ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩),
    (217, ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩), (227, ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩)])
]

/-- The block column at an offset from column 000 in row 006. -/
def Row006From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row006From000Check : ∀ j : Fin 10,
    6 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000[j.val]?.getD ([], [])).2 (Row006From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row006From000OK (j : Fin 10) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row006From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 3, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 0,
    1, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 3, 4, #[0,
    0, 0, 1, 0]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 127, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 220,
    2, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩,
    ⟨5, 223, 2, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0,
    0, 0, 1]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 255, 1, 5, #[0, 0, 0, 0, 1]⟩], [(73, ⟨#[2,
    0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (79, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (86, ⟨#[3, 0,
    4, 1, 2], #[1, 3, 4, 0, 2]⟩), (97, ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩), (86, ⟨#[3, 1, 2,
    0, 4], #[3, 1, 2, 0, 4]⟩), (97, ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩), (103, ⟨#[4, 0, 2, 1,
    3], #[1, 3, 2, 4, 0]⟩), (109, ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩), (139, ⟨#[4, 1, 2, 0, 3
    ], #[3, 1, 2, 4, 0]⟩), (145, ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩), (149, ⟨#[2, 1, 4, 3, 0],
    #[4, 1, 0, 3, 2]⟩), (165, ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩), (149, ⟨#[2, 3, 0, 1, 4], #[
    2, 3, 0, 1, 4]⟩), (165, ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩), (181, ⟨#[4, 0, 2, 1, 3], #[1,
    3, 2, 4, 0]⟩), (200, ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩)]),
  ([⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 1,
    0, 0, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0,
    7, #[0, 1, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, ⟨
    5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 6, 7, #[0, 0, 1,
    0, 0]⟩, ⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 495, 5, 8, #[0, 0, 0, 0, 1]⟩, ⟨5, 511, 2, 6, #[0, 0, 0, 0, 1]⟩], [
    (114, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (122, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩),
    (124, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (132, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩),
    (143, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (162, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩),
    (186, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩), (205, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩),
    (156, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (191, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩),
    (176, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (210, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩),
    (188, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (219, ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩),
    (222, ⟨#[4, 1, 3, 2, 0], #[4, 1, 3, 2, 0]⟩), (232, ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩)]),
  ([⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 0,
    1, 0, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 2,
    6, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩, ⟨
    5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 6, #[0, 0, 1,
    0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 495, 0, 7,
    #[0, 0, 0, 0, 1]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 0, 1]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 0, 1]⟩], [
    (115, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (123, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩),
    (123, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩), (131, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩),
    (155, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (171, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩),
    (185, ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩), (204, ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩),
    (155, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩), (185, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
    (171, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (204, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩),
    (192, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩), (216, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩),
    (216, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩), (226, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 007. -/
def Row007From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row007From000Check : ∀ j : Fin 10,
    7 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000[j.val]?.getD ([], [])).2 (Row007From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row007From000OK (j : Fin 10) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row007From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 008 starting at column 000. -/
def Row008From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 0,
    0, 0, 0]⟩, ⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 0,
    1, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨
    5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 3, #[1, 0, 0,
    0, 0]⟩, ⟨5, 511, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 2,
    #[1, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩], [
    (134, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (157, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩),
    (158, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (194, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩),
    (158, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (194, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩),
    (213, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (224, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩),
    (164, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (214, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩),
    (198, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (225, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩),
    (198, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (225, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩),
    (230, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩), (235, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩)]),
  ([⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[1, 0,
    0, 0, 0]⟩, ⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1,
    6, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨
    5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[1, 0, 0,
    0, 0]⟩, ⟨5, 511, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 6,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩], [
    (136, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (163, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩),
    (163, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (196, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
    (173, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (207, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩),
    (220, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (229, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
    (173, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (220, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩),
    (207, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (229, ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩),
    (212, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (234, ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩),
    (234, ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩), (237, ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩)])
]

/-- The block column at an offset from column 000 in row 008. -/
def Row008From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row008From000Check : ∀ j : Fin 10,
    8 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row008From000[j.val]?.getD ([], [])).2 (Row008From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row008From000OK (j : Fin 10) (hupper : 8 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 8).val] = some F ∧
      decodeFlag root block.flags[(Row008From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row008From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 8) (Row008From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row008From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end

section
namespace EN.Certificate.ReplayGluingRows.Block012



/-- The pattern keys and flag relabelings for row 009 starting at column 000. -/
def Row009From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 6, 7, #[1, 0,
    0, 0, 0]⟩, ⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 3,
    7, #[0, 1, 0, 0, 0]⟩, ⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, ⟨
    5, 223, 6, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 5, 8, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 3, 7, #[0, 1, 0,
    0, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 511, 2, 6,
    #[0, 0, 1, 0, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩], [
    (137, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (177, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩),
    (177, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (211, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩),
    (177, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (211, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩),
    (223, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (233, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩),
    (177, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (223, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩),
    (211, ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩), (233, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩),
    (211, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩), (233, ⟨#[2, 4, 1, 0, 3], #[3, 2, 0, 4, 1]⟩),
    (233, ⟨#[2, 4, 1, 3, 0], #[4, 2, 0, 3, 1]⟩), (236, ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 009. -/
def Row009From000Column (j : Fin 10) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row009From000Check : ∀ j : Fin 10,
    9 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row009From000[j.val]?.getD ([], [])).2 (Row009From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row009From000OK (j : Fin 10) (hupper : 9 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 9).val] = some F ∧
      decodeFlag root block.flags[(Row009From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row009From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 9) (Row009From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row009From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block012
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block012 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block012



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block012.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block012.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block012.Row000From000,
  EN.Certificate.ReplayGluingRows.Block012.Row001From000,
  EN.Certificate.ReplayGluingRows.Block012.Row002From000,
  EN.Certificate.ReplayGluingRows.Block012.Row003From000,
  EN.Certificate.ReplayGluingRows.Block012.Row004From000,
  EN.Certificate.ReplayGluingRows.Block012.Row005From000,
  EN.Certificate.ReplayGluingRows.Block012.Row006From000,
  EN.Certificate.ReplayGluingRows.Block012.Row007From000,
  EN.Certificate.ReplayGluingRows.Block012.Row008From000,
  EN.Certificate.ReplayGluingRows.Block012.Row009From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block012.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block012.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block012.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block012.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block012.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block012.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block012.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block012.Row007From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block012.Row008From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block012.Row009From000OK j hupper

theorem flagPresent (i : Fin block.flags.size) : (decodeFlag root block.flags[i.val]).isSome := by
  obtain ⟨F, G, hF, hG, h⟩ := cellsOK i i le_rfl
  simp [hF]

/-- The flags used to form the block’s rooted graph products. -/
def flags (i : Fin block.flags.size) :
    RootedFlag root.graph root.status (Fin (block.flags[i.val]).extensionSize) :=
  (decodeFlag root block.flags[i.val]).get (flagPresent i)

theorem decode_eq (i : Fin block.flags.size) : decodeFlag root block.flags[i.val] = some (flags
    i) :=
  (Option.some_get (flagPresent i)).symm

theorem keys_eq (i j : Fin block.flags.size) (hupper : i ≤ j) :
    (flags i).replayGluing (flags j) = some (keys i j) := by
  obtain ⟨F, G, hf, hg, hkeys⟩ := cellsOK i j hupper
  rw [decode_eq i, Option.some.injEq] at hf
  rw [decode_eq j, Option.some.injEq] at hg
  rw [hf, hg]
  exact hkeys

theorem weightsOK : ∀ s ∈ block.squares.toList, 0 ≤ s.weight := by
  have h : block.squares.toList.all (fun s => decide (0 ≤ s.weight)) = true := by
    decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)

/-- The lookup table for canonical coefficients in this certificate block. -/
def table : CoefficientTable := replayBlockTable
    EN.Certificate.ReplaySquareRows.Block012.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block012.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block012.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block012.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block012
end
end
