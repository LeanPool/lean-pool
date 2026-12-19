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
public import LeanPool.ErdosNesetril.Certificate.ReplaySquareRows.Block000Matrix

/-! Check gluing witnesses and assemble the verified table for block 001. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Targets -/
section
/- EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Targets -/
section
/- EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Targets00 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows000From000


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[0, 0, 0]⟩, ⟨3, 3, 0, 1, #[0, 0, 1]⟩, ⟨3, 3,
    0, 1, #[0, 1, 1]⟩, ⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 3, 0, 1, #[1, 0, 1]⟩, ⟨3, 3, 0, 1, #[2, 0,
    0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[0, 0, 0]⟩, ⟨3, 7, 0, 1, #[0, 0, 1]⟩, ⟨3, 7,
    0, 1, #[0, 1, 1]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩, ⟨3, 7, 0, 1, #[2, 0,
    0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

/-- Slice 2 of the finite list of target pattern keys. -/
def targetPart2 : List PatternKey := [⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩, ⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩,
    ⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩]

theorem targetsMatch2 : canonicalTargetsOK (7 : ActiveMask 2) targetPart2 = true := by
  decide +kernel

/-- Slice 2 of the target serialization, with a pattern for every listed key. -/
def certifiedPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart2, canonicalTargetsOK_sound (7 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch2⟩

/-- Slice 3 of the finite list of target pattern keys. -/
def targetPart3 : List PatternKey := [⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, ⟨4, 13, 0, 2, #[0, 0, 0, 1]
    ⟩, ⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩, ⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩,
    ⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩]

theorem targetsMatch3 : canonicalTargetsOK (13 : ActiveMask 2) targetPart3 = true := by
  decide +kernel

/-- Slice 3 of the target serialization, with a pattern for every listed key. -/
def certifiedPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart3, canonicalTargetsOK_sound (13 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch3⟩

/-- Slice 4 of the finite list of target pattern keys. -/
def targetPart4 : List PatternKey := [⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[0, 0, 1, 0]
    ⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩,
    ⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, ⟨
    4, 15, 0, 3, #[0, 0, 1, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, ⟨4,
    15, 2, 3, #[0, 0, 0, 1]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩]

theorem targetsMatch4 : canonicalTargetsOK (15 : ActiveMask 2) targetPart4 = true := by
  decide +kernel

/-- Slice 4 of the target serialization, with a pattern for every listed key. -/
def certifiedPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart4, canonicalTargetsOK_sound (15 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch4⟩

/-- Slice 5 of the finite list of target pattern keys. -/
def targetPart5 : List PatternKey := [⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, ⟨4, 30, 1, 2, #[0, 0, 0, 1]
    ⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩]

theorem targetsMatch5 : canonicalTargetsOK (30 : ActiveMask 2) targetPart5 = true := by
  decide +kernel

/-- Slice 5 of the target serialization, with a pattern for every listed key. -/
def certifiedPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart5, canonicalTargetsOK_sound (30 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch5⟩

/-- Slice 6 of the finite list of target pattern keys. -/
def targetPart6 : List PatternKey := [⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[0, 0, 1, 0]
    ⟩, ⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩,
    ⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩, ⟨
    4, 31, 1, 3, #[0, 0, 1, 0]⟩, ⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩, ⟨4,
    31, 1, 4, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩]

theorem targetsMatch6 : canonicalTargetsOK (31 : ActiveMask 2) targetPart6 = true := by
  decide +kernel

/-- Slice 6 of the target serialization, with a pattern for every listed key. -/
def certifiedPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart6, canonicalTargetsOK_sound (31 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch6⟩

/-- Slice 7 of the finite list of target pattern keys. -/
def targetPart7 : List PatternKey := [⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩, ⟨4, 63, 0, 1, #[0, 0, 1, 0]
    ⟩, ⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 63, 0, 5, #[0, 0, 0, 0]⟩, ⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩]

theorem targetsMatch7 : canonicalTargetsOK (63 : ActiveMask 2) targetPart7 = true := by
  decide +kernel

/-- Slice 7 of the target serialization, with a pattern for every listed key. -/
def certifiedPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart7, canonicalTargetsOK_sound (63 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch7⟩

end EN.Certificate.ReplayGluingRows.Block001.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows000From000


/-- Slice 8 of the finite list of target pattern keys. -/
def targetPart8 : List PatternKey := [⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch8 : canonicalTargetsOK (15 : ActiveMask 3) targetPart8 = true := by
  decide +kernel

/-- Slice 8 of the target serialization, with a pattern for every listed key. -/
def certifiedPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart8, canonicalTargetsOK_sound (15 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch8⟩

/-- Slice 9 of the finite list of target pattern keys. -/
def targetPart9 : List PatternKey := [⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 4, #[0, 0, 0,
    0, 0]⟩]

theorem targetsMatch9 : canonicalTargetsOK (29 : ActiveMask 3) targetPart9 = true := by
  decide +kernel

/-- Slice 9 of the target serialization, with a pattern for every listed key. -/
def certifiedPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart9, canonicalTargetsOK_sound (29 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch9⟩

/-- Slice 10 of the finite list of target pattern keys. -/
def targetPart10 : List PatternKey := [⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 2, #[0, 0, 0,
    0, 0]⟩, ⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch10 : canonicalTargetsOK (31 : ActiveMask 3) targetPart10 = true := by
  decide +kernel

/-- Slice 10 of the target serialization, with a pattern for every listed key. -/
def certifiedPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart10, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch10⟩

/-- Slice 11 of the finite list of target pattern keys. -/
def targetPart11 : List PatternKey := [⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[0, 0, 0,
    0, 0]⟩, ⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch11 : canonicalTargetsOK (59 : ActiveMask 3) targetPart11 = true := by
  decide +kernel

/-- Slice 11 of the target serialization, with a pattern for every listed key. -/
def certifiedPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart11, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch11⟩

/-- Slice 12 of the finite list of target pattern keys. -/
def targetPart12 : List PatternKey := [⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 3, #[0, 0, 0,
    0, 0]⟩, ⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch12 : canonicalTargetsOK (62 : ActiveMask 3) targetPart12 = true := by
  decide +kernel

/-- Slice 12 of the target serialization, with a pattern for every listed key. -/
def certifiedPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart12, canonicalTargetsOK_sound (62 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch12⟩

/-- Slice 13 of the finite list of target pattern keys. -/
def targetPart13 : List PatternKey := [⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 3, #[0, 0, 0,
    0, 0]⟩, ⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[0,
    0, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch13 : canonicalTargetsOK (63 : ActiveMask 3) targetPart13 = true := by
  decide +kernel

/-- Slice 13 of the target serialization, with a pattern for every listed key. -/
def certifiedPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart13, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch13⟩

/-- Slice 14 of the finite list of target pattern keys. -/
def targetPart14 : List PatternKey := [⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 0,
    0, 0, 0]⟩]

theorem targetsMatch14 : canonicalTargetsOK (126 : ActiveMask 3) targetPart14 = true := by
  decide +kernel

/-- Slice 14 of the target serialization, with a pattern for every listed key. -/
def certifiedPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart14, canonicalTargetsOK_sound (126 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch14⟩

/-- Slice 15 of the finite list of target pattern keys. -/
def targetPart15 : List PatternKey := [⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 2, #[0, 0,
    0, 0, 0]⟩, ⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch15 : canonicalTargetsOK (127 : ActiveMask 3) targetPart15 = true := by
  decide +kernel

/-- Slice 15 of the target serialization, with a pattern for every listed key. -/
def certifiedPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart15, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch15⟩

end EN.Certificate.ReplayGluingRows.Block001.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows000From000


/-- Slice 16 of the finite list of target pattern keys. -/
def targetPart16 : List PatternKey := [⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 3, #[0, 0,
    0, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch16 : canonicalTargetsOK (187 : ActiveMask 3) targetPart16 = true := by
  decide +kernel

/-- Slice 16 of the target serialization, with a pattern for every listed key. -/
def certifiedPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart16, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch16⟩

/-- Slice 17 of the finite list of target pattern keys. -/
def targetPart17 : List PatternKey := [⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 3, #[0, 0,
    0, 0, 0]⟩, ⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch17 : canonicalTargetsOK (191 : ActiveMask 3) targetPart17 = true := by
  decide +kernel

/-- Slice 17 of the target serialization, with a pattern for every listed key. -/
def certifiedPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart17, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch17⟩

/-- Slice 18 of the finite list of target pattern keys. -/
def targetPart18 : List PatternKey := [⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 3, #[0, 0,
    0, 0, 0]⟩]

theorem targetsMatch18 : canonicalTargetsOK (207 : ActiveMask 3) targetPart18 = true := by
  decide +kernel

/-- Slice 18 of the target serialization, with a pattern for every listed key. -/
def certifiedPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart18, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch18⟩

/-- Slice 19 of the finite list of target pattern keys. -/
def targetPart19 : List PatternKey := [⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[0, 0,
    0, 0, 0]⟩, ⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch19 : canonicalTargetsOK (221 : ActiveMask 3) targetPart19 = true := by
  decide +kernel

/-- Slice 19 of the target serialization, with a pattern for every listed key. -/
def certifiedPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart19, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch19⟩

/-- Slice 20 of the finite list of target pattern keys. -/
def targetPart20 : List PatternKey := [⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[0, 0,
    0, 0, 0]⟩, ⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0,
    6, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch20 : canonicalTargetsOK (223 : ActiveMask 3) targetPart20 = true := by
  decide +kernel

/-- Slice 20 of the target serialization, with a pattern for every listed key. -/
def certifiedPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart20, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch20⟩

/-- Slice 21 of the finite list of target pattern keys. -/
def targetPart21 : List PatternKey := [⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 3, #[0, 0,
    0, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch21 : canonicalTargetsOK (254 : ActiveMask 3) targetPart21 = true := by
  decide +kernel

/-- Slice 21 of the target serialization, with a pattern for every listed key. -/
def certifiedPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart21, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch21⟩

/-- Slice 22 of the finite list of target pattern keys. -/
def targetPart22 : List PatternKey := [⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 0, 3, #[0, 0,
    0, 0, 0]⟩, ⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1,
    5, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch22 : canonicalTargetsOK (255 : ActiveMask 3) targetPart22 = true := by
  decide +kernel

/-- Slice 22 of the target serialization, with a pattern for every listed key. -/
def certifiedPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart22, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch22⟩

/-- Slice 23 of the finite list of target pattern keys. -/
def targetPart23 : List PatternKey := [⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 5, #[0, 0,
    0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch23 : canonicalTargetsOK (495 : ActiveMask 3) targetPart23 = true := by
  decide +kernel

/-- Slice 23 of the target serialization, with a pattern for every listed key. -/
def certifiedPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart23, canonicalTargetsOK_sound (495 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch23⟩

end EN.Certificate.ReplayGluingRows.Block001.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows000From000


/-- Slice 24 of the finite list of target pattern keys. -/
def targetPart24 : List PatternKey := [⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 0,
    0, 0, 0]⟩]

theorem targetsMatch24 : canonicalTargetsOK (511 : ActiveMask 3) targetPart24 = true := by
  decide +kernel

/-- Slice 24 of the target serialization, with a pattern for every listed key. -/
def certifiedPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart24, canonicalTargetsOK_sound (511 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch24⟩

end EN.Certificate.ReplayGluingRows.Block001.Rows000From000
end
end

/- EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows000From000

/-- The target keys grouped into the checked enumeration slices. -/
def targetParts :
    List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} := [certifiedPart0,
      certifiedPart1, certifiedPart2, certifiedPart3, certifiedPart4, certifiedPart5,
      certifiedPart6, certifiedPart7, certifiedPart8, certifiedPart9, certifiedPart10,
      certifiedPart11, certifiedPart12, certifiedPart13, certifiedPart14, certifiedPart15,
      certifiedPart16, certifiedPart17, certifiedPart18, certifiedPart19, certifiedPart20,
      certifiedPart21, certifiedPart22, certifiedPart23, certifiedPart24]

/-- The canonical keys against which the rows are compared. -/
def targets : Array PatternKey := #[
  ⟨3, 3, 0, 1, #[0, 0, 0]⟩,
  ⟨3, 3, 0, 1, #[0, 0, 1]⟩,
  ⟨3, 3, 0, 1, #[0, 1, 1]⟩,
  ⟨3, 3, 0, 1, #[1, 0, 0]⟩,
  ⟨3, 3, 0, 1, #[1, 0, 1]⟩,
  ⟨3, 3, 0, 1, #[2, 0, 0]⟩,
  ⟨3, 7, 0, 1, #[0, 0, 0]⟩,
  ⟨3, 7, 0, 1, #[0, 0, 1]⟩,
  ⟨3, 7, 0, 1, #[0, 1, 1]⟩,
  ⟨3, 7, 0, 1, #[1, 0, 0]⟩,
  ⟨3, 7, 0, 1, #[1, 0, 1]⟩,
  ⟨3, 7, 0, 1, #[2, 0, 0]⟩,
  ⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩,
  ⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩,
  ⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩,
  ⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩,
  ⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩,
  ⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩,
  ⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩,
  ⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩,
  ⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩,
  ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩,
  ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩,
  ⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩,
  ⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩,
  ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩,
  ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩,
  ⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩,
  ⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩,
  ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩,
  ⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩,
  ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 0, 0, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩,
  ⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩,
  ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩,
  ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩,
  ⟨4, 63, 0, 1, #[0, 0, 0, 0]⟩,
  ⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 0, 0]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩,
  ⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 31, 2, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩
]

theorem targetsMatch : targets.toList = targetParts.flatMap Subtype.val := by
  decide +kernel

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  have hmem := List.mem_flatMap.mp (targetsMatch ▸ hk)
  obtain ⟨part, _, hpart⟩ := hmem
  exact part.property k hpart

end EN.Certificate.ReplayGluingRows.Block001.Rows000From000
end
end

/- EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Targets -/
section
/- EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Targets00 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows004From000


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 58, 1, 5, #[0, 0, 0,
    0, 0]⟩, ⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (58 : ActiveMask 3) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (58 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 1, 5, #[0, 0, 0,
    0, 0]⟩, ⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (59 : ActiveMask 3) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch1⟩

/-- Slice 2 of the finite list of target pattern keys. -/
def targetPart2 : List PatternKey := [⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 5, #[0, 0, 0,
    0, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch2 : canonicalTargetsOK (62 : ActiveMask 3) targetPart2 = true := by
  decide +kernel

/-- Slice 2 of the target serialization, with a pattern for every listed key. -/
def certifiedPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart2, canonicalTargetsOK_sound (62 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch2⟩

/-- Slice 3 of the finite list of target pattern keys. -/
def targetPart3 : List PatternKey := [⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 0,
    0, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch3 : canonicalTargetsOK (63 : ActiveMask 3) targetPart3 = true := by
  decide +kernel

/-- Slice 3 of the target serialization, with a pattern for every listed key. -/
def certifiedPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart3, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch3⟩

/-- Slice 4 of the finite list of target pattern keys. -/
def targetPart4 : List PatternKey := [⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 0,
    0, 0, 0]⟩]

theorem targetsMatch4 : canonicalTargetsOK (126 : ActiveMask 3) targetPart4 = true := by
  decide +kernel

/-- Slice 4 of the target serialization, with a pattern for every listed key. -/
def certifiedPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart4, canonicalTargetsOK_sound (126 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch4⟩

/-- Slice 5 of the finite list of target pattern keys. -/
def targetPart5 : List PatternKey := [⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 5, #[0, 0,
    0, 0, 0]⟩]

theorem targetsMatch5 : canonicalTargetsOK (127 : ActiveMask 3) targetPart5 = true := by
  decide +kernel

/-- Slice 5 of the target serialization, with a pattern for every listed key. -/
def certifiedPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart5, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch5⟩

/-- Slice 6 of the finite list of target pattern keys. -/
def targetPart6 : List PatternKey := [⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 185, 0, 7, #[0, 0,
    0, 0, 0]⟩, ⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch6 : canonicalTargetsOK (185 : ActiveMask 3) targetPart6 = true := by
  decide +kernel

/-- Slice 6 of the target serialization, with a pattern for every listed key. -/
def certifiedPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart6, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch6⟩

/-- Slice 7 of the finite list of target pattern keys. -/
def targetPart7 : List PatternKey := [⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 5, #[0, 0,
    0, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 3,
    5, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch7 : canonicalTargetsOK (187 : ActiveMask 3) targetPart7 = true := by
  decide +kernel

/-- Slice 7 of the target serialization, with a pattern for every listed key. -/
def certifiedPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart7, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch7⟩

end EN.Certificate.ReplayGluingRows.Block001.Rows004From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows004From000


/-- Slice 8 of the finite list of target pattern keys. -/
def targetPart8 : List PatternKey := [⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 7, #[0, 0,
    0, 0, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch8 : canonicalTargetsOK (191 : ActiveMask 3) targetPart8 = true := by
  decide +kernel

/-- Slice 8 of the target serialization, with a pattern for every listed key. -/
def certifiedPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart8, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch8⟩

/-- Slice 9 of the finite list of target pattern keys. -/
def targetPart9 : List PatternKey := [⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 7, #[0, 0,
    0, 0, 0]⟩, ⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch9 : canonicalTargetsOK (207 : ActiveMask 3) targetPart9 = true := by
  decide +kernel

/-- Slice 9 of the target serialization, with a pattern for every listed key. -/
def certifiedPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart9, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch9⟩

/-- Slice 10 of the finite list of target pattern keys. -/
def targetPart10 : List PatternKey := [⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 220, 2, 4, #[0, 0,
    0, 0, 0]⟩]

theorem targetsMatch10 : canonicalTargetsOK (220 : ActiveMask 3) targetPart10 = true := by
  decide +kernel

/-- Slice 10 of the target serialization, with a pattern for every listed key. -/
def certifiedPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart10, canonicalTargetsOK_sound (220 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch10⟩

/-- Slice 11 of the finite list of target pattern keys. -/
def targetPart11 : List PatternKey := [⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 7, #[0, 0,
    0, 0, 0]⟩, ⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2,
    6, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch11 : canonicalTargetsOK (221 : ActiveMask 3) targetPart11 = true := by
  decide +kernel

/-- Slice 11 of the target serialization, with a pattern for every listed key. -/
def certifiedPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart11, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch11⟩

/-- Slice 12 of the finite list of target pattern keys. -/
def targetPart12 : List PatternKey := [⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[0, 0,
    0, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2,
    3, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 6, 7, #[0, 0, 0,
    0, 0]⟩]

theorem targetsMatch12 : canonicalTargetsOK (223 : ActiveMask 3) targetPart12 = true := by
  decide +kernel

/-- Slice 12 of the target serialization, with a pattern for every listed key. -/
def certifiedPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart12, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch12⟩

/-- Slice 13 of the finite list of target pattern keys. -/
def targetPart13 : List PatternKey := [⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 4, #[0, 0,
    0, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1,
    7, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch13 : canonicalTargetsOK (254 : ActiveMask 3) targetPart13 = true := by
  decide +kernel

/-- Slice 13 of the target serialization, with a pattern for every listed key. -/
def certifiedPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart13, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch13⟩

/-- Slice 14 of the finite list of target pattern keys. -/
def targetPart14 : List PatternKey := [⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 0, 7, #[0, 0,
    0, 0, 0]⟩, ⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1,
    5, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch14 : canonicalTargetsOK (255 : ActiveMask 3) targetPart14 = true := by
  decide +kernel

/-- Slice 14 of the target serialization, with a pattern for every listed key. -/
def certifiedPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart14, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch14⟩

/-- Slice 15 of the finite list of target pattern keys. -/
def targetPart15 : List PatternKey := [⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 2, #[0, 0,
    0, 0, 0]⟩, ⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 5,
    6, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch15 : canonicalTargetsOK (495 : ActiveMask 3) targetPart15 = true := by
  decide +kernel

/-- Slice 15 of the target serialization, with a pattern for every listed key. -/
def certifiedPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart15, canonicalTargetsOK_sound (495 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch15⟩

end EN.Certificate.ReplayGluingRows.Block001.Rows004From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows004From000


/-- Slice 16 of the finite list of target pattern keys. -/
def targetPart16 : List PatternKey := [⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 2, #[0, 0,
    0, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2,
    5, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩]

theorem targetsMatch16 : canonicalTargetsOK (511 : ActiveMask 3) targetPart16 = true := by
  decide +kernel

/-- Slice 16 of the target serialization, with a pattern for every listed key. -/
def certifiedPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart16, canonicalTargetsOK_sound (511 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch16⟩

/-- Slice 17 of the finite list of target pattern keys. -/
def targetPart17 : List PatternKey := [⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 1023, 0, 7, #[0,
    0, 0, 0, 0]⟩]

theorem targetsMatch17 : canonicalTargetsOK (1023 : ActiveMask 3) targetPart17 = true := by
  decide +kernel

/-- Slice 17 of the target serialization, with a pattern for every listed key. -/
def certifiedPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart17, canonicalTargetsOK_sound (1023 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch17⟩

end EN.Certificate.ReplayGluingRows.Block001.Rows004From000
end
end

/- EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Targets -/
section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows004From000

/-- The target keys grouped into the checked enumeration slices. -/
def targetParts :
    List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} := [certifiedPart0,
      certifiedPart1, certifiedPart2, certifiedPart3, certifiedPart4, certifiedPart5,
      certifiedPart6, certifiedPart7, certifiedPart8, certifiedPart9, certifiedPart10,
      certifiedPart11, certifiedPart12, certifiedPart13, certifiedPart14, certifiedPart15,
      certifiedPart16, certifiedPart17]

/-- The canonical keys against which the rows are compared. -/
def targets : Array PatternKey := #[
  ⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩
]

theorem targetsMatch : targets.toList = targetParts.flatMap Subtype.val := by
  decide +kernel

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  have hmem := List.mem_flatMap.mp (targetsMatch ▸ hk)
  obtain ⟨part, _, hpart⟩ := hmem
  exact part.property k hpart

end EN.Certificate.ReplayGluingRows.Block001.Rows004From000
end
end
end

/- ENReplay.Batches.GluingBlock001.B0000 -/
section
/- ENReplay.Batches.GluingBlock001.B0000 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows000From000



/-- The pattern keys and flag relabelings for row 000 starting at column 000. -/
def Row000From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([⟨3, 3, 0, 1, #[0, 0, 0]⟩, ⟨3, 7, 0, 1, #[0, 0, 0]⟩], [(0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (6, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩], [(3, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (9, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 7, 0, 1, #[0, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[0, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, ⟨4,
    31, 0, 1, #[0, 0, 0, 0]⟩], [(12, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (21, ⟨#[0, 1, 2, 3], #[0,
    1, 2, 3]⟩), (24, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (40, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨3, 3, 0, 1, #[0, 0, 1]⟩, ⟨3, 7, 0, 1, #[0, 0, 1]⟩], [(1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (7, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 13, 0, 2, #[0, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 0, 0, 0]⟩, ⟨4, 30, 1, 2, #[0, 0, 0, 0]⟩, ⟨
    4, 31, 1, 3, #[0, 0, 0, 0]⟩], [(15, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (28, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (35, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (47, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩)]),
  ([⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩, ⟨
    4, 31, 1, 4, #[0, 0, 0, 0]⟩], [(18, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (31, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (38, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (50, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩)]),
  ([⟨4, 15, 0, 2, #[0, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, ⟨
    4, 63, 0, 1, #[0, 0, 0, 0]⟩], [(24, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (40, ⟨#[0, 2, 1, 3], #[
    0, 2, 1, 3]⟩), (44, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (53, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩, ⟨
    4, 63, 0, 5, #[0, 0, 0, 0]⟩], [(31, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (50, ⟨#[0, 2, 1, 3], #[
    0, 2, 1, 3]⟩), (50, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (56, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)])
]

/-- The block column at an offset from column 000 in row 000. -/
def Row000From000Column (j : Fin 8) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row000From000Check : ∀ j : Fin 8,
    0 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row000From000[j.val]?.getD ([], [])).2 (Row000From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row000From000OK (j : Fin 8) (hupper : 0 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 0).val] = some F ∧
      decodeFlag root block.flags[(Row000From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row000From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 0) (Row000From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row000From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block001.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows000From000



/-- The pattern keys and flag relabelings for row 001 starting at column 000. -/
def Row001From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([⟨3, 3, 0, 1, #[2, 0, 0]⟩, ⟨3, 7, 0, 1, #[2, 0, 0]⟩], [(5, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (11, ⟨
    #[0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4,
    31, 0, 1, #[1, 0, 0, 0]⟩], [(14, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (23, ⟨#[0, 1, 2, 3], #[0,
    1, 2, 3]⟩), (27, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (43, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨3, 3, 0, 1, #[1, 0, 1]⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩], [(4, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (10, ⟨
    #[0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩, ⟨
    4, 31, 1, 3, #[0, 0, 1, 0]⟩], [(17, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (30, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (37, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (48, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩)]),
  ([⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, ⟨
    4, 31, 1, 4, #[0, 0, 0, 1]⟩], [(20, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (33, ⟨#[2, 1, 0, 3], #[
    2, 1, 0, 3]⟩), (39, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩), (51, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩)]),
  ([⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, ⟨
    4, 63, 0, 1, #[1, 0, 0, 0]⟩], [(27, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (43, ⟨#[0, 2, 1, 3], #[
    0, 2, 1, 3]⟩), (46, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩), (55, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]),
  ([⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨
    4, 63, 0, 5, #[0, 0, 0, 1]⟩], [(34, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (52, ⟨#[1, 3, 0, 2], #[
    2, 0, 3, 1]⟩), (52, ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩), (57, ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 001. -/
def Row001From000Column (j : Fin 8) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row001From000Check : ∀ j : Fin 8,
    1 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row001From000[j.val]?.getD ([], [])).2 (Row001From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row001From000OK (j : Fin 8) (hupper : 1 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 1).val] = some F ∧
      decodeFlag root block.flags[(Row001From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row001From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 1) (Row001From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row001From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block001.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows000From000



/-- The pattern keys and flag relabelings for row 002 starting at column 000. -/
def Row002From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([⟨5, 15, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 2, #[0, 0, 0,
    0, 0]⟩, ⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 1, #[0,
    0, 0, 0, 0]⟩, ⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 31, 2,
    3, #[0, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5,
    223, 0, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 3, #[0, 0, 0, 0,
    0]⟩, ⟨5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩], [(58, ⟨#[0, 1, 3,
    2, 4], #[0, 1, 3, 2, 4]⟩), (61, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (62, ⟨#[0, 1, 4, 3, 2
    ], #[0, 1, 4, 3, 2]⟩), (73, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (62, ⟨#[0, 3, 2, 1, 4],
    #[0, 3, 2, 1, 4]⟩), (73, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (93, ⟨#[0, 1, 3, 2, 4], #[0,
    1, 3, 2, 4]⟩), (99, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (63, ⟨#[0, 3, 1, 4, 2], #[0, 2,
    4, 1, 3]⟩), (94, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (77, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1,
    2, 3]⟩), (101, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (77, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4,
    1]⟩), (101, ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩), (104, ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]
    ⟩), (117, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩)]),
  ([⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, ⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, ⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, ⟨4,
    31, 0, 1, #[0, 1, 0, 0]⟩], [(13, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (22, ⟨#[0, 1, 3, 2], #[0,
    1, 3, 2]⟩), (26, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (42, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]),
  ([⟨5, 29, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 2, #[0, 0, 0,
    0, 0]⟩, ⟨5, 187, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 4, #[
    0, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 62,
    1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩,
    ⟨5, 254, 1, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 6, #[0, 0,
    0, 0, 0]⟩, ⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩], [(59, ⟨#[0,
    3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (65, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (69, ⟨#[0, 2,
    4, 3, 1], #[0, 4, 1, 3, 2]⟩), (85, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (66, ⟨#[0, 4, 2,
    1, 3], #[0, 3, 2, 4, 1]⟩), (75, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (95, ⟨#[0, 3, 4, 1, 2
    ], #[0, 3, 4, 1, 2]⟩), (102, ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩), (70, ⟨#[0, 4, 3, 2, 1],
    #[0, 4, 3, 2, 1]⟩), (96, ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩), (80, ⟨#[0, 2, 4, 3, 1], #[0,
    4, 1, 3, 2]⟩), (107, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (86, ⟨#[0, 4, 2, 1, 3], #[0, 3,
    2, 4, 1]⟩), (103, ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩), (108, ⟨#[0, 4, 3, 2, 1], #[0, 4, 3,
    2, 1]⟩), (118, ⟨#[1, 3, 4, 0, 2], #[3, 0, 4, 1, 2]⟩)]),
  ([⟨5, 29, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 5, #[0, 0, 0,
    0, 0]⟩, ⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[
    0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 62,
    3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩,
    ⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 6, #[0, 0,
    0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩], [(60, ⟨#[0,
    3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (67, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (71, ⟨#[0, 2,
    4, 3, 1], #[0, 4, 1, 3, 2]⟩), (87, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (68, ⟨#[0, 4, 2,
    1, 3], #[0, 3, 2, 4, 1]⟩), (79, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (97, ⟨#[0, 3, 4, 1, 2
    ], #[0, 3, 4, 1, 2]⟩), (105, ⟨#[1, 2, 4, 0, 3], #[3, 0, 1, 4, 2]⟩), (72, ⟨#[0, 4, 3, 2, 1],
    #[0, 4, 3, 2, 1]⟩), (98, ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩), (81, ⟨#[0, 2, 4, 3, 1], #[0,
    4, 1, 3, 2]⟩), (109, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (88, ⟨#[0, 4, 2, 1, 3], #[0, 3,
    2, 4, 1]⟩), (106, ⟨#[1, 4, 2, 0, 3], #[3, 0, 2, 4, 1]⟩), (110, ⟨#[1, 4, 3, 2, 0], #[4, 0, 3,
    2, 1]⟩), (119, ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩)]),
  ([⟨5, 31, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 2, #[0, 0, 0,
    0, 0]⟩, ⟨5, 191, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 127, 0, 1, #[
    0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 63,
    1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩,
    ⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 0, 3, #[0, 0,
    0, 0, 0]⟩, ⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩], [(62, ⟨#[0,
    3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (73, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (76, ⟨#[0, 2,
    4, 3, 1], #[0, 4, 1, 3, 2]⟩), (89, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (74, ⟨#[0, 4, 2,
    1, 3], #[0, 3, 2, 4, 1]⟩), (82, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (100, ⟨#[0, 3, 4, 1,
    2], #[0, 3, 4, 1, 2]⟩), (111, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (77, ⟨#[0, 4, 3, 2, 1],
    #[0, 4, 3, 2, 1]⟩), (101, ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩), (83, ⟨#[0, 2, 4, 3, 1], #[
    0, 4, 1, 3, 2]⟩), (113, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (90, ⟨#[0, 4, 2, 1, 3], #[0,
    3, 2, 4, 1]⟩), (112, ⟨#[0, 4, 2, 1, 3], #[0, 3, 2, 4, 1]⟩), (114, ⟨#[0, 4, 3, 2, 1], #[0, 4,
    3, 2, 1]⟩), (120, ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩)]),
  ([⟨5, 31, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 0,
    0, 0]⟩, ⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 5, #[
    0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 63,
    3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩,
    ⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0,
    0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩], [(64, ⟨#[0,
    3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩), (78, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (78, ⟨#[0, 2,
    4, 3, 1], #[0, 4, 1, 3, 2]⟩), (91, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (79, ⟨#[0, 4, 3,
    1, 2], #[0, 3, 4, 2, 1]⟩), (84, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (105, ⟨#[0, 3, 4, 1,
    2], #[0, 3, 4, 1, 2]⟩), (115, ⟨#[0, 2, 4, 1, 3], #[0, 3, 1, 4, 2]⟩), (79, ⟨#[0, 4, 3, 2, 1],
    #[0, 4, 3, 2, 1]⟩), (105, ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩), (84, ⟨#[0, 2, 4, 3, 1], #[
    0, 4, 1, 3, 2]⟩), (115, ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩), (92, ⟨#[0, 4, 3, 2, 1], #[0,
    4, 3, 2, 1]⟩), (116, ⟨#[1, 4, 3, 0, 2], #[3, 0, 4, 2, 1]⟩), (116, ⟨#[1, 4, 3, 2, 0], #[4, 0,
    3, 2, 1]⟩), (121, ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩)])
]

/-- The block column at an offset from column 000 in row 002. -/
def Row002From000Column (j : Fin 8) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row002From000Check : ∀ j : Fin 8,
    2 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row002From000[j.val]?.getD ([], [])).2 (Row002From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row002From000OK (j : Fin 8) (hupper : 2 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 2).val] = some F ∧
      decodeFlag root block.flags[(Row002From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row002From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 2) (Row002From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row002From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block001.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows000From000



/-- The pattern keys and flag relabelings for row 003 starting at column 000. -/
def Row003From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([⟨3, 3, 0, 1, #[0, 1, 1]⟩, ⟨3, 7, 0, 1, #[0, 1, 1]⟩], [(2, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (8, ⟨#[
    0, 1, 2], #[0, 1, 2]⟩)]),
  ([⟨4, 13, 0, 2, #[0, 0, 0, 1]⟩, ⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, ⟨
    4, 31, 1, 3, #[0, 1, 0, 0]⟩], [(16, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (29, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (36, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (49, ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩)]),
  ([⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, ⟨
    4, 31, 1, 4, #[0, 1, 0, 0]⟩], [(19, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (33, ⟨#[1, 2, 0, 3], #[
    2, 0, 1, 3]⟩), (39, ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩), (52, ⟨#[3, 1, 0, 2], #[2, 1, 3, 0]⟩)]),
  ([⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, ⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, ⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, ⟨
    4, 63, 0, 1, #[0, 0, 1, 0]⟩], [(25, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (41, ⟨#[0, 2, 1, 3], #[
    0, 2, 1, 3]⟩), (45, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩), (54, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩)]),
  ([⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, ⟨
    4, 63, 0, 5, #[0, 0, 0, 1]⟩], [(32, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (51, ⟨#[1, 3, 0, 2], #[
    2, 0, 3, 1]⟩), (51, ⟨#[1, 3, 2, 0], #[3, 0, 2, 1]⟩), (57, ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩)])
]

/-- The block column at an offset from column 000 in row 003. -/
def Row003From000Column (j : Fin 8) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row003From000Check : ∀ j : Fin 8,
    3 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row003From000[j.val]?.getD ([], [])).2 (Row003From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row003From000OK (j : Fin 8) (hupper : 3 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 3).val] = some F ∧
      decodeFlag root block.flags[(Row003From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row003From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 3) (Row003From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row003From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block001.Rows000From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows004From000



/-- The pattern keys and flag relabelings for row 004 starting at column 000. -/
def Row004From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨5, 58, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 4, #[0, 0, 0,
    0, 0]⟩, ⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 4, #[0,
    0, 0, 0, 0]⟩, ⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 220,
    2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 3, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩,
    ⟨5, 223, 2, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 7, #[0, 0,
    0, 0, 0]⟩, ⟨5, 254, 3, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 3, 6, #[0, 0, 0, 0, 0]⟩], [(0, ⟨#[2,
    0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (3, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (6, ⟨#[2, 0, 4,
    1, 3], #[1, 3, 0, 4, 2]⟩), (9, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (6, ⟨#[2, 1, 3, 0, 4],
    #[3, 1, 0, 2, 4]⟩), (9, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (12, ⟨#[2, 0, 3, 1, 4], #[1,
    3, 0, 2, 4]⟩), (14, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (31, ⟨#[0, 4, 1, 3, 2], #[0, 2,
    4, 3, 1]⟩), (39, ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩), (38, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3,
    0, 2]⟩), (48, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (38, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4
    ]⟩), (48, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (56, ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩),
    (65, ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩)]),
  ([⟨5, 58, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 5, #[0, 0, 0,
    0, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[0,
    0, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 220,
    2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩,
    ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 6, #[0, 0,
    0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩], [(1, ⟨#[2,
    0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (4, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (7, ⟨#[2, 0, 4,
    1, 3], #[1, 3, 0, 4, 2]⟩), (10, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (8, ⟨#[2, 1, 3, 0, 4
    ], #[3, 1, 0, 2, 4]⟩), (11, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (13, ⟨#[2, 0, 4, 1, 3],
    #[1, 3, 0, 4, 2]⟩), (15, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (32, ⟨#[3, 0, 4, 2, 1], #[1,
    4, 3, 0, 2]⟩), (37, ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩), (36, ⟨#[3, 0, 4, 2, 1], #[1, 4,
    3, 0, 2]⟩), (46, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (40, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1,
    0, 4]⟩), (47, ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩), (54, ⟨#[4, 1, 3, 0, 2], #[3, 1, 4, 2, 0
    ]⟩), (63, ⟨#[4, 1, 3, 0, 2], #[3, 1, 4, 2, 0]⟩)]),
  ([⟨5, 185, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 5, #[0, 0,
    0, 0, 0]⟩, ⟨5, 191, 0, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0,
    4, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 4, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 221, 2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 4, 6, #[0, 0, 0,
    0, 0]⟩, ⟨5, 255, 1, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 5,
    #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 5, #[0, 0, 0, 0, 0]⟩], [
    (16, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (20, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (21,
    ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (25, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (33, ⟨#[
    0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (43, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (52, ⟨#[2,
    0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (61, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (35, ⟨#[0, 3,
    2, 4, 1], #[0, 4, 2, 1, 3]⟩), (55, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩), (49, ⟨#[1, 2, 3,
    4, 0], #[4, 0, 1, 2, 3]⟩), (64, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩), (51, ⟨#[0, 4, 1, 2, 3
    ], #[0, 2, 3, 4, 1]⟩), (69, ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩), (71, ⟨#[1, 3, 2, 4, 0],
    #[4, 0, 2, 1, 3]⟩), (77, ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩)]),
  ([⟨5, 185, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 0,
    0, 0, 0]⟩, ⟨5, 191, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2,
    4, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 0,
    0, 0]⟩, ⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7,
    #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩], [
    (17, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (22, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (22,
    ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (26, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (37, ⟨#[
    0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (46, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩), (53, ⟨#[2,
    0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (62, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (37, ⟨#[0, 3,
    2, 4, 1], #[0, 4, 2, 1, 3]⟩), (53, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩), (46, ⟨#[2, 1, 4,
    3, 0], #[4, 1, 0, 3, 2]⟩), (62, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩), (57, ⟨#[0, 4, 1, 2, 3
    ], #[0, 2, 3, 4, 1]⟩), (70, ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩), (70, ⟨#[3, 2, 4, 1, 0],
    #[4, 3, 1, 0, 2]⟩), (75, ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩)])
]

/-- The block column at an offset from column 000 in row 004. -/
def Row004From000Column (j : Fin 8) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row004From000Check : ∀ j : Fin 8,
    4 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row004From000[j.val]?.getD ([], [])).2 (Row004From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row004From000OK (j : Fin 8) (hupper : 4 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 4).val] = some F ∧
      decodeFlag root block.flags[(Row004From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row004From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 4) (Row004From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row004From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block001.Rows004From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows004From000



/-- The pattern keys and flag relabelings for row 005 starting at column 000. -/
def Row005From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 59, 3, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 0,
    0, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[0,
    0, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 220,
    2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩,
    ⟨5, 223, 2, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0,
    0, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 5, #[0, 0, 0, 0, 0]⟩], [(2, ⟨#[2,
    0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (5, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (8, ⟨#[3, 0, 4,
    1, 2], #[1, 3, 4, 0, 2]⟩), (11, ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩), (8, ⟨#[3, 1, 2, 0, 4
    ], #[3, 1, 2, 0, 4]⟩), (11, ⟨#[3, 1, 2, 0, 4], #[3, 1, 2, 0, 4]⟩), (13, ⟨#[4, 0, 2, 1, 3],
    #[1, 3, 2, 4, 0]⟩), (15, ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩), (32, ⟨#[4, 1, 2, 0, 3], #[3,
    1, 2, 4, 0]⟩), (36, ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩), (37, ⟨#[2, 1, 4, 3, 0], #[4, 1,
    0, 3, 2]⟩), (46, ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩), (37, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0,
    1, 4]⟩), (46, ⟨#[4, 1, 2, 0, 3], #[3, 1, 2, 4, 0]⟩), (53, ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0
    ]⟩), (62, ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩)]),
  ([⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 0,
    0, 0, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0,
    7, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 6, 7, #[0, 0, 0,
    0, 0]⟩, ⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7,
    #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩], [
    (18, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (23, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (24,
    ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩), (27, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (34, ⟨#[
    0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (44, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (54, ⟨#[2,
    1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩), (63, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩), (40, ⟨#[0, 3,
    2, 4, 1], #[0, 4, 2, 1, 3]⟩), (57, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩), (50, ⟨#[1, 2, 3,
    4, 0], #[4, 0, 1, 2, 3]⟩), (66, ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩), (54, ⟨#[0, 4, 1, 2, 3
    ], #[0, 2, 3, 4, 1]⟩), (70, ⟨#[1, 3, 2, 0, 4], #[3, 0, 2, 1, 4]⟩), (72, ⟨#[1, 4, 2, 3, 0],
    #[4, 0, 2, 3, 1]⟩), (78, ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩)]),
  ([⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 0,
    0, 0, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 0, 0, 0]⟩, ⟨5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2,
    6, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 221, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 6, #[0, 0, 0,
    0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 254, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7,
    #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩], [
    (19, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (24, ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩), (24,
    ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩), (27, ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩), (40, ⟨#[
    1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (47, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩), (54, ⟨#[3,
    1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩), (63, ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩), (40, ⟨#[1, 2,
    3, 4, 0], #[4, 0, 1, 2, 3]⟩), (54, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩), (47, ⟨#[2, 1, 4,
    3, 0], #[4, 1, 0, 3, 2]⟩), (63, ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩), (57, ⟨#[1, 4, 0, 2, 3
    ], #[2, 0, 3, 4, 1]⟩), (70, ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩), (70, ⟨#[4, 2, 3, 1, 0],
    #[4, 3, 1, 2, 0]⟩), (75, ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 005. -/
def Row005From000Column (j : Fin 8) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row005From000Check : ∀ j : Fin 8,
    5 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row005From000[j.val]?.getD ([], [])).2 (Row005From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row005From000OK (j : Fin 8) (hupper : 5 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 5).val] = some F ∧
      decodeFlag root block.flags[(Row005From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row005From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 5) (Row005From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row005From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block001.Rows004From000
end
end

/- ENReplay.Batches.GluingBlock001.B0001 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows004From000



/-- The pattern keys and flag relabelings for row 006 starting at column 000. -/
def Row006From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨5, 207, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[0, 0,
    0, 0, 0]⟩, ⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 0,
    1, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 1, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 223, 2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 3, #[0, 0, 0,
    0, 0]⟩, ⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 2,
    #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, ⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩], [
    (28, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (42,
    ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (58, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (42, ⟨#[
    0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (58, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (67, ⟨#[0,
    1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (73, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (45, ⟨#[0, 4,
    1, 3, 2], #[0, 2, 4, 3, 1]⟩), (68, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (60, ⟨#[0, 2, 3,
    4, 1], #[0, 4, 1, 2, 3]⟩), (74, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (60, ⟨#[0, 4, 1, 2, 3
    ], #[0, 2, 3, 4, 1]⟩), (74, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (76, ⟨#[0, 3, 1, 4, 2],
    #[0, 2, 4, 1, 3]⟩), (79, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩)]),
  ([⟨5, 207, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 0,
    0, 0, 0]⟩, ⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1,
    6, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 223, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 0, 0,
    0, 0]⟩, ⟨5, 511, 0, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 6,
    #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩], [
    (29, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (44, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (44,
    ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (59, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (47, ⟨#[
    0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (63, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (70, ⟨#[0,
    1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (75, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (47, ⟨#[0, 3,
    2, 4, 1], #[0, 4, 2, 1, 3]⟩), (70, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (63, ⟨#[0, 2, 3,
    4, 1], #[0, 4, 1, 2, 3]⟩), (75, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (66, ⟨#[0, 4, 1, 2, 3
    ], #[0, 2, 3, 4, 1]⟩), (78, ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩), (78, ⟨#[0, 3, 2, 4, 1],
    #[0, 4, 2, 1, 3]⟩), (80, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩)])
]

/-- The block column at an offset from column 000 in row 006. -/
def Row006From000Column (j : Fin 8) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row006From000Check : ∀ j : Fin 8,
    6 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row006From000[j.val]?.getD ([], [])).2 (Row006From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row006From000OK (j : Fin 8) (hupper : 6 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 6).val] = some F ∧
      decodeFlag root block.flags[(Row006From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row006From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 6) (Row006From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row006From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block001.Rows004From000
end

section
namespace EN.Certificate.ReplayGluingRows.Block001.Rows004From000



/-- The pattern keys and flag relabelings for row 007 starting at column 000. -/
def Row007From000 : Array (List PatternKey × List (ℕ × ReplayPermutation)) := #[
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 6, 7, #[0, 0,
    0, 0, 0]⟩, ⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 3,
    7, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨
    5, 223, 6, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 3, 7, #[0, 0, 0,
    0, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 255, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 6,
    #[0, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 6, #[0, 0, 0, 0, 0]⟩, ⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩], [
    (30, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (50, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (50,
    ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (66, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (50, ⟨#[
    0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (66, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (72, ⟨#[0,
    1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (78, ⟨#[2, 1, 4, 0, 3], #[3, 1, 0, 4, 2]⟩), (50, ⟨#[0, 4,
    1, 3, 2], #[0, 2, 4, 3, 1]⟩), (72, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (66, ⟨#[1, 2, 3,
    4, 0], #[4, 0, 1, 2, 3]⟩), (78, ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩), (66, ⟨#[1, 4, 0, 2, 3
    ], #[2, 0, 3, 4, 1]⟩), (78, ⟨#[2, 4, 1, 0, 3], #[3, 2, 0, 4, 1]⟩), (78, ⟨#[2, 4, 1, 3, 0],
    #[4, 2, 0, 3, 1]⟩), (80, ⟨#[4, 1, 0, 3, 2], #[2, 1, 4, 3, 0]⟩)])
]

/-- The block column at an offset from column 000 in row 007. -/
def Row007From000Column (j : Fin 8) : Fin block.flags.size :=
  ⟨j.val + 0, (Nat.add_lt_add_right j.isLt 0).trans_le (by decide)⟩

theorem Row007From000Check : ∀ j : Fin 8,
    7 ≤ j.val + 0 → preparedGluingCellOK block root targets (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _)
      (Row007From000[j.val]?.getD ([], [])).2 (Row007From000[j.val]?.getD ([], [])).1 = true := by
  decide +kernel

theorem Row007From000OK (j : Fin 8) (hupper : 7 ≤ j.val + 0) :
    ∃ F G, decodeFlag root block.flags[(blockIndex 7).val] = some F ∧
      decodeFlag root block.flags[(Row007From000Column j).val] = some G ∧
      RootedFlag.replayGluing F G = some (Row007From000[j.val]?.getD ([], [])).1 :=
  replayGluingCellOK_sound block root targets targetsValid _ _ _ _ ((preparedGluingCellOK_eq
    block root targets (blockIndex 7) (Row007From000Column j)
      (flagsPresent _) (flagsPresent _) _ _).symm.trans (Row007From000Check j hupper))

end EN.Certificate.ReplayGluingRows.Block001.Rows004From000
end
end
end

/- EN.Certificate.ReplayVerifiedBlock.Block001 -/
section
noncomputable section

namespace EN.Certificate.ReplayVerifiedBlock.Block001



/-- The root size and ordered flag specifications of this certificate block. -/
abbrev block := EN.Certificate.ReplaySquareRows.Block001.block
/-- The rooted type shared by the flags in this block. -/
abbrev root := EN.Certificate.ReplayGluingRows.Block001.root

instance : Nonempty (Fin root.size) := ⟨⟨0, by decide +kernel⟩⟩

/-- The serialized patterns and relabeling witnesses for the flag-pair cells. -/
def gluingRows : Array (Array (List PatternKey × List (ℕ × ReplayPermutation))) := #[
  EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Row000From000,
  EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Row001From000,
  EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Row002From000,
  EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Row003From000,
  EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Row004From000,
  EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Row005From000,
  EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Row006From000,
  EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Row007From000
]

/-- The canonical serialization keys for the specified pair of flags. -/
def keys (i j : Fin block.flags.size) : List PatternKey :=
  (((gluingRows[i.val]?.getD #[])[j.val]?.getD ([], [])).1)

theorem cellsOK (i j : Fin block.flags.size) (hupper : i ≤ j) :
    ∃ F G, decodeFlag root block.flags[i.val] = some F ∧
      decodeFlag root block.flags[j.val] = some G ∧
      RootedFlag.replayGluing F G = some (keys i j) := by
  fin_cases i
  · exact EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Row000From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Row001From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Row002From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block001.Rows000From000.Row003From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Row004From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Row005From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Row006From000OK j hupper
  · exact EN.Certificate.ReplayGluingRows.Block001.Rows004From000.Row007From000OK j hupper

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
    EN.Certificate.ReplaySquareRows.Block001.matrixQ (reflectUpperKeys keys)

theorem table_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate table (fun K => tK K H w D) :=
  replayBlock_nonneg_upper H w D block root flags _ keys
    EN.Certificate.ReplaySquareRows.Block001.matrixQ_eq
    (fun i j hij _ => keys_eq i j hij) weightsOK hD hmax hw

/-- The weighted canonical terms contributed by this block or block slice. -/
def terms : ReplayTerms := replayBlockTerms EN.Certificate.ReplaySquareRows.Block001.matrixQ
    (reflectUpperKeys keys)

/-- Read an in-bounds slice of the coefficient terms before accumulation. -/
def termSlice (start count : ℕ) (h : start + count ≤ block.flags.size) : ReplayTerms :=
  replayBlockTermsSlice EN.Certificate.ReplaySquareRows.Block001.matrixQ (reflectUpperKeys keys)
    start count h

theorem termSlice_full : termSlice 0 block.flags.size (by omega) = terms :=
  replayBlockTermsSlice_full _ _

theorem termSlice_append (start count rest : ℕ) (h : start + (count + rest) ≤ block.flags.size) :
    termSlice start (count + rest) h =
      termSlice start count (by omega) ++ termSlice (start + count) rest (by omega) :=
  replayBlockTermsSlice_append _ _ _ _ _ h

theorem terms_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)
    (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hw : w ≠ 0) :
    0 ≤ evaluate (replayTermsTable terms) (fun K => tK K H w D) := by
  rw [terms, evaluate_replayBlockTerms]
  exact table_nonneg H w D hD hmax hw


end EN.Certificate.ReplayVerifiedBlock.Block001
end
end
