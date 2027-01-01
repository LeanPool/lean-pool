/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 13. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block013.Targets00 -/
section
section
namespace EN.Certificate.ReplayGluingRows.Block013


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨2, 1, 0, 0, #[0, 1]⟩, ⟨2, 1, 0, 0, #[0, 2]⟩, ⟨2, 1, 0, 0,
    #[0, 3]⟩, ⟨2, 1, 0, 0, #[0, 4]⟩, ⟨2, 1, 0, 0, #[0, 5]⟩, ⟨2, 1, 0, 0, #[1, 1]⟩, ⟨2, 1, 0, 0,
    #[1, 2]⟩, ⟨2, 1, 0, 0, #[1, 3]⟩, ⟨2, 1, 0, 0, #[1, 4]⟩, ⟨2, 1, 0, 0, #[2, 2]⟩, ⟨2, 1, 0, 0,
    #[2, 3]⟩]

theorem targetsMatch0 : canonicalTargetsOK (1 : ActiveMask 0) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (1 : ActiveMask 0)
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 3, 0, 0, #[0, 1, 0]⟩, ⟨3, 3, 0, 0, #[0, 2, 0]⟩, ⟨3, 3,
    0, 0, #[0, 3, 0]⟩, ⟨3, 3, 0, 0, #[0, 4, 0]⟩, ⟨3, 3, 0, 0, #[1, 0, 0]⟩, ⟨3, 3, 0, 0, #[1, 1,
    0]⟩, ⟨3, 3, 0, 0, #[1, 2, 0]⟩, ⟨3, 3, 0, 0, #[1, 3, 0]⟩, ⟨3, 3, 0, 0, #[2, 0, 0]⟩, ⟨3, 3, 0,
    0, #[2, 1, 0]⟩, ⟨3, 3, 0, 0, #[2, 2, 0]⟩, ⟨3, 3, 0, 0, #[3, 0, 0]⟩, ⟨3, 3, 0, 0, #[3, 1, 0]
    ⟩, ⟨3, 3, 0, 0, #[4, 0, 0]⟩, ⟨3, 3, 0, 1, #[0, 0, 1]⟩, ⟨3, 3, 0, 1, #[0, 0, 2]⟩, ⟨3, 3, 0,
    1, #[0, 0, 3]⟩, ⟨3, 3, 0, 1, #[0, 0, 4]⟩, ⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 3, 0, 1, #[1, 0, 1]
    ⟩, ⟨3, 3, 0, 1, #[1, 0, 2]⟩, ⟨3, 3, 0, 1, #[1, 0, 3]⟩, ⟨3, 3, 0, 1, #[2, 0, 0]⟩, ⟨3, 3, 0,
    1, #[2, 0, 1]⟩, ⟨3, 3, 0, 1, #[2, 0, 2]⟩, ⟨3, 3, 0, 1, #[3, 0, 0]⟩, ⟨3, 3, 0, 1, #[3, 0, 1]
    ⟩, ⟨3, 3, 0, 1, #[4, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (3 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

/-- Slice 2 of the finite list of target pattern keys. -/
def targetPart2 : List PatternKey := [⟨3, 7, 0, 0, #[0, 1, 0]⟩, ⟨3, 7, 0, 0, #[0, 2, 0]⟩, ⟨3, 7,
    0, 0, #[0, 3, 0]⟩, ⟨3, 7, 0, 0, #[0, 4, 0]⟩, ⟨3, 7, 0, 0, #[1, 1, 0]⟩, ⟨3, 7, 0, 0, #[1, 2,
    0]⟩, ⟨3, 7, 0, 0, #[1, 3, 0]⟩, ⟨3, 7, 0, 0, #[2, 2, 0]⟩, ⟨3, 7, 0, 1, #[0, 0, 1]⟩, ⟨3, 7, 0,
    1, #[0, 0, 2]⟩, ⟨3, 7, 0, 1, #[0, 0, 3]⟩, ⟨3, 7, 0, 1, #[0, 0, 4]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]
    ⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩, ⟨3, 7, 0, 1, #[1, 0, 2]⟩, ⟨3, 7, 0, 1, #[1, 0, 3]⟩, ⟨3, 7, 0,
    1, #[2, 0, 0]⟩, ⟨3, 7, 0, 1, #[2, 0, 1]⟩, ⟨3, 7, 0, 1, #[2, 0, 2]⟩, ⟨3, 7, 0, 1, #[3, 0, 0]
    ⟩, ⟨3, 7, 0, 1, #[3, 0, 1]⟩, ⟨3, 7, 0, 1, #[4, 0, 0]⟩]

theorem targetsMatch2 : canonicalTargetsOK (7 : ActiveMask 1) targetPart2 = true := by
  decide +kernel

/-- Slice 2 of the target serialization, with a pattern for every listed key. -/
def certifiedPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart2, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch2⟩

/-- Slice 3 of the finite list of target pattern keys. -/
def targetPart3 : List PatternKey := [⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩,
    ⟨4, 7, 0, 0, #[0, 3, 0, 0]⟩, ⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩, ⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, ⟨4,
    7, 0, 0, #[1, 2, 0, 0]⟩, ⟨4, 7, 0, 0, #[2, 0, 0, 0]⟩, ⟨4, 7, 0, 0, #[2, 1, 0, 0]⟩, ⟨4, 7, 0,
    0, #[3, 0, 0, 0]⟩, ⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, ⟨4, 7, 0, 1, #[0, 0, 0, 2]⟩, ⟨4, 7, 0, 1, #[
    0, 0, 0, 3]⟩, ⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩, ⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, ⟨4, 7, 0, 1, #[0, 0,
    3, 0]⟩, ⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩, ⟨4, 7, 0, 1, #[1, 0, 0, 2]
    ⟩, ⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 7, 0, 1, #[1, 0, 2, 0]⟩, ⟨4, 7, 0, 1, #[2, 0, 0, 0]⟩, ⟨
    4, 7, 0, 1, #[2, 0, 0, 1]⟩, ⟨4, 7, 0, 1, #[2, 0, 1, 0]⟩, ⟨4, 7, 0, 1, #[3, 0, 0, 0]⟩]

theorem targetsMatch3 : canonicalTargetsOK (7 : ActiveMask 2) targetPart3 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size4.keys7_eq]
  decide +kernel

/-- Slice 3 of the target serialization, with a pattern for every listed key. -/
def certifiedPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart3, canonicalTargetsOK_sound (7 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch3⟩

/-- Slice 4 of the finite list of target pattern keys. -/
def targetPart4 : List PatternKey := [⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 13, 0, 0, #[0, 2, 0, 0]
    ⟩, ⟨4, 13, 0, 0, #[0, 3, 0, 0]⟩, ⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, ⟨4, 13, 0, 0, #[1, 2, 0, 0]⟩,
    ⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, ⟨4, 13, 0, 2, #[0, 2, 0, 0]⟩, ⟨4, 13, 0, 2, #[0, 3, 0, 0]⟩, ⟨
    4, 13, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 13, 0, 2, #[1, 1, 0, 0]⟩, ⟨4, 13, 0, 2, #[1, 2, 0, 0]⟩, ⟨4,
    13, 0, 2, #[2, 0, 0, 0]⟩, ⟨4, 13, 0, 2, #[2, 1, 0, 0]⟩, ⟨4, 13, 0, 2, #[3, 0, 0, 0]⟩, ⟨4,
    13, 2, 3, #[0, 1, 0, 0]⟩, ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, ⟨4, 13, 2, 3, #[0, 3, 0, 0]⟩, ⟨4,
    13, 2, 3, #[1, 1, 0, 0]⟩, ⟨4, 13, 2, 3, #[1, 2, 0, 0]⟩]

theorem targetsMatch4 : canonicalTargetsOK (13 : ActiveMask 2) targetPart4 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size4.keys13_eq]
  decide +kernel

/-- Slice 4 of the target serialization, with a pattern for every listed key. -/
def certifiedPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart4, canonicalTargetsOK_sound (13 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch4⟩

/-- Slice 5 of the finite list of target pattern keys. -/
def targetPart5 : List PatternKey := [⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 15, 0, 0, #[0, 2, 0, 0]
    ⟩, ⟨4, 15, 0, 0, #[0, 3, 0, 0]⟩, ⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩,
    ⟨4, 15, 0, 0, #[1, 2, 0, 0]⟩, ⟨4, 15, 0, 0, #[2, 0, 0, 0]⟩, ⟨4, 15, 0, 0, #[2, 1, 0, 0]⟩, ⟨
    4, 15, 0, 0, #[3, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, ⟨4, 15, 0, 1, #[0, 0, 0, 2]⟩, ⟨4,
    15, 0, 1, #[0, 0, 0, 3]⟩, ⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, ⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, ⟨4,
    15, 0, 1, #[0, 0, 3, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, ⟨4,
    15, 0, 1, #[1, 0, 0, 2]⟩, ⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 2, 0]⟩, ⟨4,
    15, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[2, 0, 0, 1]⟩, ⟨4, 15, 0, 1, #[2, 0, 1, 0]⟩, ⟨4,
    15, 0, 1, #[3, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, ⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, ⟨4,
    15, 0, 2, #[0, 0, 0, 3]⟩, ⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, ⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, ⟨4,
    15, 0, 2, #[0, 0, 3, 0]⟩, ⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, ⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, ⟨4,
    15, 0, 2, #[0, 3, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, ⟨4,
    15, 0, 2, #[1, 0, 0, 2]⟩, ⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 2, 0]⟩, ⟨4,
    15, 0, 2, #[1, 1, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 2, 0, 0]⟩, ⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, ⟨4,
    15, 0, 2, #[2, 0, 0, 1]⟩, ⟨4, 15, 0, 2, #[2, 0, 1, 0]⟩, ⟨4, 15, 0, 2, #[2, 1, 0, 0]⟩, ⟨4,
    15, 0, 2, #[3, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, ⟨4,
    15, 0, 3, #[0, 3, 0, 0]⟩, ⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, ⟨4,
    15, 0, 3, #[1, 2, 0, 0]⟩, ⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[2, 1, 0, 0]⟩, ⟨4,
    15, 0, 3, #[3, 0, 0, 0]⟩, ⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, ⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, ⟨4,
    15, 2, 2, #[0, 0, 0, 3]⟩, ⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, ⟨4,
    15, 2, 2, #[1, 0, 0, 2]⟩, ⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, ⟨4, 15, 2, 2, #[2, 0, 0, 1]⟩, ⟨4,
    15, 2, 2, #[3, 0, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, ⟨4,
    15, 2, 3, #[0, 0, 3, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, ⟨4,
    15, 2, 3, #[1, 0, 2, 0]⟩, ⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, ⟨4, 15, 2, 3, #[2, 0, 1, 0]⟩, ⟨4,
    15, 2, 3, #[3, 0, 0, 0]⟩]

theorem targetsMatch5 : canonicalTargetsOK (15 : ActiveMask 2) targetPart5 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size4.keys15_eq]
  decide +kernel

/-- Slice 5 of the target serialization, with a pattern for every listed key. -/
def certifiedPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart5, canonicalTargetsOK_sound (15 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch5⟩

/-- Slice 6 of the finite list of target pattern keys. -/
def targetPart6 : List PatternKey := [⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 1, #[0, 0, 2, 0]
    ⟩, ⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, ⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, ⟨4, 30, 1, 1, #[1, 0, 2, 0]⟩,
    ⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, ⟨4, 30, 1, 2, #[0, 0, 0, 2]⟩, ⟨4, 30, 1, 2, #[0, 0, 0, 3]⟩, ⟨
    4, 30, 1, 2, #[1, 0, 0, 0]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 2]⟩, ⟨4,
    30, 1, 2, #[2, 0, 0, 0]⟩, ⟨4, 30, 1, 2, #[2, 0, 0, 1]⟩, ⟨4, 30, 1, 2, #[3, 0, 0, 0]⟩, ⟨4,
    30, 1, 4, #[0, 0, 0, 1]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 3]⟩, ⟨4,
    30, 1, 4, #[0, 1, 1, 0]⟩, ⟨4, 30, 1, 4, #[0, 1, 2, 0]⟩]

theorem targetsMatch6 : canonicalTargetsOK (30 : ActiveMask 2) targetPart6 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size4.keys30_eq]
  decide +kernel

/-- Slice 6 of the target serialization, with a pattern for every listed key. -/
def certifiedPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart6, canonicalTargetsOK_sound (30 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch6⟩

/-- Slice 7 of the finite list of target pattern keys. -/
def targetPart7 : List PatternKey := [⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 31, 0, 0, #[0, 2, 0, 0]
    ⟩, ⟨4, 31, 0, 0, #[0, 3, 0, 0]⟩, ⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, ⟨4, 31, 0, 1, #[0, 0, 0, 2]⟩,
    ⟨4, 31, 0, 1, #[0, 0, 0, 3]⟩, ⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, ⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, ⟨
    4, 31, 0, 1, #[0, 0, 3, 0]⟩, ⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, ⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, ⟨4,
    31, 0, 1, #[0, 3, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, ⟨4,
    31, 0, 1, #[1, 0, 0, 2]⟩, ⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 2, 0]⟩, ⟨4,
    31, 0, 1, #[2, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[2, 0, 0, 1]⟩, ⟨4, 31, 0, 1, #[2, 0, 1, 0]⟩, ⟨4,
    31, 0, 1, #[3, 0, 0, 0]⟩, ⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, ⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, ⟨4,
    31, 1, 1, #[0, 0, 3, 0]⟩, ⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, ⟨4,
    31, 1, 1, #[1, 0, 2, 0]⟩, ⟨4, 31, 1, 1, #[2, 0, 0, 0]⟩, ⟨4, 31, 1, 1, #[2, 0, 1, 0]⟩, ⟨4,
    31, 1, 1, #[3, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 2, #[0, 0, 0, 2]⟩, ⟨4,
    31, 1, 2, #[0, 0, 0, 3]⟩, ⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, ⟨4,
    31, 1, 2, #[0, 3, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, ⟨4,
    31, 1, 2, #[1, 0, 0, 2]⟩, ⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[2, 0, 0, 1]⟩, ⟨4,
    31, 1, 2, #[3, 0, 0, 0]⟩, ⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, ⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, ⟨4,
    31, 1, 3, #[0, 0, 3, 0]⟩, ⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, ⟨4,
    31, 1, 3, #[0, 1, 2, 0]⟩, ⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, ⟨4, 31, 1, 3, #[0, 2, 1, 0]⟩, ⟨4,
    31, 1, 3, #[0, 3, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, ⟨4,
    31, 1, 4, #[0, 0, 0, 3]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, ⟨4,
    31, 1, 4, #[0, 1, 2, 0]⟩, ⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 2, 1, 0]⟩, ⟨4,
    31, 1, 4, #[0, 3, 0, 0]⟩]

theorem targetsMatch7 : canonicalTargetsOK (31 : ActiveMask 2) targetPart7 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_eq]
  decide +kernel

/-- Slice 7 of the target serialization, with a pattern for every listed key. -/
def certifiedPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart7, canonicalTargetsOK_sound (31 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch7⟩

end EN.Certificate.ReplayGluingRows.Block013
end

section
namespace EN.Certificate.ReplayGluingRows.Block013


/-- Slice 8 of the finite list of target pattern keys. -/
def targetPart8 : List PatternKey := [⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 63, 0, 0, #[0, 2, 0, 0]
    ⟩, ⟨4, 63, 0, 0, #[0, 3, 0, 0]⟩, ⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, ⟨4, 63, 0, 1, #[0, 0, 0, 2]⟩,
    ⟨4, 63, 0, 1, #[0, 0, 0, 3]⟩, ⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, ⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, ⟨
    4, 63, 0, 1, #[0, 0, 3, 0]⟩, ⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 63, 0, 1, #[2, 0, 0, 0]⟩, ⟨4,
    63, 0, 1, #[3, 0, 0, 0]⟩, ⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, ⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, ⟨4,
    63, 0, 5, #[0, 0, 0, 3]⟩]

theorem targetsMatch8 : canonicalTargetsOK (63 : ActiveMask 2) targetPart8 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size4.keys63_eq]
  decide +kernel

/-- Slice 8 of the target serialization, with a pattern for every listed key. -/
def certifiedPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart8, canonicalTargetsOK_sound (63 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch8⟩

/-- Slice 9 of the finite list of target pattern keys. -/
def targetPart9 : List PatternKey := [⟨5, 15, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 15, 0, 0, #[0, 2, 0,
    0, 0]⟩, ⟨5, 15, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 15, 0, 0, #[1, 1, 0, 0, 0]⟩, ⟨5, 15, 0, 0, #[2,
    0, 0, 0, 0]⟩, ⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 15, 0, 1, #[0, 0, 2, 0, 0]⟩, ⟨5, 15, 0,
    1, #[1, 0, 0, 0, 0]⟩, ⟨5, 15, 0, 1, #[1, 0, 0, 0, 1]⟩, ⟨5, 15, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5,
    15, 0, 1, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch9 : canonicalTargetsOK (15 : ActiveMask 3) targetPart9 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys15_eq]
  decide +kernel

/-- Slice 9 of the target serialization, with a pattern for every listed key. -/
def certifiedPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart9, canonicalTargetsOK_sound (15 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch9⟩

/-- Slice 10 of the finite list of target pattern keys. -/
def targetPart10 : List PatternKey := [⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 29, 0, 0, #[0, 2, 0,
    0, 0]⟩, ⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 0, 0, #[1, 1, 0, 0, 0]⟩, ⟨5, 29, 0, 0, #[2,
    0, 0, 0, 0]⟩, ⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 29, 0, 2, #[0, 2, 0, 0, 0]⟩, ⟨5, 29, 0,
    2, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 0, 2, #[1, 1, 0, 0, 0]⟩, ⟨5, 29, 0, 2, #[2, 0, 0, 0, 0]⟩, ⟨5,
    29, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 29, 0, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 29, 0, 4, #[1, 0, 0, 0, 0]
    ⟩, ⟨5, 29, 0, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 29, 0, 4, #[2, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 3, #[0, 1,
    0, 0, 0]⟩, ⟨5, 29, 2, 3, #[0, 2, 0, 0, 0]⟩, ⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 3,
    #[1, 1, 0, 0, 0]⟩, ⟨5, 29, 2, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 29,
    2, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 4, #[1, 1, 0, 0, 0]⟩, ⟨
    5, 29, 2, 4, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch10 : canonicalTargetsOK (29 : ActiveMask 3) targetPart10 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys29_eq]
  decide +kernel

/-- Slice 10 of the target serialization, with a pattern for every listed key. -/
def certifiedPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart10, canonicalTargetsOK_sound (29 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch10⟩

/-- Slice 11 of the finite list of target pattern keys. -/
def targetPart11 : List PatternKey := [⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 31, 0, 0, #[0, 2, 0,
    0, 0]⟩, ⟨5, 31, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 0, #[1, 1, 0, 0, 0]⟩, ⟨5, 31, 0, 0, #[2,
    0, 0, 0, 0]⟩, ⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 31, 0, 1, #[0, 0, 2, 0, 0]⟩, ⟨5, 31, 0,
    1, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 1, #[1, 0, 0, 0, 1]⟩, ⟨5, 31, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5,
    31, 0, 1, #[2, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 31, 0, 2, #[0, 0, 0, 2, 0]
    ⟩, ⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 2, #[1, 0, 0, 0, 1]⟩, ⟨5, 31, 0, 2, #[1, 0,
    0, 1, 0]⟩, ⟨5, 31, 0, 2, #[1, 0, 1, 0, 0]⟩, ⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, ⟨5, 31, 0, 2,
    #[2, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 31, 0, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 31,
    0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 31, 0, 4, #[2, 0, 0, 0, 0]⟩, ⟨
    5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 31, 2, 2, #[0, 0, 0, 2, 0]⟩, ⟨5, 31, 2, 2, #[1, 0, 0, 0,
    0]⟩, ⟨5, 31, 2, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 31, 2, 2, #[2, 0, 0, 0, 0]⟩, ⟨5, 31, 2, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 31, 2, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 31, 2, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 31, 2, 3,
    #[2, 0, 0, 0, 0]⟩, ⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩, ⟨5, 31,
    2, 4, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch11 : canonicalTargetsOK (31 : ActiveMask 3) targetPart11 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys31_eq]
  decide +kernel

/-- Slice 11 of the target serialization, with a pattern for every listed key. -/
def certifiedPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart11, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch11⟩

/-- Slice 12 of the finite list of target pattern keys. -/
def targetPart12 : List PatternKey := [⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 0, #[0, 2, 0,
    0, 0]⟩, ⟨5, 59, 0, 0, #[1, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[0,
    2, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[1, 1, 0, 0, 0]⟩, ⟨5, 59, 0,
    1, #[2, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[0, 2, 0, 0, 0]⟩, ⟨5,
    59, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[2, 0, 0, 0, 0]
    ⟩, ⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 3, #[0, 2, 0, 0, 0]⟩, ⟨5, 59, 1, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 59, 1, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 59, 1, 5,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 5, #[0, 2, 0, 0, 0]⟩, ⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 59,
    1, 5, #[1, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 5, #[2, 0, 0, 0, 0]⟩, ⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩, ⟨
    5, 59, 3, 5, #[0, 2, 0, 0, 0]⟩, ⟨5, 59, 3, 5, #[1, 1, 0, 0, 0]⟩]

theorem targetsMatch12 : canonicalTargetsOK (59 : ActiveMask 3) targetPart12 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys59_eq]
  decide +kernel

/-- Slice 12 of the target serialization, with a pattern for every listed key. -/
def certifiedPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart12, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch12⟩

/-- Slice 13 of the finite list of target pattern keys. -/
def targetPart13 : List PatternKey := [⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 1, #[0, 0, 2,
    0, 0]⟩, ⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 1, #[2,
    0, 0, 0, 0]⟩, ⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 62, 1, 2, #[0, 0, 0, 2, 0]⟩, ⟨5, 62, 1,
    2, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 62, 1, 2, #[2, 0, 0, 0, 0]⟩, ⟨5,
    62, 1, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 62, 1, 3, #[0, 0, 0, 2, 0]⟩, ⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]
    ⟩, ⟨5, 62, 1, 3, #[0, 0, 2, 0, 0]⟩, ⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 3, #[1, 0,
    0, 1, 0]⟩, ⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 4,
    #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 4, #[0, 0, 2, 0, 0]⟩, ⟨5, 62, 1, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 62,
    1, 4, #[1, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 4, #[2, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨
    5, 62, 1, 5, #[0, 0, 0, 2, 0]⟩, ⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 5, #[1, 0, 0, 1,
    0]⟩, ⟨5, 62, 1, 5, #[2, 0, 0, 0, 0]⟩, ⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 3, 4, #[1, 0,
    1, 0, 0]⟩, ⟨5, 62, 3, 4, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch13 : canonicalTargetsOK (62 : ActiveMask 3) targetPart13 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_eq]
  decide +kernel

/-- Slice 13 of the target serialization, with a pattern for every listed key. -/
def certifiedPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart13, canonicalTargetsOK_sound (62 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch13⟩

/-- Slice 14 of the finite list of target pattern keys. -/
def targetPart14 : List PatternKey := [⟨5, 63, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 0, #[2, 0, 0,
    0, 0]⟩, ⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 0, 1, #[0, 0, 2, 0, 0]⟩, ⟨5, 63, 0, 1, #[1,
    0, 0, 0, 0]⟩, ⟨5, 63, 0, 1, #[1, 0, 0, 0, 1]⟩, ⟨5, 63, 0, 1, #[1, 0, 0, 1, 0]⟩, ⟨5, 63, 0,
    1, #[1, 0, 1, 0, 0]⟩, ⟨5, 63, 0, 1, #[2, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5,
    63, 0, 3, #[0, 0, 0, 0, 2]⟩, ⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 3, #[1, 0, 0, 0, 1]
    ⟩, ⟨5, 63, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 4, #[2, 0,
    0, 0, 0]⟩, ⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, ⟨5, 63, 1, 1,
    #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 1, #[2, 0, 0, 0, 0]⟩, ⟨5, 63,
    1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 2, #[2, 0, 0, 0, 0]⟩, ⟨
    5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 3, #[1, 0, 0, 1,
    0]⟩, ⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 4, #[0, 0,
    1, 0, 0]⟩, ⟨5, 63, 1, 4, #[0, 0, 2, 0, 0]⟩, ⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 4,
    #[1, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 4, #[2, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 63,
    1, 5, #[1, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 5, #[2, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, ⟨
    5, 63, 3, 3, #[0, 0, 0, 0, 2]⟩, ⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 3, #[1, 0, 0, 0,
    1]⟩, ⟨5, 63, 3, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[2, 0,
    0, 0, 0]⟩, ⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 4, 5, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch14 : canonicalTargetsOK (63 : ActiveMask 3) targetPart14 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_eq]
  decide +kernel

/-- Slice 14 of the target serialization, with a pattern for every listed key. -/
def certifiedPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart14, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch14⟩

/-- Slice 15 of the finite list of target pattern keys. -/
def targetPart15 : List PatternKey := [⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 126, 1, 1, #[0, 0,
    2, 0, 0]⟩, ⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 126, 1,
    1, #[2, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨
    5, 126, 1, 2, #[2, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 126, 1, 4, #[0, 0, 2,
    0, 0]⟩, ⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 126, 1, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 126, 1, 4,
    #[0, 2, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 1, 1, 0, 0]⟩, ⟨5,
    126, 1, 5, #[0, 2, 0, 0, 0]⟩]

theorem targetsMatch15 : canonicalTargetsOK (126 : ActiveMask 3) targetPart15 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_eq]
  decide +kernel

/-- Slice 15 of the target serialization, with a pattern for every listed key. -/
def certifiedPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart15, canonicalTargetsOK_sound (126 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch15⟩

end EN.Certificate.ReplayGluingRows.Block013
end

section
namespace EN.Certificate.ReplayGluingRows.Block013


/-- Slice 16 of the finite list of target pattern keys. -/
def targetPart16 : List PatternKey := [⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 127, 0, 1, #[0, 0,
    2, 0, 0]⟩, ⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 0, 1, #[2, 0, 0, 0, 0]⟩, ⟨5, 127, 1,
    1, #[0, 0, 1, 0, 0]⟩, ⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, ⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, ⟨
    5, 127, 1, 1, #[2, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 2, #[2, 0, 0,
    0, 0]⟩, ⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 127, 1, 4, #[0, 0, 2, 0, 0]⟩, ⟨5, 127, 1, 4,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 127, 1, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5,
    127, 1, 5, #[0, 2, 0, 0, 0]⟩]

theorem targetsMatch16 : canonicalTargetsOK (127 : ActiveMask 3) targetPart16 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_eq]
  decide +kernel

/-- Slice 16 of the target serialization, with a pattern for every listed key. -/
def certifiedPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart16, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch16⟩

/-- Slice 17 of the finite list of target pattern keys. -/
def targetPart17 : List PatternKey := [⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 0, 0, #[0, 2,
    0, 0, 0]⟩, ⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 185, 0, 0, #[1, 1, 0, 0, 0]⟩, ⟨5, 185, 0,
    0, #[2, 0, 0, 0, 0]⟩, ⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 0, 3, #[0, 2, 0, 0, 0]⟩, ⟨
    5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 185, 0, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 185, 0, 3, #[2, 0, 0,
    0, 0]⟩, ⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 0, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 185, 0, 4,
    #[1, 0, 0, 0, 0]⟩, ⟨5, 185, 0, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 185, 0, 4, #[2, 0, 0, 0, 0]⟩, ⟨5,
    185, 3, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 3, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 185, 3, 4, #[1, 0, 0, 0,
    0]⟩, ⟨5, 185, 3, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 185, 3, 4, #[2, 0, 0, 0, 0]⟩, ⟨5, 185, 4, 5, #[0,
    1, 0, 0, 0]⟩, ⟨5, 185, 4, 5, #[0, 2, 0, 0, 0]⟩, ⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 185,
    4, 5, #[1, 1, 0, 0, 0]⟩, ⟨5, 185, 4, 5, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch17 : canonicalTargetsOK (185 : ActiveMask 3) targetPart17 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys185_eq]
  decide +kernel

/-- Slice 17 of the target serialization, with a pattern for every listed key. -/
def certifiedPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart17, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch17⟩

/-- Slice 18 of the finite list of target pattern keys. -/
def targetPart18 : List PatternKey := [⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 0, #[0, 2,
    0, 0, 0]⟩, ⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, ⟨5, 187, 0,
    0, #[2, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 1, #[0, 0, 2, 0, 0]⟩, ⟨
    5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 1, #[2, 0, 0,
    0, 0]⟩, ⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 3, #[0, 0, 2, 0, 0]⟩, ⟨5, 187, 0, 3,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 3, #[0, 2, 0, 0, 0]⟩, ⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5,
    187, 0, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 4, #[0, 1, 0, 0,
    0]⟩, ⟨5, 187, 0, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 4, #[1,
    1, 0, 0, 0]⟩, ⟨5, 187, 0, 4, #[2, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 187,
    0, 5, #[0, 2, 0, 0, 0]⟩, ⟨5, 187, 0, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 5, #[1, 1, 0, 0, 0]⟩,
    ⟨5, 187, 0, 5, #[2, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 0,
    2, 0, 0]⟩, ⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 7, #[1, 0, 1, 0, 0]⟩, ⟨5, 187, 0,
    7, #[2, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 3, 4, #[0, 0, 2, 0, 0]⟩, ⟨
    5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 4, #[2, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[1, 0, 0,
    0, 0]⟩, ⟨5, 187, 3, 5, #[1, 1, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[2, 0, 0, 0, 0]⟩, ⟨5, 187, 4, 5,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 4, 5, #[0, 2, 0, 0, 0]⟩, ⟨5, 187, 4, 5, #[1, 0, 0, 0, 0]⟩, ⟨5,
    187, 4, 5, #[1, 1, 0, 0, 0]⟩, ⟨5, 187, 4, 5, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch18 : canonicalTargetsOK (187 : ActiveMask 3) targetPart18 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_eq]
  decide +kernel

/-- Slice 18 of the target serialization, with a pattern for every listed key. -/
def certifiedPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart18, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch18⟩

/-- Slice 19 of the finite list of target pattern keys. -/
def targetPart19 : List PatternKey := [⟨5, 191, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 0, #[2, 0,
    0, 0, 0]⟩, ⟨5, 191, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 1, #[2, 0, 0, 0, 0]⟩, ⟨5, 191, 0,
    3, #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨
    5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 7, #[2, 0, 0,
    0, 0]⟩, ⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 3, 4, #[2, 0, 0, 0, 0]⟩, ⟨5, 191, 4, 5,
    #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 4, 5, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch19 : canonicalTargetsOK (191 : ActiveMask 3) targetPart19 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_eq]
  decide +kernel

/-- Slice 19 of the target serialization, with a pattern for every listed key. -/
def certifiedPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart19, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch19⟩

/-- Slice 20 of the finite list of target pattern keys. -/
def targetPart20 : List PatternKey := [⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 0, #[1, 1,
    0, 0, 0]⟩, ⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 0,
    1, #[1, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 207, 0, 1, #[2, 0, 0, 0, 0]⟩, ⟨
    5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 3, #[1, 0, 0,
    1, 0]⟩, ⟨5, 207, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 6,
    #[1, 1, 0, 0, 0]⟩, ⟨5, 207, 0, 6, #[2, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5,
    207, 0, 7, #[1, 0, 0, 1, 0]⟩, ⟨5, 207, 0, 7, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch20 : canonicalTargetsOK (207 : ActiveMask 3) targetPart20 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_eq]
  decide +kernel

/-- Slice 20 of the target serialization, with a pattern for every listed key. -/
def certifiedPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart20, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch20⟩

/-- Slice 21 of the finite list of target pattern keys. -/
def targetPart21 : List PatternKey := [⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 0, #[0, 2,
    0, 0, 0]⟩, ⟨5, 221, 0, 0, #[1, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 0,
    2, #[0, 0, 0, 2, 0]⟩, ⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[0, 2, 0, 0, 0]⟩, ⟨
    5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 221, 0, 2, #[1, 1, 0,
    0, 0]⟩, ⟨5, 221, 0, 2, #[2, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 0, 3,
    #[0, 0, 0, 2, 0]⟩, ⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[0, 2, 0, 0, 0]⟩, ⟨5,
    221, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 221, 0, 3, #[1, 1, 0, 0,
    0]⟩, ⟨5, 221, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 0, 7, #[0,
    0, 0, 2, 0]⟩, ⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 7, #[0, 1, 1, 0, 0]⟩, ⟨5, 221,
    0, 7, #[0, 2, 0, 0, 0]⟩, ⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 2, #[0, 0, 0, 2, 0]⟩,
    ⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 2, #[2, 0,
    0, 0, 0]⟩, ⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 3, #[0, 0, 0, 2, 0]⟩, ⟨5, 221, 2,
    3, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 3, #[0, 2, 0, 0, 0]⟩, ⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨
    5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 3, #[2, 0, 0,
    0, 0]⟩, ⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 221, 2, 4,
    #[1, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[0, 2, 0, 0, 0]⟩, ⟨5,
    221, 2, 6, #[1, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 2,
    0]⟩, ⟨5, 221, 2, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 7, #[1, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 7, #[2,
    0, 0, 0, 0]⟩]

theorem targetsMatch21 : canonicalTargetsOK (221 : ActiveMask 3) targetPart21 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_eq]
  decide +kernel

/-- Slice 21 of the target serialization, with a pattern for every listed key. -/
def certifiedPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart21, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch21⟩

/-- Slice 22 of the finite list of target pattern keys. -/
def targetPart22 : List PatternKey := [⟨5, 223, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 0, #[2, 0,
    0, 0, 0]⟩, ⟨5, 223, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 0,
    1, #[2, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 0, 0, 1, 0]⟩, ⟨
    5, 223, 0, 2, #[2, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 3, #[1, 0, 0,
    0, 1]⟩, ⟨5, 223, 0, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 4,
    #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 0, 2, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5,
    223, 0, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[2, 0, 0, 0,
    0]⟩, ⟨5, 223, 0, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 6, #[0, 0, 2, 0, 0]⟩, ⟨5, 223, 0, 6, #[0,
    1, 0, 0, 0]⟩, ⟨5, 223, 0, 6, #[0, 2, 0, 0, 0]⟩, ⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 223,
    0, 6, #[2, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 0, 2, 0, 0]⟩,
    ⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[1, 0,
    0, 0, 0]⟩, ⟨5, 223, 0, 7, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 7, #[2, 0, 0, 0, 0]⟩, ⟨5, 223, 2,
    2, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 2, #[2, 0, 0, 0, 0]⟩, ⟨
    5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 223, 2, 3, #[2, 0, 0,
    0, 0]⟩, ⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[2, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 7,
    #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 7, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 7, #[2, 0, 0, 0, 0]⟩, ⟨5,
    223, 4, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, ⟨5, 223, 4, 6, #[0, 0, 1, 0,
    0]⟩, ⟨5, 223, 4, 6, #[0, 0, 2, 0, 0]⟩, ⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 4, 6, #[0,
    2, 0, 0, 0]⟩, ⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 4, 6, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch22 : canonicalTargetsOK (223 : ActiveMask 3) targetPart22 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_eq]
  decide +kernel

/-- Slice 22 of the target serialization, with a pattern for every listed key. -/
def certifiedPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart22, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch22⟩

/-- Slice 23 of the finite list of target pattern keys. -/
def targetPart23 : List PatternKey := [⟨5, 254, 1, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 1, #[1, 0,
    1, 0, 0]⟩, ⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 254, 1,
    2, #[1, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨
    5, 254, 1, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 4, #[0, 1, 0,
    0, 0]⟩, ⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 254, 1, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 254, 1, 5,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 1, 1, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 2, 0, 0, 0]⟩, ⟨5,
    254, 1, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 1, 1, 0, 0]⟩, ⟨5, 254, 1, 6, #[0, 2, 0, 0,
    0]⟩, ⟨5, 254, 1, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 254, 1, 7, #[0, 1, 1, 0, 0]⟩, ⟨5, 254, 1, 7, #[0,
    2, 0, 0, 0]⟩, ⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩, ⟨5, 254,
    1, 7, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch23 : canonicalTargetsOK (254 : ActiveMask 3) targetPart23 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_eq]
  decide +kernel

/-- Slice 23 of the target serialization, with a pattern for every listed key. -/
def certifiedPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart23, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch23⟩

end EN.Certificate.ReplayGluingRows.Block013
end

section
namespace EN.Certificate.ReplayGluingRows.Block013


/-- Slice 24 of the finite list of target pattern keys. -/
def targetPart24 : List PatternKey := [⟨5, 255, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 0, 1, #[2, 0,
    0, 0, 0]⟩, ⟨5, 255, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 0, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 255, 0,
    7, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 0, 7, #[0, 2, 0, 0, 0]⟩, ⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, ⟨
    5, 255, 1, 1, #[2, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 2, #[2, 0, 0,
    0, 0]⟩, ⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 3, #[2, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 4,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩, ⟨5, 255, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5,
    255, 1, 5, #[0, 2, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 2, 0, 0,
    0]⟩, ⟨5, 255, 1, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 7, #[0, 2, 0, 0, 0]⟩, ⟨5, 255, 1, 7, #[1,
    0, 0, 0, 0]⟩, ⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩]

theorem targetsMatch24 : canonicalTargetsOK (255 : ActiveMask 3) targetPart24 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_eq]
  decide +kernel

/-- Slice 24 of the target serialization, with a pattern for every listed key. -/
def certifiedPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart24, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch24⟩

/-- Slice 25 of the finite list of target pattern keys. -/
def targetPart25 : List PatternKey := [⟨6, 31, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 31, 0, 0, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 31, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch25 : canonicalTargetsOK (31 : ActiveMask 4) targetPart25 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys31_eq]
  decide +kernel

/-- Slice 25 of the target serialization, with a pattern for every listed key. -/
def certifiedPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart25, canonicalTargetsOK_sound (31 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch25⟩

/-- Slice 26 of the finite list of target pattern keys. -/
def targetPart26 : List PatternKey := [⟨6, 61, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 61, 0, 0, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 61, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 61, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    61, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 61, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 61, 2, 3, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 61, 2, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch26 : canonicalTargetsOK (61 : ActiveMask 4) targetPart26 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys61_eq]
  decide +kernel

/-- Slice 26 of the target serialization, with a pattern for every listed key. -/
def certifiedPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart26, canonicalTargetsOK_sound (61 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch26⟩

/-- Slice 27 of the finite list of target pattern keys. -/
def targetPart27 : List PatternKey := [⟨6, 63, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 63, 0, 1, #[1, 0,
    0, 0, 0, 0]⟩, ⟨6, 63, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 63, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    63, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 63, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 63, 2, 3, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 63, 2, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch27 : canonicalTargetsOK (63 : ActiveMask 4) targetPart27 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys63_eq]
  decide +kernel

/-- Slice 27 of the target serialization, with a pattern for every listed key. -/
def certifiedPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart27, canonicalTargetsOK_sound (63 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch27⟩

/-- Slice 28 of the finite list of target pattern keys. -/
def targetPart28 : List PatternKey := [⟨6, 121, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 121, 0, 3, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 121, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 121, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 121, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 121, 3, 5, #[0, 1, 0, 0, 0, 0]⟩]

theorem targetsMatch28 : canonicalTargetsOK (121 : ActiveMask 4) targetPart28 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys121_eq]
  decide +kernel

/-- Slice 28 of the target serialization, with a pattern for every listed key. -/
def certifiedPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart28, canonicalTargetsOK_sound (121 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch28⟩

/-- Slice 29 of the finite list of target pattern keys. -/
def targetPart29 : List PatternKey := [⟨6, 123, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 0, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 123, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 123, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 3, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 123, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 123, 5, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch29 : canonicalTargetsOK (123 : ActiveMask 4) targetPart29 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys123_eq]
  decide +kernel

/-- Slice 29 of the target serialization, with a pattern for every listed key. -/
def certifiedPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart29, canonicalTargetsOK_sound (123 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch29⟩

/-- Slice 30 of the finite list of target pattern keys. -/
def targetPart30 : List PatternKey := [⟨6, 126, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 126, 1, 1, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 126, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 126, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 126, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 126, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 126, 1, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 126, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 126, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 126, 3, 5, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch30 : canonicalTargetsOK (126 : ActiveMask 4) targetPart30 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys126_eq]
  decide +kernel

/-- Slice 30 of the target serialization, with a pattern for every listed key. -/
def certifiedPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart30, canonicalTargetsOK_sound (126 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch30⟩

/-- Slice 31 of the finite list of target pattern keys. -/
def targetPart31 : List PatternKey := [⟨6, 127, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 0, 1, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 127, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 127, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 1, 3, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 127, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 127, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 127, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 3, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 127, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 5, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch31 : canonicalTargetsOK (127 : ActiveMask 4) targetPart31 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys127_eq]
  decide +kernel

/-- Slice 31 of the target serialization, with a pattern for every listed key. -/
def certifiedPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart31, canonicalTargetsOK_sound (127 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch31⟩

end EN.Certificate.ReplayGluingRows.Block013
end

section
namespace EN.Certificate.ReplayGluingRows.Block013


/-- Slice 32 of the finite list of target pattern keys. -/
def targetPart32 : List PatternKey := [⟨6, 254, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 254, 1, 1, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 254, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 254, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 254, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 254, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 254, 1, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 254, 1, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch32 : canonicalTargetsOK (254 : ActiveMask 4) targetPart32 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_eq]
  decide +kernel

/-- Slice 32 of the target serialization, with a pattern for every listed key. -/
def certifiedPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart32, canonicalTargetsOK_sound (254 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch32⟩

/-- Slice 33 of the finite list of target pattern keys. -/
def targetPart33 : List PatternKey := [⟨6, 255, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 1, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 255, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch33 : canonicalTargetsOK (255 : ActiveMask 4) targetPart33 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_eq]
  decide +kernel

/-- Slice 33 of the target serialization, with a pattern for every listed key. -/
def certifiedPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart33, canonicalTargetsOK_sound (255 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch33⟩

/-- Slice 34 of the finite list of target pattern keys. -/
def targetPart34 : List PatternKey := [⟨6, 633, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 633, 0, 0, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 633, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 633, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 633, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 633, 3, 4, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 633, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 633, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 633, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 633, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 633, 5, 6, #[1,
    0, 0, 0, 0, 0]⟩]

theorem targetsMatch34 : canonicalTargetsOK (633 : ActiveMask 4) targetPart34 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys633_eq]
  decide +kernel

/-- Slice 34 of the target serialization, with a pattern for every listed key. -/
def certifiedPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart34, canonicalTargetsOK_sound (633 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch34⟩

/-- Slice 35 of the finite list of target pattern keys. -/
def targetPart35 : List PatternKey := [⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 635, 0, 1, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 635, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 635, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 635, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 635, 3, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 635, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 635, 3, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 635, 5, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch35 : canonicalTargetsOK (635 : ActiveMask 4) targetPart35 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys635_eq]
  decide +kernel

/-- Slice 35 of the target serialization, with a pattern for every listed key. -/
def certifiedPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart35, canonicalTargetsOK_sound (635 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch35⟩

/-- Slice 36 of the finite list of target pattern keys. -/
def targetPart36 : List PatternKey := [⟨6, 639, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 639, 0, 1, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 639, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 639, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 639, 3, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 639, 5, 6, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch36 : canonicalTargetsOK (639 : ActiveMask 4) targetPart36 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys639_eq]
  decide +kernel

/-- Slice 36 of the target serialization, with a pattern for every listed key. -/
def certifiedPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart36, canonicalTargetsOK_sound (639 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch36⟩

/-- Slice 37 of the finite list of target pattern keys. -/
def targetPart37 : List PatternKey := [⟨6, 663, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 663, 0, 0, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 663, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 663, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 663, 0, 7, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 663, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 663, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 663, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 663, 4, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch37 : canonicalTargetsOK (663 : ActiveMask 4) targetPart37 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys663_eq]
  decide +kernel

/-- Slice 37 of the target serialization, with a pattern for every listed key. -/
def certifiedPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart37, canonicalTargetsOK_sound (663 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch37⟩

/-- Slice 38 of the finite list of target pattern keys. -/
def targetPart38 : List PatternKey := [⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 671, 0, 1, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 671, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 671, 4, 4, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 671, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 671, 4, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch38 : canonicalTargetsOK (671 : ActiveMask 4) targetPart38 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys671_eq]
  decide +kernel

/-- Slice 38 of the target serialization, with a pattern for every listed key. -/
def certifiedPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart38, canonicalTargetsOK_sound (671 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch38⟩

/-- Slice 39 of the finite list of target pattern keys. -/
def targetPart39 : List PatternKey := [⟨6, 693, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 693, 0, 2, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 693, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 693, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 693, 2, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 693, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem targetsMatch39 : canonicalTargetsOK (693 : ActiveMask 4) targetPart39 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys693_eq]
  decide +kernel

/-- Slice 39 of the target serialization, with a pattern for every listed key. -/
def certifiedPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart39, canonicalTargetsOK_sound (693 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch39⟩

end EN.Certificate.ReplayGluingRows.Block013
end

section
namespace EN.Certificate.ReplayGluingRows.Block013


/-- Slice 40 of the finite list of target pattern keys. -/
def targetPart40 : List PatternKey := [⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 0, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 695, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 5, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 1, 7, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 695, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 695, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 5, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch40 : canonicalTargetsOK (695 : ActiveMask 4) targetPart40 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_eq]
  decide +kernel

/-- Slice 40 of the target serialization, with a pattern for every listed key. -/
def certifiedPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart40, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch40⟩

/-- Slice 41 of the finite list of target pattern keys. -/
def targetPart41 : List PatternKey := [⟨6, 701, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 0, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 701, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 5, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 701, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 2, 2, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 701, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 701, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 2, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 701, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 701, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 701, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 4, 7, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 701, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 5, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch41 : canonicalTargetsOK (701 : ActiveMask 4) targetPart41 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys701_eq]
  decide +kernel

/-- Slice 41 of the target serialization, with a pattern for every listed key. -/
def certifiedPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart41, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch41⟩

/-- Slice 42 of the finite list of target pattern keys. -/
def targetPart42 : List PatternKey := [⟨6, 703, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 1, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 703, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 7, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 703, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 2, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 703, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 703, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 5, 7, #[1,
    0, 0, 0, 0, 0]⟩]

theorem targetsMatch42 : canonicalTargetsOK (703 : ActiveMask 4) targetPart42 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_eq]
  decide +kernel

/-- Slice 42 of the target serialization, with a pattern for every listed key. -/
def certifiedPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart42, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch42⟩

/-- Slice 43 of the finite list of target pattern keys. -/
def targetPart43 : List PatternKey := [⟨6, 761, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 761, 0, 3, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 761, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 761, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 761, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 761, 3, 5, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 761, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 761, 5, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem targetsMatch43 : canonicalTargetsOK (761 : ActiveMask 4) targetPart43 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys761_eq]
  decide +kernel

/-- Slice 43 of the target serialization, with a pattern for every listed key. -/
def certifiedPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart43, canonicalTargetsOK_sound (761 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch43⟩

/-- Slice 44 of the finite list of target pattern keys. -/
def targetPart44 : List PatternKey := [⟨6, 762, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 1, 1, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 762, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 762, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 1, 5, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 3, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 762, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 762, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 5, 9, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 762, 5, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch44 : canonicalTargetsOK (762 : ActiveMask 4) targetPart44 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_eq]
  decide +kernel

/-- Slice 44 of the target serialization, with a pattern for every listed key. -/
def certifiedPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart44, canonicalTargetsOK_sound (762 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch44⟩

/-- Slice 45 of the finite list of target pattern keys. -/
def targetPart45 : List PatternKey := [⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 0, 3, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 1, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 763, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 5, 9, #[1,
    0, 0, 0, 0, 0]⟩]

theorem targetsMatch45 : canonicalTargetsOK (763 : ActiveMask 4) targetPart45 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys763_eq]
  decide +kernel

/-- Slice 45 of the target serialization, with a pattern for every listed key. -/
def certifiedPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart45, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch45⟩

/-- Slice 46 of the finite list of target pattern keys. -/
def targetPart46 : List PatternKey := [⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 766, 1, 2, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 766, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 766, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 766, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 766, 1, 9, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 766, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 766, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 766, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 766, 5, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch46 : canonicalTargetsOK (766 : ActiveMask 4) targetPart46 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_eq]
  decide +kernel

/-- Slice 46 of the target serialization, with a pattern for every listed key. -/
def certifiedPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart46, canonicalTargetsOK_sound (766 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch46⟩

/-- Slice 47 of the finite list of target pattern keys. -/
def targetPart47 : List PatternKey := [⟨6, 767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 0, 3, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 767, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 767, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 3, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 5, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch47 : canonicalTargetsOK (767 : ActiveMask 4) targetPart47 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_eq]
  decide +kernel

/-- Slice 47 of the target serialization, with a pattern for every listed key. -/
def certifiedPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart47, canonicalTargetsOK_sound (767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch47⟩

end EN.Certificate.ReplayGluingRows.Block013
end
end
