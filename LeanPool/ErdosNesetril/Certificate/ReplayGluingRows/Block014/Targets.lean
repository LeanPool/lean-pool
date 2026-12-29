/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size4Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5

public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block014.Targets.InitialSlices

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 14. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block014


/-- Slice 16 of the finite list of target pattern keys. -/
def targetPart16 : List PatternKey := [⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 126, 1, 2, #[0, 1,
    0, 1, 0]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩]

theorem targetsMatch16 : canonicalTargetsOK (126 : ActiveMask 3) targetPart16 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_eq]
  decide +kernel

/-- Slice 16 of the target serialization, with a pattern for every listed key. -/
def certifiedPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart16, canonicalTargetsOK_sound (126 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch16⟩

/-- Slice 17 of the finite list of target pattern keys. -/
def targetPart17 : List PatternKey := [⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 127, 0, 1, #[1, 0,
    0, 0, 1]⟩, ⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 127, 1,
    5, #[0, 0, 0, 1, 0]⟩, ⟨5, 127, 1, 5, #[0, 1, 1, 0, 0]⟩]

theorem targetsMatch17 : canonicalTargetsOK (127 : ActiveMask 3) targetPart17 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_eq]
  decide +kernel

/-- Slice 17 of the target serialization, with a pattern for every listed key. -/
def certifiedPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart17, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch17⟩

/-- Slice 18 of the finite list of target pattern keys. -/
def targetPart18 : List PatternKey := [⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 0, 4, #[0, 1,
    0, 1, 0]⟩, ⟨5, 185, 0, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 0,
    7, #[0, 1, 0, 1, 0]⟩, ⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 3, 4, #[0, 1, 0, 1, 0]⟩, ⟨
    5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 3, 7, #[0, 1, 0,
    1, 0]⟩, ⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 185, 4, 5,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 4, 5, #[0, 1, 0, 1, 0]⟩, ⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, ⟨5,
    185, 4, 7, #[0, 1, 1, 0, 0]⟩]

theorem targetsMatch18 : canonicalTargetsOK (185 : ActiveMask 3) targetPart18 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys185_eq]
  decide +kernel

/-- Slice 18 of the target serialization, with a pattern for every listed key. -/
def certifiedPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart18, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch18⟩

/-- Slice 19 of the finite list of target pattern keys. -/
def targetPart19 : List PatternKey := [⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 0, #[0, 1,
    0, 1, 0]⟩, ⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 1, #[0, 0, 1, 1, 0]⟩, ⟨5, 187, 0,
    1, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨
    5, 187, 0, 3, #[0, 1, 0, 1, 0]⟩, ⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 3, #[1, 0, 1,
    0, 0]⟩, ⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 4,
    #[0, 1, 0, 1, 0]⟩, ⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 5, #[0, 1, 0, 1, 0]⟩, ⟨5,
    187, 0, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 0, 1, 1, 0]⟩, ⟨5, 187, 0, 7, #[0, 1, 0, 0,
    0]⟩, ⟨5, 187, 0, 7, #[0, 1, 0, 1, 0]⟩, ⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 7, #[1,
    1, 0, 0, 0]⟩, ⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 187,
    3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 3, 4, #[0, 0, 1, 1, 0]⟩, ⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩,
    ⟨5, 187, 3, 5, #[0, 0, 1, 1, 0]⟩, ⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[0, 1,
    0, 1, 0]⟩, ⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 3, 5, #[1, 0, 1, 0, 0]⟩, ⟨5, 187, 4,
    5, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 4, 5, #[0, 1, 0, 1, 0]⟩, ⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, ⟨
    5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, ⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 5, 7, #[0, 0, 1,
    1, 0]⟩]

theorem targetsMatch19 : canonicalTargetsOK (187 : ActiveMask 3) targetPart19 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_eq]
  decide +kernel

/-- Slice 19 of the target serialization, with a pattern for every listed key. -/
def certifiedPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart19, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch19⟩

/-- Slice 20 of the finite list of target pattern keys. -/
def targetPart20 : List PatternKey := [⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 191, 0, 0, #[1, 1,
    0, 0, 0]⟩, ⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 191, 0,
    1, #[1, 0, 0, 1, 0]⟩, ⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, ⟨
    5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 191, 0, 3, #[1, 1, 0,
    0, 0]⟩, ⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 191, 0, 7,
    #[0, 0, 0, 1, 0]⟩, ⟨5, 191, 0, 7, #[1, 0, 0, 1, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5,
    191, 3, 4, #[1, 0, 1, 0, 0]⟩, ⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 191, 4, 5, #[1, 1, 0, 0,
    0]⟩]

theorem targetsMatch20 : canonicalTargetsOK (191 : ActiveMask 3) targetPart20 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys191_eq]
  decide +kernel

/-- Slice 20 of the target serialization, with a pattern for every listed key. -/
def certifiedPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart20, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch20⟩

/-- Slice 21 of the finite list of target pattern keys. -/
def targetPart21 : List PatternKey := [⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 207, 0, 1, #[0, 0,
    0, 0, 1]⟩, ⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 207, 0,
    3, #[0, 0, 0, 1, 0]⟩, ⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩]

theorem targetsMatch21 : canonicalTargetsOK (207 : ActiveMask 3) targetPart21 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys207_eq]
  decide +kernel

/-- Slice 21 of the target serialization, with a pattern for every listed key. -/
def certifiedPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart21, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch21⟩

/-- Slice 22 of the finite list of target pattern keys. -/
def targetPart22 : List PatternKey := [⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 220, 2, 3, #[0, 0,
    0, 0, 1]⟩, ⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 220, 2,
    4, #[0, 0, 0, 1, 0]⟩]

theorem targetsMatch22 : canonicalTargetsOK (220 : ActiveMask 3) targetPart22 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys220_eq]
  decide +kernel

/-- Slice 22 of the target serialization, with a pattern for every listed key. -/
def certifiedPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart22, canonicalTargetsOK_sound (220 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch22⟩

/-- Slice 23 of the finite list of target pattern keys. -/
def targetPart23 : List PatternKey := [⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 0, #[0, 1,
    1, 0, 0]⟩, ⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[0, 1, 1, 0, 0]⟩, ⟨5, 221, 0,
    2, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[1, 0, 0, 0, 1]⟩, ⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩, ⟨
    5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩, ⟨5, 221, 0, 3, #[1, 0, 0,
    0, 0]⟩, ⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 221, 0, 7,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 7, #[0, 1, 0, 0, 1]⟩, ⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5,
    221, 2, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 4, #[0, 0, 0, 1,
    0]⟩, ⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 221, 2, 6, #[0,
    0, 1, 0, 0]⟩, ⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 6, #[1, 0, 0, 0, 1]⟩, ⟨5, 221,
    2, 6, #[1, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩,
    ⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 221, 3, 6, #[0, 1,
    0, 0, 0]⟩, ⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩, ⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 3,
    7, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 3, 7, #[0, 1, 0, 0, 1]⟩, ⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩, ⟨
    5, 221, 3, 7, #[1, 0, 0, 0, 1]⟩, ⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩]

theorem targetsMatch23 : canonicalTargetsOK (221 : ActiveMask 3) targetPart23 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_eq]
  decide +kernel

/-- Slice 23 of the target serialization, with a pattern for every listed key. -/
def certifiedPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart23, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch23⟩

end EN.Certificate.ReplayGluingRows.Block014

namespace EN.Certificate.ReplayGluingRows.Block014


/-- Slice 24 of the finite list of target pattern keys. -/
def targetPart24 : List PatternKey := [⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 0, #[1, 1,
    0, 0, 0]⟩, ⟨5, 223, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 0,
    1, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, ⟨
    5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 2, #[1, 1, 0,
    0, 0]⟩, ⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 0, 3,
    #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 3, #[1, 0, 1, 0, 0]⟩, ⟨5,
    223, 0, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 1, 0, 0,
    1]⟩, ⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 6, #[0,
    1, 0, 0, 1]⟩, ⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 223,
    0, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 1, 0, 0, 1]⟩,
    ⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 3, #[0, 0,
    0, 0, 1]⟩, ⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 1, 1, 0]⟩, ⟨5, 223, 2,
    4, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 4, #[1, 1, 0, 0, 0]⟩, ⟨
    5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 6, #[0, 0, 1, 1, 0]⟩, ⟨5, 223, 2, 7, #[0, 0, 0,
    1, 0]⟩, ⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 7, #[0, 0, 1, 1, 0]⟩, ⟨5, 223, 4, 6,
    #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩, ⟨5, 223, 4, 6, #[1, 1, 0, 0, 0]⟩, ⟨5,
    223, 6, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, ⟨5, 223, 6, 7, #[0, 0, 1, 0,
    0]⟩, ⟨5, 223, 6, 7, #[0, 0, 1, 1, 0]⟩]

theorem targetsMatch24 : canonicalTargetsOK (223 : ActiveMask 3) targetPart24 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_eq]
  decide +kernel

/-- Slice 24 of the target serialization, with a pattern for every listed key. -/
def certifiedPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart24, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch24⟩

/-- Slice 25 of the finite list of target pattern keys. -/
def targetPart25 : List PatternKey := [⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 1, #[0, 1,
    1, 0, 0]⟩, ⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 2, #[0, 1, 0, 1, 0]⟩, ⟨5, 254, 1,
    3, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 3, #[0, 1, 1, 0, 0]⟩, ⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨
    5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 5, #[0, 1, 0,
    1, 0]⟩, ⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 6, #[1, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 7,
    #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 7, #[0, 1, 1, 0, 0]⟩, ⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩]

theorem targetsMatch25 : canonicalTargetsOK (254 : ActiveMask 3) targetPart25 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_eq]
  decide +kernel

/-- Slice 25 of the target serialization, with a pattern for every listed key. -/
def certifiedPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart25, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch25⟩

/-- Slice 26 of the finite list of target pattern keys. -/
def targetPart26 : List PatternKey := [⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 0, 1, #[0, 0,
    1, 0, 0]⟩, ⟨5, 255, 0, 1, #[1, 0, 0, 1, 0]⟩, ⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 255, 0,
    3, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 0, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨
    5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩, ⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 1, #[1, 0, 1,
    0, 0]⟩, ⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 3,
    #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5,
    255, 1, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 5, #[0, 1, 1, 0,
    0]⟩, ⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 1, 1, 0, 0]⟩, ⟨5, 255, 1, 7, #[0,
    0, 1, 0, 0]⟩, ⟨5, 255, 1, 7, #[0, 1, 1, 0, 0]⟩, ⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩]

theorem targetsMatch26 : canonicalTargetsOK (255 : ActiveMask 3) targetPart26 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_eq]
  decide +kernel

/-- Slice 26 of the target serialization, with a pattern for every listed key. -/
def certifiedPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart26, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch26⟩

/-- Slice 27 of the finite list of target pattern keys. -/
def targetPart27 : List PatternKey := [⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩]

theorem targetsMatch27 : canonicalTargetsOK (31 : ActiveMask 4) targetPart27 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys31_eq]
  decide +kernel

/-- Slice 27 of the target serialization, with a pattern for every listed key. -/
def certifiedPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart27, canonicalTargetsOK_sound (31 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch27⟩

/-- Slice 28 of the finite list of target pattern keys. -/
def targetPart28 : List PatternKey := [⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 63, 0, 2, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 63, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 63, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    63, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 63, 2, 5, #[0, 0, 1,
    0, 0, 0]⟩]

theorem targetsMatch28 : canonicalTargetsOK (63 : ActiveMask 4) targetPart28 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys63_eq]
  decide +kernel

/-- Slice 28 of the target serialization, with a pattern for every listed key. -/
def certifiedPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart28, canonicalTargetsOK_sound (63 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch28⟩

/-- Slice 29 of the finite list of target pattern keys. -/
def targetPart29 : List PatternKey := [⟨6, 122, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 122, 3, 5, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 122, 3, 6, #[0, 0, 1, 0, 0, 0]⟩]

theorem targetsMatch29 : canonicalTargetsOK (122 : ActiveMask 4) targetPart29 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys122_eq]
  decide +kernel

/-- Slice 29 of the target serialization, with a pattern for every listed key. -/
def certifiedPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart29, canonicalTargetsOK_sound (122 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch29⟩

/-- Slice 30 of the finite list of target pattern keys. -/
def targetPart30 : List PatternKey := [⟨6, 127, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 127, 0, 1, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 127, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 127, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 127, 0, 5, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 127, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 127, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 127, 1, 3, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 127, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 127, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 127, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 127, 3, 4, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 127, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 127, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 127, 5, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem targetsMatch30 : canonicalTargetsOK (127 : ActiveMask 4) targetPart30 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys127_eq]
  decide +kernel

/-- Slice 30 of the target serialization, with a pattern for every listed key. -/
def certifiedPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart30, canonicalTargetsOK_sound (127 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch30⟩

/-- Slice 31 of the finite list of target pattern keys. -/
def targetPart31 : List PatternKey := [⟨6, 246, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 246, 1, 4, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 246, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 246, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 246, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch31 : canonicalTargetsOK (246 : ActiveMask 4) targetPart31 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys246_eq]
  decide +kernel

/-- Slice 31 of the target serialization, with a pattern for every listed key. -/
def certifiedPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart31, canonicalTargetsOK_sound (246 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch31⟩

end EN.Certificate.ReplayGluingRows.Block014

namespace EN.Certificate.ReplayGluingRows.Block014


/-- Slice 32 of the finite list of target pattern keys. -/
def targetPart32 : List PatternKey := [⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 254, 4, 5, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch32 : canonicalTargetsOK (254 : ActiveMask 4) targetPart32 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_eq]
  decide +kernel

/-- Slice 32 of the target serialization, with a pattern for every listed key. -/
def certifiedPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart32, canonicalTargetsOK_sound (254 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch32⟩

/-- Slice 33 of the finite list of target pattern keys. -/
def targetPart33 : List PatternKey := [⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 255, 1, 2, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 255, 1, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch33 : canonicalTargetsOK (255 : ActiveMask 4) targetPart33 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys255_eq]
  decide +kernel

/-- Slice 33 of the target serialization, with a pattern for every listed key. -/
def certifiedPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart33, canonicalTargetsOK_sound (255 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch33⟩

/-- Slice 34 of the finite list of target pattern keys. -/
def targetPart34 : List PatternKey := [⟨6, 639, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 639, 0, 1, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 639, 0, 9, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem targetsMatch34 : canonicalTargetsOK (639 : ActiveMask 4) targetPart34 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys639_eq]
  decide +kernel

/-- Slice 34 of the target serialization, with a pattern for every listed key. -/
def certifiedPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart34, canonicalTargetsOK_sound (639 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch34⟩

/-- Slice 35 of the finite list of target pattern keys. -/
def targetPart35 : List PatternKey := [⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 659, 0, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 659, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 659, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 659, 7, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch35 : canonicalTargetsOK (659 : ActiveMask 4) targetPart35 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys659_eq]
  decide +kernel

/-- Slice 35 of the target serialization, with a pattern for every listed key. -/
def certifiedPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart35, canonicalTargetsOK_sound (659 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch35⟩

/-- Slice 36 of the finite list of target pattern keys. -/
def targetPart36 : List PatternKey := [⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 671, 0, 1, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 671, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 671, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 671, 0, 4, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem targetsMatch36 : canonicalTargetsOK (671 : ActiveMask 4) targetPart36 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys671_eq]
  decide +kernel

/-- Slice 36 of the target serialization, with a pattern for every listed key. -/
def certifiedPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart36, canonicalTargetsOK_sound (671 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch36⟩

/-- Slice 37 of the finite list of target pattern keys. -/
def targetPart37 : List PatternKey := [⟨6, 691, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 691, 0, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 691, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 691, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 691, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 691, 4, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem targetsMatch37 : canonicalTargetsOK (691 : ActiveMask 4) targetPart37 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys691_eq]
  decide +kernel

/-- Slice 37 of the target serialization, with a pattern for every listed key. -/
def certifiedPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart37, canonicalTargetsOK_sound (691 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch37⟩

/-- Slice 38 of the finite list of target pattern keys. -/
def targetPart38 : List PatternKey := [⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 693, 0, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 693, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 693, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 693, 4, 7, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 693, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 693, 4, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch38 : canonicalTargetsOK (693 : ActiveMask 4) targetPart38 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys693_eq]
  decide +kernel

/-- Slice 38 of the target serialization, with a pattern for every listed key. -/
def certifiedPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart38, canonicalTargetsOK_sound (693 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch38⟩

/-- Slice 39 of the finite list of target pattern keys. -/
def targetPart39 : List PatternKey := [⟨6, 694, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 1, 2, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 694, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 2, 5, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 694, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 694, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 7, 9, #[0,
    0, 1, 0, 0, 0]⟩]

theorem targetsMatch39 : canonicalTargetsOK (694 : ActiveMask 4) targetPart39 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys694_eq]
  decide +kernel

/-- Slice 39 of the target serialization, with a pattern for every listed key. -/
def certifiedPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart39, canonicalTargetsOK_sound (694 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch39⟩

end EN.Certificate.ReplayGluingRows.Block014

namespace EN.Certificate.ReplayGluingRows.Block014


/-- Slice 40 of the finite list of target pattern keys. -/
def targetPart40 : List PatternKey := [⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 7, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 695, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 5, 7, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 695, 7, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem targetsMatch40 : canonicalTargetsOK (695 : ActiveMask 4) targetPart40 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys695_eq]
  decide +kernel

/-- Slice 40 of the target serialization, with a pattern for every listed key. -/
def certifiedPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart40, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch40⟩

/-- Slice 41 of the finite list of target pattern keys. -/
def targetPart41 : List PatternKey := [⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 700, 2, 3, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 700, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 700, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 700, 2, 7, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 700, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨
    6, 700, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 7, 9, #[1,
    0, 0, 0, 0, 0]⟩]

theorem targetsMatch41 : canonicalTargetsOK (700 : ActiveMask 4) targetPart41 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys700_eq]
  decide +kernel

/-- Slice 41 of the target serialization, with a pattern for every listed key. -/
def certifiedPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart41, canonicalTargetsOK_sound (700 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch41⟩

/-- Slice 42 of the finite list of target pattern keys. -/
def targetPart42 : List PatternKey := [⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 1, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 0, 2, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 703, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 4, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 0, 9, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨
    6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 2, 4, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 703, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 703, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 703, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 703, 5, 7, #[0,
    1, 0, 0, 0, 0]⟩]

theorem targetsMatch42 : canonicalTargetsOK (703 : ActiveMask 4) targetPart42 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys703_eq]
  decide +kernel

/-- Slice 42 of the target serialization, with a pattern for every listed key. -/
def certifiedPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart42, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch42⟩

/-- Slice 43 of the finite list of target pattern keys. -/
def targetPart43 : List PatternKey := [⟨6, 758, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 758, 1, 2, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 758, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 758, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 758, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 758, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 758, 1, 7, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 758, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 758, 4, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch43 : canonicalTargetsOK (758 : ActiveMask 4) targetPart43 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys758_eq]
  decide +kernel

/-- Slice 43 of the target serialization, with a pattern for every listed key. -/
def certifiedPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart43, canonicalTargetsOK_sound (758 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch43⟩

/-- Slice 44 of the finite list of target pattern keys. -/
def targetPart44 : List PatternKey := [⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 762, 1, 3, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 762, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 762, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 1, 7, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 762, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 762, 3, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨
    6, 762, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 762, 4, 6, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 762, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 762, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 4, 9, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 762, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 762, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 7, 9, #[1,
    0, 0, 0, 0, 0]⟩]

theorem targetsMatch44 : canonicalTargetsOK (762 : ActiveMask 4) targetPart44 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_eq]
  decide +kernel

/-- Slice 44 of the target serialization, with a pattern for every listed key. -/
def certifiedPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart44, canonicalTargetsOK_sound (762 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch44⟩

/-- Slice 45 of the finite list of target pattern keys. -/
def targetPart45 : List PatternKey := [⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 766, 1, 6, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 766, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 766, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 766, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 766, 4, 7, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 766, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 766, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 766, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 766, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 766, 5, 9, #[0,
    0, 1, 0, 0, 0]⟩]

theorem targetsMatch45 : canonicalTargetsOK (766 : ActiveMask 4) targetPart45 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_eq]
  decide +kernel

/-- Slice 45 of the target serialization, with a pattern for every listed key. -/
def certifiedPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart45, canonicalTargetsOK_sound (766 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch45⟩

/-- Slice 46 of the finite list of target pattern keys. -/
def targetPart46 : List PatternKey := [⟨6, 767, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 767, 0, 1, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 767, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 767, 1, 3, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 767, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 767, 1, 9, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 767, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 767, 5, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem targetsMatch46 : canonicalTargetsOK (767 : ActiveMask 4) targetPart46 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_eq]
  decide +kernel

/-- Slice 46 of the target serialization, with a pattern for every listed key. -/
def certifiedPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart46, canonicalTargetsOK_sound (767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch46⟩

/-- Slice 47 of the finite list of target pattern keys. -/
def targetPart47 : List PatternKey := [⟨6, 927, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 927, 0, 1, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 927, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 927, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 927, 0, 7, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 927, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 927, 1, 3, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨
    6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 927, 3, 4, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 927, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 927, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 927, 7, 8, #[0,
    1, 0, 0, 0, 0]⟩]

theorem targetsMatch47 : canonicalTargetsOK (927 : ActiveMask 4) targetPart47 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys927_eq]
  decide +kernel

/-- Slice 47 of the target serialization, with a pattern for every listed key. -/
def certifiedPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart47, canonicalTargetsOK_sound (927 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch47⟩

end EN.Certificate.ReplayGluingRows.Block014

namespace EN.Certificate.ReplayGluingRows.Block014

/-- The target keys grouped into the checked enumeration slices. -/
def targetParts :
    List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} := [certifiedPart0,
      certifiedPart1, certifiedPart2, certifiedPart3, certifiedPart4, certifiedPart5,
      certifiedPart6, certifiedPart7, certifiedPart8, certifiedPart9, certifiedPart10,
      certifiedPart11, certifiedPart12, certifiedPart13, certifiedPart14, certifiedPart15,
      certifiedPart16, certifiedPart17, certifiedPart18, certifiedPart19, certifiedPart20,
      certifiedPart21, certifiedPart22, certifiedPart23, certifiedPart24, certifiedPart25,
      certifiedPart26, certifiedPart27, certifiedPart28, certifiedPart29, certifiedPart30,
      certifiedPart31, certifiedPart32, certifiedPart33, certifiedPart34, certifiedPart35,
      certifiedPart36, certifiedPart37, certifiedPart38, certifiedPart39, certifiedPart40,
      certifiedPart41, certifiedPart42, certifiedPart43, certifiedPart44, certifiedPart45,
      certifiedPart46, certifiedPart47, certifiedPart48, certifiedPart49, certifiedPart50,
      certifiedPart51, certifiedPart52, certifiedPart53, certifiedPart54, certifiedPart55,
      certifiedPart56, certifiedPart57, certifiedPart58, certifiedPart59, certifiedPart60,
      certifiedPart61, certifiedPart62, certifiedPart63, certifiedPart64, certifiedPart65,
      certifiedPart66, certifiedPart67, certifiedPart68, certifiedPart69, certifiedPart70,
      certifiedPart71, certifiedPart72, certifiedPart73, certifiedPart74]

/-- Consecutive entries of targets, part 0. -/
def targetsChunk0 : List PatternKey := [
  ⟨2, 1, 0, 0, #[0, 1]⟩,
  ⟨2, 1, 0, 0, #[0, 2]⟩,
  ⟨2, 1, 0, 0, #[0, 3]⟩,
  ⟨2, 1, 0, 0, #[1, 1]⟩,
  ⟨2, 1, 0, 0, #[1, 2]⟩,
  ⟨3, 3, 0, 0, #[0, 1, 0]⟩,
  ⟨3, 3, 0, 0, #[0, 2, 0]⟩,
  ⟨3, 3, 0, 0, #[1, 0, 0]⟩,
  ⟨3, 3, 0, 0, #[1, 0, 1]⟩,
  ⟨3, 3, 0, 0, #[1, 1, 0]⟩,
  ⟨3, 3, 0, 0, #[1, 1, 1]⟩,
  ⟨3, 3, 0, 0, #[2, 0, 0]⟩,
  ⟨3, 3, 0, 0, #[2, 0, 1]⟩,
  ⟨3, 3, 0, 1, #[0, 0, 1]⟩,
  ⟨3, 3, 0, 1, #[0, 0, 2]⟩,
  ⟨3, 3, 0, 1, #[1, 0, 0]⟩,
  ⟨3, 3, 0, 1, #[1, 0, 1]⟩,
  ⟨3, 3, 0, 1, #[1, 1, 1]⟩,
  ⟨3, 3, 0, 1, #[2, 0, 0]⟩,
  ⟨3, 3, 0, 1, #[2, 0, 1]⟩,
  ⟨3, 7, 0, 0, #[0, 1, 0]⟩,
  ⟨3, 7, 0, 0, #[0, 2, 0]⟩,
  ⟨3, 7, 0, 0, #[1, 1, 0]⟩,
  ⟨3, 7, 0, 0, #[1, 2, 0]⟩,
  ⟨3, 7, 0, 1, #[0, 0, 1]⟩,
  ⟨3, 7, 0, 1, #[0, 0, 2]⟩,
  ⟨3, 7, 0, 1, #[1, 0, 0]⟩,
  ⟨3, 7, 0, 1, #[1, 0, 1]⟩,
  ⟨3, 7, 0, 1, #[1, 0, 2]⟩,
  ⟨3, 7, 0, 1, #[2, 0, 0]⟩,
  ⟨3, 7, 0, 1, #[2, 0, 1]⟩,
  ⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩,
  ⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩,
  ⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩,
  ⟨4, 7, 0, 0, #[1, 0, 1, 1]⟩,
  ⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩,
  ⟨4, 7, 0, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩,
  ⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 7, 0, 1, #[1, 0, 0, 1]⟩,
  ⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩,
  ⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩,
  ⟨4, 7, 0, 1, #[1, 1, 1, 0]⟩,
  ⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩,
  ⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩,
  ⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩,
  ⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩,
  ⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩,
  ⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩,
  ⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩,
  ⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩,
  ⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩,
  ⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩,
  ⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩,
  ⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩,
  ⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩,
  ⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩,
  ⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩,
  ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩,
  ⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩,
  ⟨4, 15, 0, 1, #[1, 0, 1, 1]⟩,
  ⟨4, 15, 0, 1, #[1, 1, 1, 0]⟩,
  ⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩,
  ⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩,
  ⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩,
  ⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩,
  ⟨4, 15, 0, 2, #[1, 0, 1, 1]⟩,
  ⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩,
  ⟨4, 15, 0, 2, #[1, 1, 0, 1]⟩,
  ⟨4, 15, 0, 2, #[1, 1, 1, 0]⟩,
  ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩,
  ⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩,
  ⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩,
  ⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩,
  ⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩,
  ⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩,
  ⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩,
  ⟨4, 15, 2, 2, #[1, 1, 1, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩,
  ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩,
  ⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩,
  ⟨4, 15, 2, 3, #[1, 0, 1, 1]⟩,
  ⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 30, 1, 1, #[0, 1, 1, 0]⟩,
  ⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩,
  ⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩,
  ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩,
  ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩,
  ⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩,
  ⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩,
  ⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩,
  ⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩,
  ⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩,
  ⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩,
  ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩,
  ⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩,
  ⟨4, 31, 0, 1, #[1, 0, 1, 1]⟩,
  ⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩,
  ⟨4, 31, 0, 1, #[1, 2, 0, 0]⟩,
  ⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩,
  ⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩,
  ⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩,
  ⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩,
  ⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩,
  ⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩,
  ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩,
  ⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩,
  ⟨4, 31, 1, 2, #[1, 0, 1, 1]⟩,
  ⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩,
  ⟨4, 31, 1, 2, #[1, 2, 0, 0]⟩,
  ⟨4, 31, 1, 2, #[2, 1, 0, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩,
  ⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩,
  ⟨4, 31, 1, 3, #[0, 1, 1, 1]⟩,
  ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩,
  ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩,
  ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩,
  ⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩,
  ⟨4, 31, 1, 4, #[0, 1, 1, 1]⟩,
  ⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩,
  ⟨4, 31, 1, 4, #[1, 2, 0, 0]⟩,
  ⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩,
  ⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩,
  ⟨4, 63, 0, 0, #[1, 2, 0, 0]⟩,
  ⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩,
  ⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩,
  ⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩,
  ⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩,
  ⟨4, 63, 0, 1, #[1, 0, 0, 2]⟩,
  ⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩,
  ⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩,
  ⟨4, 63, 0, 1, #[2, 0, 0, 1]⟩,
  ⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩,
  ⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩,
  ⟨4, 63, 0, 5, #[0, 1, 0, 2]⟩,
  ⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 15, 0, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 29, 0, 2, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 29, 0, 2, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 29, 0, 2, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 29, 2, 2, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 29, 2, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 29, 2, 4, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 29, 2, 4, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 31, 0, 2, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 31, 2, 3, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 58, 1, 3, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩
]

/-- Consecutive entries of targets, part 1. -/
def targetsChunk1 : List PatternKey := [
  ⟨5, 58, 3, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 59, 0, 0, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 59, 0, 1, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 59, 0, 1, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 59, 0, 3, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 59, 0, 3, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 59, 0, 3, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 59, 1, 3, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 59, 1, 3, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 59, 1, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 59, 1, 5, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 59, 3, 3, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 59, 3, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 59, 3, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 59, 3, 5, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 62, 1, 2, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 62, 1, 3, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 62, 1, 3, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 3, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 62, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 62, 1, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 62, 1, 5, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 62, 3, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 62, 3, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 62, 3, 4, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 62, 3, 4, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 0, 0, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 0, 1, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 63, 0, 1, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 0, 3, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 63, 1, 2, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 63, 1, 3, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 1, 5, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 63, 1, 5, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 3, 4, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 63, 3, 4, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 63, 4, 5, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 126, 1, 2, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 126, 1, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 127, 0, 1, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 127, 1, 2, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 127, 1, 5, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 0, 4, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 185, 0, 4, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 0, 7, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 3, 4, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 3, 7, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 185, 4, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 185, 4, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 4, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 0, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 187, 0, 1, #[0, 0, 1, 1, 0]⟩,
  ⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 3, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 3, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 4, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 187, 0, 7, #[0, 0, 1, 1, 0]⟩,
  ⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 0, 7, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 187, 0, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 187, 0, 7, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 187, 3, 4, #[0, 0, 1, 1, 0]⟩,
  ⟨5, 187, 3, 5, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 187, 3, 5, #[0, 0, 1, 1, 0]⟩,
  ⟨5, 187, 3, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 3, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 187, 3, 5, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 187, 3, 5, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 4, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 187, 5, 7, #[0, 0, 1, 1, 0]⟩,
  ⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 191, 0, 0, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 191, 0, 1, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 191, 0, 7, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 191, 3, 4, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 191, 4, 5, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 220, 2, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 0, 0, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 0, 2, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 0, 2, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 221, 0, 2, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 0, 3, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 221, 0, 3, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩
]

/-- Consecutive entries of targets, part 2. -/
def targetsChunk2 : List PatternKey := [
  ⟨5, 221, 0, 7, #[0, 1, 0, 0, 1]⟩,
  ⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 3, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 221, 2, 3, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 221, 2, 4, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 221, 2, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 2, 4, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 221, 2, 6, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 2, 6, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 221, 2, 6, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 221, 2, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 221, 2, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 3, 6, #[0, 1, 0, 0, 1]⟩,
  ⟨5, 221, 3, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 221, 3, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 221, 3, 7, #[0, 1, 0, 0, 1]⟩,
  ⟨5, 221, 3, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 221, 3, 7, #[1, 0, 0, 0, 1]⟩,
  ⟨5, 221, 7, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 1, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 2, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 223, 0, 3, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 3, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 4, #[0, 1, 0, 0, 1]⟩,
  ⟨5, 223, 0, 4, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 6, #[0, 1, 0, 0, 1]⟩,
  ⟨5, 223, 0, 6, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 0, 7, #[0, 1, 0, 0, 1]⟩,
  ⟨5, 223, 0, 7, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 2, 4, #[0, 0, 1, 1, 0]⟩,
  ⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 223, 2, 4, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 223, 2, 6, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 2, 6, #[0, 0, 1, 1, 0]⟩,
  ⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 2, 7, #[0, 0, 1, 1, 0]⟩,
  ⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩,
  ⟨5, 223, 4, 6, #[1, 1, 0, 0, 0]⟩,
  ⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩,
  ⟨5, 223, 6, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 223, 6, 7, #[0, 0, 1, 1, 0]⟩,
  ⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 254, 1, 1, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 254, 1, 2, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 254, 1, 3, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 254, 1, 4, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 254, 1, 5, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 254, 1, 6, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 254, 1, 6, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 254, 1, 7, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 254, 1, 7, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 255, 0, 1, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 255, 0, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 255, 0, 1, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 255, 0, 3, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 255, 0, 3, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩,
  ⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩,
  ⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 255, 1, 3, #[1, 0, 1, 0, 0]⟩,
  ⟨5, 255, 1, 4, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 255, 1, 4, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 255, 1, 5, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 255, 1, 5, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 255, 1, 6, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 255, 1, 6, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩,
  ⟨5, 255, 1, 7, #[0, 1, 1, 0, 0]⟩,
  ⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩,
  ⟨6, 31, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 63, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 63, 0, 2, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 63, 0, 2, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 63, 2, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 63, 2, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 63, 2, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 122, 1, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 122, 3, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 122, 3, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 127, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 127, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 127, 0, 1, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 127, 0, 1, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 127, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 127, 0, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 127, 0, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 127, 1, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 127, 1, 2, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 127, 1, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 127, 1, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 127, 1, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 127, 1, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 127, 3, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 127, 3, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 127, 3, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 127, 3, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 127, 5, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 246, 1, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 246, 1, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 246, 1, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 246, 1, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 246, 1, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 246, 4, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 254, 1, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 254, 4, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 255, 1, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 255, 1, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 1, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 639, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 4, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 659, 7, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 671, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 0, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 691, 0, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 691, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 691, 4, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 691, 4, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 693, 0, 2, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 693, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 693, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 693, 2, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 693, 2, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 693, 4, 9, #[0, 1, 0, 0, 0, 0]⟩
]

/-- Consecutive entries of targets, part 3. -/
def targetsChunk3 : List PatternKey := [
  ⟨6, 693, 4, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 694, 1, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 1, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 1, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 2, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 2, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 4, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 4, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 5, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 694, 7, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 695, 4, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 695, 4, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 695, 4, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 695, 5, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 695, 7, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 695, 7, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 700, 2, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 700, 2, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 700, 2, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 700, 2, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 700, 2, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 700, 2, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 700, 2, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 700, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 700, 4, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 700, 4, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 700, 4, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 700, 7, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 703, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 703, 0, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 703, 0, 2, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 703, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 703, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 703, 0, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 703, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 703, 0, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 703, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 703, 0, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 703, 2, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 703, 2, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 703, 2, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 703, 2, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 703, 2, 5, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 703, 4, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 703, 4, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 703, 5, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 758, 1, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 758, 1, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 758, 1, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 758, 1, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 758, 1, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 758, 1, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 758, 1, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 758, 1, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 758, 4, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 762, 1, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 762, 1, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 762, 1, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 1, 6, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 762, 1, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 1, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 762, 1, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 1, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 762, 1, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 3, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 762, 3, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 762, 3, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 762, 4, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 4, 6, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 762, 4, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 4, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 762, 4, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 4, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 762, 4, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 762, 5, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 5, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 5, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 762, 7, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 766, 1, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 766, 1, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 766, 1, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 766, 1, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 766, 4, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 766, 4, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 766, 4, 7, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 766, 4, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 766, 5, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 766, 5, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 766, 5, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 766, 5, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 767, 0, 1, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 767, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 767, 1, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 767, 1, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 767, 3, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 767, 5, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 927, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 927, 0, 1, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 927, 0, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 927, 0, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 927, 0, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 927, 1, 2, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 927, 1, 2, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 927, 1, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 927, 1, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 927, 1, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 927, 1, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 927, 3, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 927, 3, 8, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 927, 7, 8, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 954, 1, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 954, 1, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 954, 3, 8, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 955, 1, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 955, 1, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 955, 3, 8, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 956, 2, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 956, 2, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 956, 2, 7, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 956, 3, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 958, 2, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 959, 1, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 0, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1749, 0, 2, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 0, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 0, 9, #[0, 0, 0, 1, 0, 0]⟩
]

/-- Consecutive entries of targets, part 4. -/
def targetsChunk4 : List PatternKey := [
  ⟨6, 1749, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 0, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1749, 0, 10, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 4, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 4, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 4, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1749, 6, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 6, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1749, 7, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1781, 0, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1781, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1781, 0, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 2, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1781, 4, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1781, 4, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 6, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 6, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1781, 7, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1788, 6, 10, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 0, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 0, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 3, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 3, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 3, 8, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 3, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 4, 9, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 1, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1887, 0, 2, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1887, 0, 2, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 1887, 0, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1887, 0, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1887, 0, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1887, 2, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1887, 2, 8, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1887, 3, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1887, 3, 4, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 1916, 2, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1916, 2, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1916, 2, 8, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1916, 3, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 3, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1916, 3, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 3, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 1916, 3, 8, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 3, 8, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1916, 3, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 3, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1916, 5, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 6, 8, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 1916, 6, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1916, 6, 10, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1916, 8, 10, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 1917, 2, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 2, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 2, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 4, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 4, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 4, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 4, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 5, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 0, 1, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 0, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 0, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 2, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 3, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 3, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 1919, 6, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 2015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 5875, 0, 1, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5875, 0, 9, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5875, 6, 10, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5919, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 5919, 0, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5919, 1, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 5919, 1, 2, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5919, 1, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 5919, 1, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5919, 9, 10, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 5941, 0, 2, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 5941, 0, 2, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5941, 0, 10, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5941, 2, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5941, 2, 8, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 5941, 2, 8, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5941, 4, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5941, 4, 12, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5948, 2, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5948, 2, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5948, 2, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5948, 2, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5948, 2, 10, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5948, 2, 12, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5948, 4, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5948, 4, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5949, 2, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5949, 2, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5949, 2, 10, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5949, 2, 12, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5949, 4, 5, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5949, 4, 9, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5949, 4, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩
]

/-- Consecutive entries of targets, part 5. -/
def targetsChunk5 : List PatternKey := [
  ⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5951, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5951, 0, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5951, 0, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5951, 0, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5951, 1, 2, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5951, 1, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5951, 2, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5951, 2, 10, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 6010, 1, 6, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 6010, 1, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 6010, 3, 6, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 6010, 3, 8, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 6010, 3, 9, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 6010, 3, 10, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 7071, 0, 3, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7071, 0, 11, #[0, 0, 1, 0, 0, 0]⟩,
  ⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩,
  ⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩,
  ⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7100, 2, 5, #[0, 0, 0, 1, 0, 0]⟩,
  ⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7100, 2, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 7101, 2, 8, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 7101, 3, 7, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7101, 3, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7101, 3, 11, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7101, 3, 12, #[0, 0, 0, 0, 1, 0]⟩,
  ⟨6, 7101, 4, 9, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7101, 9, 11, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 0, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 2, 3, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 2, 11, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 4, 8, #[0, 0, 0, 0, 0, 1]⟩,
  ⟨6, 7103, 8, 11, #[0, 0, 0, 0, 0, 1]⟩
]

/-- The canonical keys against which the rows are compared. -/
def targets : Array PatternKey :=
  List.toArray
    (targetsChunk0 ++ (targetsChunk1 ++ (targetsChunk2 ++ (targetsChunk3 ++
      (targetsChunk4 ++ targetsChunk5)))))

theorem targetsMatch : targets.toList = targetParts.flatMap Subtype.val := by
  checked_rfl

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  have hmem := List.mem_flatMap.mp (targetsMatch ▸ hk)
  obtain ⟨part, _, hpart⟩ := hmem
  exact part.property k hpart

end EN.Certificate.ReplayGluingRows.Block014
