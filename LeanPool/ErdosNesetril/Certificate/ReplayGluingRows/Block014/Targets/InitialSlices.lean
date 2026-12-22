/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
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
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block014.Targets.Slices64To69
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block014.Targets.Slices70To74

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 14. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block014


/-- Slice 48 of the finite list of target pattern keys. -/
def targetPart48 : List PatternKey := [⟨6, 954, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 954, 1, 7, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 954, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 954, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 954, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 954, 9, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem targetsMatch48 : canonicalTargetsOK (954 : ActiveMask 4) targetPart48 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_eq]
  decide +kernel

/-- Slice 48 of the target serialization, with a pattern for every listed key. -/
def certifiedPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart48, canonicalTargetsOK_sound (954 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch48⟩

/-- Slice 49 of the finite list of target pattern keys. -/
def targetPart49 : List PatternKey := [⟨6, 955, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 955, 1, 7, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 955, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem targetsMatch49 : canonicalTargetsOK (955 : ActiveMask 4) targetPart49 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_eq]
  decide +kernel

/-- Slice 49 of the target serialization, with a pattern for every listed key. -/
def certifiedPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart49, canonicalTargetsOK_sound (955 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch49⟩

/-- Slice 50 of the finite list of target pattern keys. -/
def targetPart50 : List PatternKey := [⟨6, 956, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 956, 2, 3, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 956, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 956, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 956, 3, 4, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 956, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 956, 3, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch50 : canonicalTargetsOK (956 : ActiveMask 4) targetPart50 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys956_eq]
  decide +kernel

/-- Slice 50 of the target serialization, with a pattern for every listed key. -/
def certifiedPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart50, canonicalTargetsOK_sound (956 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch50⟩

/-- Slice 51 of the finite list of target pattern keys. -/
def targetPart51 : List PatternKey := [⟨6, 958, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 958, 2, 7, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 958, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 958, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨
    6, 958, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem targetsMatch51 : canonicalTargetsOK (958 : ActiveMask 4) targetPart51 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_eq]
  decide +kernel

/-- Slice 51 of the target serialization, with a pattern for every listed key. -/
def certifiedPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart51, canonicalTargetsOK_sound (958 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch51⟩

/-- Slice 52 of the finite list of target pattern keys. -/
def targetPart52 : List PatternKey := [⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 959, 0, 3, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 959, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 959, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨
    6, 959, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 959, 3, 4, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem targetsMatch52 : canonicalTargetsOK (959 : ActiveMask 4) targetPart52 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_eq]
  decide +kernel

/-- Slice 52 of the target serialization, with a pattern for every listed key. -/
def certifiedPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart52, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch52⟩

/-- Slice 53 of the finite list of target pattern keys. -/
def targetPart53 : List PatternKey := [⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1749, 0, 2, #[
    0, 0, 0, 1, 0, 0]⟩, ⟨6, 1749, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 0, 4, #[0, 1, 0, 0, 0, 0
    ]⟩, ⟨6, 1749, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1749, 0,
    7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1749, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1749, 0, 9, #[1, 0, 0, 0,
    0, 0]⟩, ⟨6, 1749, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1749, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    1749, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1749, 4, 7, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 1749, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1749, 6, 7, #[0, 1, 0, 0, 0, 0]
    ⟩, ⟨6, 1749, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1749, 7, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch53 : canonicalTargetsOK (1749 : ActiveMask 4) targetPart53 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_eq]
  decide +kernel

/-- Slice 53 of the target serialization, with a pattern for every listed key. -/
def certifiedPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart53, canonicalTargetsOK_sound (1749 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch53⟩

/-- Slice 54 of the finite list of target pattern keys. -/
def targetPart54 : List PatternKey := [⟨6, 1759, 0, 2, #[0, 0, 0, 0, 0, 1]⟩]

theorem targetsMatch54 : canonicalTargetsOK (1759 : ActiveMask 4) targetPart54 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1759_eq]
  decide +kernel

/-- Slice 54 of the target serialization, with a pattern for every listed key. -/
def certifiedPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart54, canonicalTargetsOK_sound (1759 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch54⟩

/-- Slice 55 of the finite list of target pattern keys. -/
def targetPart55 : List PatternKey := [⟨6, 1781, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781, 0, 2, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 0, 9, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 1781, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781,
    2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781, 2, 4, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 1781, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781, 4, 4, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 4, 9, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 1781, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781,
    6, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1781, 7, 9, #[1, 0,
    0, 0, 0, 0]⟩]

theorem targetsMatch55 : canonicalTargetsOK (1781 : ActiveMask 4) targetPart55 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_eq]
  decide +kernel

/-- Slice 55 of the target serialization, with a pattern for every listed key. -/
def certifiedPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart55, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch55⟩

end EN.Certificate.ReplayGluingRows.Block014

namespace EN.Certificate.ReplayGluingRows.Block014


/-- Slice 56 of the finite list of target pattern keys. -/
def targetPart56 : List PatternKey := [⟨6, 1788, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1788, 2, 4, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 1788, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1788, 6, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch56 : canonicalTargetsOK (1788 : ActiveMask 4) targetPart56 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_eq]
  decide +kernel

/-- Slice 56 of the target serialization, with a pattern for every listed key. -/
def certifiedPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart56, canonicalTargetsOK_sound (1788 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch56⟩

/-- Slice 57 of the finite list of target pattern keys. -/
def targetPart57 : List PatternKey := [⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1881, 0, 3, #[
    0, 1, 0, 0, 0, 0]⟩, ⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0
    ]⟩, ⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1881, 3,
    4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 3, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1881, 3, 8, #[1, 0, 0, 0,
    0, 0]⟩, ⟨6, 1881, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1881, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch57 : canonicalTargetsOK (1881 : ActiveMask 4) targetPart57 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_eq]
  decide +kernel

/-- Slice 57 of the target serialization, with a pattern for every listed key. -/
def certifiedPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart57, canonicalTargetsOK_sound (1881 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch57⟩

/-- Slice 58 of the finite list of target pattern keys. -/
def targetPart58 : List PatternKey := [⟨6, 1887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 1, #[
    0, 0, 0, 1, 0, 0]⟩, ⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 1
    ]⟩, ⟨6, 1887, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1887, 0,
    2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 3, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 1887, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    1887, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1887, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1887, 0, 4, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1887, 0, 8, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 1887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1887, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1887, 2, 2,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1887, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 1887, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1887,
    2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1887, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 4, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 1887, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1887, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 9, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch58 : canonicalTargetsOK (1887 : ActiveMask 4) targetPart58 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_eq]
  decide +kernel

/-- Slice 58 of the target serialization, with a pattern for every listed key. -/
def certifiedPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart58, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch58⟩

/-- Slice 59 of the finite list of target pattern keys. -/
def targetPart59 : List PatternKey := [⟨6, 1916, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 1916, 2, 5, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 1916, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 2, 6, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 1916, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1916, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 3,
    4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1916, 3, 5, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 1916, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    1916, 3, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1916, 3, 8, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 1916, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 3, 9, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 1916, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 5, 6,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 1916, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1916, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1916,
    6, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 6, 8, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 1916, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1916, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    1916, 8, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem targetsMatch59 : canonicalTargetsOK (1916 : ActiveMask 4) targetPart59 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_eq]
  decide +kernel

/-- Slice 59 of the target serialization, with a pattern for every listed key. -/
def certifiedPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart59, canonicalTargetsOK_sound (1916 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch59⟩

/-- Slice 60 of the finite list of target pattern keys. -/
def targetPart60 : List PatternKey := [⟨6, 1917, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1917, 2, 6, #[
    0, 0, 0, 1, 0, 0]⟩, ⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1917, 2, 10, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 1917, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1917, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1917,
    4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1917, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1917, 5, 9, #[0, 0,
    0, 1, 0, 0]⟩, ⟨6, 1917, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch60 : canonicalTargetsOK (1917 : ActiveMask 4) targetPart60 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_eq]
  decide +kernel

/-- Slice 60 of the target serialization, with a pattern for every listed key. -/
def certifiedPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart60, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch60⟩

/-- Slice 61 of the finite list of target pattern keys. -/
def targetPart61 : List PatternKey := [⟨6, 1919, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1919, 0, 2, #[
    0, 0, 0, 1, 0, 0]⟩, ⟨6, 1919, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1919, 0, 9, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 1919, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1919, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1919, 2,
    6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1919, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 1919, 3, 9, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 1919, 6, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem targetsMatch61 : canonicalTargetsOK (1919 : ActiveMask 4) targetPart61 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_eq]
  decide +kernel

/-- Slice 61 of the target serialization, with a pattern for every listed key. -/
def certifiedPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart61, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch61⟩

/-- Slice 62 of the finite list of target pattern keys. -/
def targetPart62 : List PatternKey := [⟨6, 2014, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2014, 4, 6, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem targetsMatch62 : canonicalTargetsOK (2014 : ActiveMask 4) targetPart62 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_eq]
  decide +kernel

/-- Slice 62 of the target serialization, with a pattern for every listed key. -/
def certifiedPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart62, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch62⟩

/-- Slice 63 of the finite list of target pattern keys. -/
def targetPart63 : List PatternKey := [⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2015, 1, 2, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 1
    ]⟩]

theorem targetsMatch63 : canonicalTargetsOK (2015 : ActiveMask 4) targetPart63 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_eq]
  decide +kernel

/-- Slice 63 of the target serialization, with a pattern for every listed key. -/
def certifiedPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart63, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch63⟩

end EN.Certificate.ReplayGluingRows.Block014

namespace EN.Certificate.ReplayGluingRows.Block014


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨2, 1, 0, 0, #[0, 1]⟩, ⟨2, 1, 0, 0, #[0, 2]⟩, ⟨2, 1, 0, 0,
    #[0, 3]⟩, ⟨2, 1, 0, 0, #[1, 1]⟩, ⟨2, 1, 0, 0, #[1, 2]⟩]

theorem targetsMatch0 : canonicalTargetsOK (1 : ActiveMask 0) targetPart0 = true := by
  rw [canonicalTargetsOK, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (1 : ActiveMask 0)
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 3, 0, 0, #[0, 1, 0]⟩, ⟨3, 3, 0, 0, #[0, 2, 0]⟩, ⟨3, 3,
    0, 0, #[1, 0, 0]⟩, ⟨3, 3, 0, 0, #[1, 0, 1]⟩, ⟨3, 3, 0, 0, #[1, 1, 0]⟩, ⟨3, 3, 0, 0, #[1, 1,
    1]⟩, ⟨3, 3, 0, 0, #[2, 0, 0]⟩, ⟨3, 3, 0, 0, #[2, 0, 1]⟩, ⟨3, 3, 0, 1, #[0, 0, 1]⟩, ⟨3, 3, 0,
    1, #[0, 0, 2]⟩, ⟨3, 3, 0, 1, #[1, 0, 0]⟩, ⟨3, 3, 0, 1, #[1, 0, 1]⟩, ⟨3, 3, 0, 1, #[1, 1, 1]
    ⟩, ⟨3, 3, 0, 1, #[2, 0, 0]⟩, ⟨3, 3, 0, 1, #[2, 0, 1]⟩]

theorem targetsMatch1 : canonicalTargetsOK (3 : ActiveMask 1) targetPart1 = true := by
  rw [canonicalTargetsOK, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

/-- Slice 2 of the finite list of target pattern keys. -/
def targetPart2 : List PatternKey := [⟨3, 7, 0, 0, #[0, 1, 0]⟩, ⟨3, 7, 0, 0, #[0, 2, 0]⟩, ⟨3, 7,
    0, 0, #[1, 1, 0]⟩, ⟨3, 7, 0, 0, #[1, 2, 0]⟩, ⟨3, 7, 0, 1, #[0, 0, 1]⟩, ⟨3, 7, 0, 1, #[0, 0,
    2]⟩, ⟨3, 7, 0, 1, #[1, 0, 0]⟩, ⟨3, 7, 0, 1, #[1, 0, 1]⟩, ⟨3, 7, 0, 1, #[1, 0, 2]⟩, ⟨3, 7, 0,
    1, #[2, 0, 0]⟩, ⟨3, 7, 0, 1, #[2, 0, 1]⟩]

theorem targetsMatch2 : canonicalTargetsOK (7 : ActiveMask 1) targetPart2 = true := by
  rw [canonicalTargetsOK, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 2 of the target serialization, with a pattern for every listed key. -/
def certifiedPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart2, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch2⟩

/-- Slice 3 of the finite list of target pattern keys. -/
def targetPart3 : List PatternKey := [⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 7, 0, 0, #[1, 0, 0, 0]⟩,
    ⟨4, 7, 0, 0, #[1, 0, 0, 1]⟩, ⟨4, 7, 0, 0, #[1, 0, 1, 1]⟩, ⟨4, 7, 0, 1, #[0, 0, 0, 1]⟩, ⟨4,
    7, 0, 1, #[0, 0, 1, 0]⟩, ⟨4, 7, 0, 1, #[0, 0, 2, 0]⟩, ⟨4, 7, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 7, 0,
    1, #[1, 0, 0, 1]⟩, ⟨4, 7, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 7, 0, 1, #[1, 0, 1, 1]⟩, ⟨4, 7, 0, 1, #[
    1, 1, 1, 0]⟩]

theorem targetsMatch3 : targetPart3.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys7.contains k) = true := by
  decide +kernel

/-- Slice 3 of the target serialization, with a pattern for every listed key. -/
def certifiedPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch3 k hk))⟩

/-- Slice 4 of the finite list of target pattern keys. -/
def targetPart4 : List PatternKey := [⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 13, 0, 0, #[0, 1, 1, 0]
    ⟩, ⟨4, 13, 0, 2, #[0, 1, 0, 0]⟩, ⟨4, 13, 0, 2, #[0, 1, 1, 0]⟩, ⟨4, 13, 0, 2, #[1, 0, 0, 0]⟩,
    ⟨4, 13, 0, 2, #[1, 0, 0, 1]⟩, ⟨4, 13, 0, 2, #[2, 0, 0, 0]⟩, ⟨4, 13, 2, 2, #[1, 0, 0, 0]⟩, ⟨
    4, 13, 2, 2, #[1, 0, 0, 1]⟩, ⟨4, 13, 2, 2, #[2, 0, 0, 0]⟩, ⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, ⟨4,
    13, 2, 3, #[0, 1, 1, 0]⟩, ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩]

theorem targetsMatch4 : targetPart4.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys13.contains k) = true := by
  decide +kernel

/-- Slice 4 of the target serialization, with a pattern for every listed key. -/
def certifiedPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch4 k hk))⟩

/-- Slice 5 of the finite list of target pattern keys. -/
def targetPart5 : List PatternKey := [⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 15, 0, 0, #[0, 2, 0, 0]
    ⟩, ⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, ⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩,
    ⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, ⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, ⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, ⟨
    4, 15, 0, 1, #[0, 0, 2, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, ⟨4,
    15, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 1, 1]⟩, ⟨4, 15, 0, 1, #[1, 1, 1, 0]⟩, ⟨4,
    15, 0, 2, #[0, 0, 0, 1]⟩, ⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, ⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, ⟨4,
    15, 0, 2, #[0, 2, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, ⟨4,
    15, 0, 2, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 1, 1]⟩, ⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, ⟨4,
    15, 0, 2, #[1, 1, 0, 1]⟩, ⟨4, 15, 0, 2, #[1, 1, 1, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, ⟨4,
    15, 0, 3, #[0, 2, 0, 0]⟩, ⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, ⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, ⟨4,
    15, 0, 3, #[1, 1, 0, 0]⟩, ⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩, ⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, ⟨4,
    15, 2, 2, #[1, 0, 0, 0]⟩, ⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, ⟨4, 15, 2, 2, #[1, 1, 1, 0]⟩, ⟨4,
    15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, ⟨4,
    15, 2, 3, #[1, 0, 1, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 1, 1]⟩]

theorem targetsMatch5 : targetPart5.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

/-- Slice 5 of the target serialization, with a pattern for every listed key. -/
def certifiedPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch5 k hk))⟩

/-- Slice 6 of the finite list of target pattern keys. -/
def targetPart6 : List PatternKey := [⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 1, #[0, 1, 1, 0]
    ⟩, ⟨4, 30, 1, 2, #[0, 0, 0, 1]⟩, ⟨4, 30, 1, 2, #[0, 1, 0, 1]⟩, ⟨4, 30, 1, 2, #[1, 0, 0, 0]⟩,
    ⟨4, 30, 1, 2, #[1, 0, 0, 1]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, ⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩]

theorem targetsMatch6 : targetPart6.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

/-- Slice 6 of the target serialization, with a pattern for every listed key. -/
def certifiedPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch6 k hk))⟩

/-- Slice 7 of the finite list of target pattern keys. -/
def targetPart7 : List PatternKey := [⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 31, 0, 0, #[1, 1, 0, 0]
    ⟩, ⟨4, 31, 0, 0, #[1, 2, 0, 0]⟩, ⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, ⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩,
    ⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, ⟨
    4, 31, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 31, 0, 1, #[1, 0, 1, 1]⟩, ⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, ⟨4,
    31, 0, 1, #[1, 2, 0, 0]⟩, ⟨4, 31, 0, 1, #[2, 1, 0, 0]⟩, ⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, ⟨4,
    31, 1, 1, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, ⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, ⟨4,
    31, 1, 1, #[1, 0, 1, 1]⟩, ⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, ⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, ⟨4,
    31, 1, 2, #[1, 0, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, ⟨4, 31, 1, 2, #[1, 0, 1, 1]⟩, ⟨4,
    31, 1, 2, #[1, 1, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 2, 0, 0]⟩, ⟨4, 31, 1, 2, #[2, 1, 0, 0]⟩, ⟨4,
    31, 1, 3, #[0, 0, 1, 0]⟩, ⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, ⟨4,
    31, 1, 3, #[0, 1, 1, 0]⟩, ⟨4, 31, 1, 3, #[0, 1, 1, 1]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩, ⟨4,
    31, 1, 4, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, ⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, ⟨4,
    31, 1, 4, #[0, 1, 1, 1]⟩, ⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[1, 2, 0, 0]⟩]

theorem targetsMatch7 : targetPart7.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

/-- Slice 7 of the target serialization, with a pattern for every listed key. -/
def certifiedPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch7 k hk))⟩

end EN.Certificate.ReplayGluingRows.Block014

namespace EN.Certificate.ReplayGluingRows.Block014


/-- Slice 8 of the finite list of target pattern keys. -/
def targetPart8 : List PatternKey := [⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 63, 0, 0, #[1, 1, 0, 0]
    ⟩, ⟨4, 63, 0, 0, #[1, 2, 0, 0]⟩, ⟨4, 63, 0, 1, #[0, 0, 0, 1]⟩, ⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩,
    ⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, ⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩, ⟨4, 63, 0, 1, #[1, 0, 0, 2]⟩, ⟨
    4, 63, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, ⟨4, 63, 0, 1, #[2, 0, 0, 1]⟩, ⟨4,
    63, 0, 1, #[2, 0, 1, 0]⟩, ⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩, ⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, ⟨4,
    63, 0, 5, #[0, 1, 0, 2]⟩]

theorem targetsMatch8 : targetPart8.all (fun k =>
    EN.Certificate.ReplayCatalogueKeys.Size4.keys63.contains k) = true := by
  decide +kernel

/-- Slice 8 of the target serialization, with a pattern for every listed key. -/
def certifiedPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp targetsMatch8 k hk))⟩

/-- Slice 9 of the finite list of target pattern keys. -/
def targetPart9 : List PatternKey := [⟨5, 15, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 15, 0, 1, #[0, 0, 1,
    0, 0]⟩]

theorem targetsMatch9 : canonicalTargetsOK (15 : ActiveMask 3) targetPart9 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys15_eq]
  decide +kernel

/-- Slice 9 of the target serialization, with a pattern for every listed key. -/
def certifiedPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart9, canonicalTargetsOK_sound (15 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch9⟩

/-- Slice 10 of the finite list of target pattern keys. -/
def targetPart10 : List PatternKey := [⟨5, 29, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 29, 0, 2, #[0, 1, 1,
    0, 0]⟩, ⟨5, 29, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 0, 2, #[1, 0, 0, 0, 1]⟩, ⟨5, 29, 0, 2, #[1,
    0, 0, 1, 0]⟩, ⟨5, 29, 2, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 2, #[1, 0, 0, 0, 1]⟩, ⟨5, 29, 2,
    3, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 29, 2, 4, #[0, 1, 0, 0, 0]⟩, ⟨5,
    29, 2, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 29, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 29, 2, 4, #[1, 0, 0, 0, 1]
    ⟩, ⟨5, 29, 2, 4, #[1, 0, 0, 1, 0]⟩]

theorem targetsMatch10 : canonicalTargetsOK (29 : ActiveMask 3) targetPart10 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys29_eq]
  decide +kernel

/-- Slice 10 of the target serialization, with a pattern for every listed key. -/
def certifiedPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart10, canonicalTargetsOK_sound (29 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch10⟩

/-- Slice 11 of the finite list of target pattern keys. -/
def targetPart11 : List PatternKey := [⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 31, 0, 1, #[0, 0, 0,
    0, 1]⟩, ⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 31, 0, 2, #[0,
    0, 0, 1, 0]⟩, ⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, ⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 31, 0,
    2, #[1, 0, 1, 0, 0]⟩, ⟨5, 31, 0, 2, #[1, 1, 0, 0, 0]⟩, ⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5,
    31, 2, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 31, 2, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]
    ⟩, ⟨5, 31, 2, 4, #[1, 0, 1, 0, 0]⟩]

theorem targetsMatch11 : canonicalTargetsOK (31 : ActiveMask 3) targetPart11 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys31_eq]
  decide +kernel

/-- Slice 11 of the target serialization, with a pattern for every listed key. -/
def certifiedPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart11, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch11⟩

/-- Slice 12 of the finite list of target pattern keys. -/
def targetPart12 : List PatternKey := [⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 58, 1, 3, #[0, 0, 1,
    0, 0]⟩, ⟨5, 58, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 58, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 58, 3, 5, #[0,
    0, 1, 0, 0]⟩]

theorem targetsMatch12 : canonicalTargetsOK (58 : ActiveMask 3) targetPart12 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys58_eq]
  decide +kernel

/-- Slice 12 of the target serialization, with a pattern for every listed key. -/
def certifiedPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart12, canonicalTargetsOK_sound (58 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch12⟩

/-- Slice 13 of the finite list of target pattern keys. -/
def targetPart13 : List PatternKey := [⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 0, #[0, 1, 0,
    1, 0]⟩, ⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩, ⟨5, 59, 0, 1, #[1,
    0, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[1, 0, 0, 0, 1]⟩, ⟨5, 59, 0, 1, #[1, 0, 1, 0, 0]⟩, ⟨5, 59, 0,
    3, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[0, 1, 0, 1, 0]⟩, ⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5,
    59, 0, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 59, 0, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]
    ⟩, ⟨5, 59, 1, 3, #[1, 0, 0, 0, 1]⟩, ⟨5, 59, 1, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 5, #[0, 1,
    0, 0, 0]⟩, ⟨5, 59, 1, 5, #[0, 1, 0, 1, 0]⟩, ⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 1, 5,
    #[1, 0, 1, 0, 0]⟩, ⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 3, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 59,
    3, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 3, 5, #[0, 1, 0, 1, 0]⟩, ⟨5, 59, 3, 5, #[0, 1, 1, 0, 0]⟩]

theorem targetsMatch13 : canonicalTargetsOK (59 : ActiveMask 3) targetPart13 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys59_eq]
  decide +kernel

/-- Slice 13 of the target serialization, with a pattern for every listed key. -/
def certifiedPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart13, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch13⟩

/-- Slice 14 of the finite list of target pattern keys. -/
def targetPart14 : List PatternKey := [⟨5, 62, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 62, 1, 2, #[0, 1, 0,
    1, 0]⟩, ⟨5, 62, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 62, 1, 3, #[0,
    0, 1, 0, 0]⟩, ⟨5, 62, 1, 3, #[0, 1, 1, 0, 0]⟩, ⟨5, 62, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1,
    3, #[1, 0, 0, 1, 0]⟩, ⟨5, 62, 1, 3, #[1, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5,
    62, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 62, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 1, 5, #[0, 1, 0, 1, 0]
    ⟩, ⟨5, 62, 1, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 62, 1, 5, #[1, 0, 1, 0, 0]⟩, ⟨5, 62, 3, 3, #[1, 0,
    0, 0, 0]⟩, ⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 62, 3, 4,
    #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 3, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 62, 3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 62,
    3, 4, #[1, 0, 0, 1, 0]⟩, ⟨5, 62, 4, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩]

theorem targetsMatch14 : canonicalTargetsOK (62 : ActiveMask 3) targetPart14 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_eq]
  decide +kernel

/-- Slice 14 of the target serialization, with a pattern for every listed key. -/
def certifiedPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart14, canonicalTargetsOK_sound (62 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch14⟩

/-- Slice 15 of the finite list of target pattern keys. -/
def targetPart15 : List PatternKey := [⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 0, 0, #[1, 1, 0,
    0, 0]⟩, ⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 0, 1, #[0,
    0, 1, 0, 0]⟩, ⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 0, 1, #[1, 0, 0, 1, 0]⟩, ⟨5, 63, 0,
    1, #[1, 1, 0, 0, 0]⟩, ⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5,
    63, 0, 3, #[1, 0, 0, 1, 0]⟩, ⟨5, 63, 0, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]
    ⟩, ⟨5, 63, 0, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 2, #[0, 0,
    0, 1, 0]⟩, ⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 2, #[1, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 2,
    #[1, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 63,
    1, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[1, 0, 1, 0, 0]⟩, ⟨
    5, 63, 1, 3, #[1, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 0, 1,
    0]⟩, ⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[1, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 5, #[1, 1,
    0, 0, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 3, 4,
    #[1, 0, 1, 0, 0]⟩, ⟨5, 63, 3, 4, #[1, 1, 0, 0, 0]⟩, ⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 63,
    4, 5, #[1, 1, 0, 0, 0]⟩]

theorem targetsMatch15 : canonicalTargetsOK (63 : ActiveMask 3) targetPart15 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_eq]
  decide +kernel

/-- Slice 15 of the target serialization, with a pattern for every listed key. -/
def certifiedPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart15, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch15⟩

end EN.Certificate.ReplayGluingRows.Block014
