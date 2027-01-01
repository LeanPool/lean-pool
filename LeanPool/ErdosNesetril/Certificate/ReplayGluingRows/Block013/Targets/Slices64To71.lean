/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Mask114
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Mask115
import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008.Parts15To16
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves

/-! Check more canonical target slices for gluing block 13. -/

@[expose] public section

namespace EN.Certificate.ReplayGluingRows.Block013


/-- Slice 64 of the finite list of target pattern keys. -/
def targetPart64 : List PatternKey := [⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 0, 2, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 0, 9, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 1919, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 2,
    6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 3, 9, #[1, 0, 0, 0,
    0, 0]⟩, ⟨6, 1919, 6, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch64 : canonicalTargetsOK (1919 : ActiveMask 4) targetPart64 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_eq]
  decide +kernel

/-- Slice 64 of the target serialization, with a pattern for every listed key. -/
def certifiedPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart64, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch64⟩

/-- Slice 65 of the finite list of target pattern keys. -/
def targetPart65 : List PatternKey := [⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2012, 2, 3, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch65 : canonicalTargetsOK (2012 : ActiveMask 4) targetPart65 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_eq]
  decide +kernel

/-- Slice 65 of the target serialization, with a pattern for every listed key. -/
def certifiedPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart65, canonicalTargetsOK_sound (2012 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch65⟩

/-- Slice 66 of the finite list of target pattern keys. -/
def targetPart66 : List PatternKey := [⟨6, 2013, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2013, 2, 2, #[
    0, 0, 0, 1, 0, 0]⟩, ⟨6, 2013, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0
    ]⟩]

theorem targetsMatch66 : canonicalTargetsOK (2013 : ActiveMask 4) targetPart66 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_eq]
  decide +kernel

/-- Slice 66 of the target serialization, with a pattern for every listed key. -/
def certifiedPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart66, canonicalTargetsOK_sound (2013 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch66⟩

/-- Slice 67 of the finite list of target pattern keys. -/
def targetPart67 : List PatternKey := [⟨6, 2014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2014, 1, 2, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2014, 1, 4, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2014, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2,
    6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 2014, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 9, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    2014, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 2014, 4, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch67 : canonicalTargetsOK (2014 : ActiveMask 4) targetPart67 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_eq]
  decide +kernel

/-- Slice 67 of the target serialization, with a pattern for every listed key. -/
def certifiedPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart67, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch67⟩

/-- Slice 68 of the finite list of target pattern keys. -/
def targetPart68 : List PatternKey := [⟨6, 2015, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 0, 4, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 1, 4, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 2015, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 4,
    4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch68 : canonicalTargetsOK (2015 : ActiveMask 4) targetPart68 = true := by
  rw [canonicalTargetsOK, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_eq]
  decide +kernel

/-- Slice 68 of the target serialization, with a pattern for every listed key. -/
def certifiedPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart68, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch68⟩

/-- Slice 69 of the finite list of target pattern keys. -/
def targetPart69 : List PatternKey := [⟨6, 4060, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4060, 2, 3, #[
    1, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch69 : canonicalTargetsOK (4060 : ActiveMask 4) targetPart69 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK114, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 69 of the target serialization, with a pattern for every listed key. -/
def certifiedPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart69, canonicalTargetsOK_sound (4060 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch69⟩

/-- Slice 70 of the finite list of target pattern keys. -/
def targetPart70 : List PatternKey := [⟨6, 4061, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 2, 2, #[
    0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 4061, 2, 9, #[0, 0, 0, 1, 0, 0
    ]⟩]

theorem targetsMatch70 : canonicalTargetsOK (4061 : ActiveMask 4) targetPart70 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK115, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 70 of the target serialization, with a pattern for every listed key. -/
def certifiedPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart70, canonicalTargetsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch70⟩

/-- Slice 71 of the finite list of target pattern keys. -/
def targetPart71 : List PatternKey := [⟨6, 5907, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5907, 0, 1, #[
    1, 0, 0, 0, 0, 0]⟩, ⟨6, 5907, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5907, 0, 4, #[1, 0, 0, 0, 0, 0
    ]⟩, ⟨6, 5907, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5907, 1, 1, #[0, 0, 1, 0, 0, 0]⟩]

theorem targetsMatch71 : canonicalTargetsOK (5907 : ActiveMask 4) targetPart71 = true := by
  rw [canonicalTargetsOK, ReplayCompact.Counts6.actionsOK125, compactKeysOfMask_grouped]
  decide +kernel

/-- Slice 71 of the target serialization, with a pattern for every listed key. -/
def certifiedPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart71, canonicalTargetsOK_sound (5907 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch71⟩

end EN.Certificate.ReplayGluingRows.Block013
