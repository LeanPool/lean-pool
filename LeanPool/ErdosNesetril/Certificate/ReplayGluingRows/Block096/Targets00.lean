/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum3

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 96. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block096.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block096


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[3, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[3, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block096
end

/- EN.Certificate.ReplayGluingRows.Block097.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block097


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block097
end

/- EN.Certificate.ReplayGluingRows.Block101.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block101


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[2, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[2, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block101
end

/- EN.Certificate.ReplayGluingRows.Block103.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block103


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block103
end

/- EN.Certificate.ReplayGluingRows.Block295.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block295


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[4, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[4, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block295
end

/- EN.Certificate.ReplayGluingRows.Block296.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block296


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block296
end

/- EN.Certificate.ReplayGluingRows.Block301.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block301


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[3, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[3, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block301
end

/- EN.Certificate.ReplayGluingRows.Block302.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block302


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[2, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[2, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block302
end

/- EN.Certificate.ReplayGluingRows.Block304.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block304


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block304
end

/- EN.Certificate.ReplayGluingRows.Block307.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block307


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[1, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block307
end

/- EN.Certificate.ReplayGluingRows.Block317.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block317


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[2, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[2, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block317
end

/- EN.Certificate.ReplayGluingRows.Block318.Targets00 -/
section
namespace EN.Certificate.ReplayGluingRows.Block318


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨3, 3, 0, 1, #[2, 0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (3 : ActiveMask 1) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨3, 7, 0, 1, #[2, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (7 : ActiveMask 1) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ targetsMatch1⟩

end EN.Certificate.ReplayGluingRows.Block318
end
