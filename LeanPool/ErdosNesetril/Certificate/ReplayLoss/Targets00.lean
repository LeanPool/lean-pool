/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum4
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6

/-! Verify a component of the rational objective in the loss inequality. -/

@[expose] public section

/- EN.Certificate.ReplayLoss.Targets00 -/
section
namespace EN.Certificate.ReplayLoss


/-- Slice 0 of the finite list of target pattern keys. -/
def targetPart0 : List PatternKey := [⟨2, 1, 0, 0, #[0, 0]⟩]

theorem targetsMatch0 : canonicalTargetsOK (1 : ActiveMask 0) targetPart0 = true := by
  decide +kernel

/-- Slice 0 of the target serialization, with a pattern for every listed key. -/
def certifiedPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart0, canonicalTargetsOK_sound (1 : ActiveMask 0)
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) _ targetsMatch0⟩

/-- Slice 1 of the finite list of target pattern keys. -/
def targetPart1 : List PatternKey := [⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩, ⟨4, 13, 2, 3, #[0, 0, 0, 1]
    ⟩, ⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, ⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩, ⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩,
    ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩]

theorem targetsMatch1 : canonicalTargetsOK (13 : ActiveMask 2) targetPart1 = true := by
  decide +kernel

/-- Slice 1 of the target serialization, with a pattern for every listed key. -/
def certifiedPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart1, canonicalTargetsOK_sound (13 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch1⟩

/-- Slice 2 of the finite list of target pattern keys. -/
def targetPart2 : List PatternKey := [⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 0, 1]
    ⟩, ⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩,
    ⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, ⟨
    4, 15, 2, 3, #[2, 0, 0, 0]⟩]

theorem targetsMatch2 : canonicalTargetsOK (15 : ActiveMask 2) targetPart2 = true := by
  decide +kernel

/-- Slice 2 of the target serialization, with a pattern for every listed key. -/
def certifiedPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart2, canonicalTargetsOK_sound (15 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch2⟩

/-- Slice 3 of the finite list of target pattern keys. -/
def targetPart3 : List PatternKey := [⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 1]
    ⟩, ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, ⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩]

theorem targetsMatch3 : canonicalTargetsOK (30 : ActiveMask 2) targetPart3 = true := by
  decide +kernel

/-- Slice 3 of the target serialization, with a pattern for every listed key. -/
def certifiedPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart3, canonicalTargetsOK_sound (30 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch3⟩

/-- Slice 4 of the finite list of target pattern keys. -/
def targetPart4 : List PatternKey := [⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 1]
    ⟩, ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩,
    ⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩]

theorem targetsMatch4 : canonicalTargetsOK (31 : ActiveMask 2) targetPart4 = true := by
  decide +kernel

/-- Slice 4 of the target serialization, with a pattern for every listed key. -/
def certifiedPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart4, canonicalTargetsOK_sound (31 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch4⟩

/-- Slice 5 of the finite list of target pattern keys. -/
def targetPart5 : List PatternKey := [⟨4, 63, 0, 5, #[0, 0, 0, 0]⟩, ⟨4, 63, 0, 5, #[0, 0, 0, 1]
    ⟩, ⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, ⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩]

theorem targetsMatch5 : canonicalTargetsOK (63 : ActiveMask 2) targetPart5 = true := by
  decide +kernel

/-- Slice 5 of the target serialization, with a pattern for every listed key. -/
def certifiedPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart5, canonicalTargetsOK_sound (63 : ActiveMask 2)
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) _ targetsMatch5⟩

/-- Slice 6 of the finite list of target pattern keys. -/
def targetPart6 : List PatternKey := [⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, ⟨5, 58, 3, 5, #[0, 0, 0,
    0, 1]⟩, ⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩]

theorem targetsMatch6 : canonicalTargetsOK (58 : ActiveMask 3) targetPart6 = true := by
  decide +kernel

/-- Slice 6 of the target serialization, with a pattern for every listed key. -/
def certifiedPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart6, canonicalTargetsOK_sound (58 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch6⟩

/-- Slice 7 of the finite list of target pattern keys. -/
def targetPart7 : List PatternKey := [⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 185, 3, 7, #[0, 0,
    0, 0, 1]⟩, ⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩]

theorem targetsMatch7 : canonicalTargetsOK (185 : ActiveMask 3) targetPart7 = true := by
  decide +kernel

/-- Slice 7 of the target serialization, with a pattern for every listed key. -/
def certifiedPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart7, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch7⟩

end EN.Certificate.ReplayLoss
end

/- EN.Certificate.ReplayLoss.Targets01 -/
section
namespace EN.Certificate.ReplayLoss


/-- Slice 8 of the finite list of target pattern keys. -/
def targetPart8 : List PatternKey := [⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩, ⟨5, 207, 6, 7, #[0, 0,
    0, 0, 1]⟩]

theorem targetsMatch8 : canonicalTargetsOK (207 : ActiveMask 3) targetPart8 = true := by
  decide +kernel

/-- Slice 8 of the target serialization, with a pattern for every listed key. -/
def certifiedPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart8, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ targetsMatch8⟩

/-- Slice 9 of the finite list of target pattern keys. -/
def targetPart9 : List PatternKey := [⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch9 : canonicalTargetsOK (246 : ActiveMask 4) targetPart9 = true := by
  decide +kernel

/-- Slice 9 of the target serialization, with a pattern for every listed key. -/
def certifiedPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart9, canonicalTargetsOK_sound (246 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch9⟩

/-- Slice 10 of the finite list of target pattern keys. -/
def targetPart10 : List PatternKey := [⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch10 : canonicalTargetsOK (700 : ActiveMask 4) targetPart10 = true := by
  decide +kernel

/-- Slice 10 of the target serialization, with a pattern for every listed key. -/
def certifiedPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart10, canonicalTargetsOK_sound (700 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch10⟩

/-- Slice 11 of the finite list of target pattern keys. -/
def targetPart11 : List PatternKey := [⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch11 : canonicalTargetsOK (758 : ActiveMask 4) targetPart11 = true := by
  decide +kernel

/-- Slice 11 of the target serialization, with a pattern for every listed key. -/
def certifiedPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart11, canonicalTargetsOK_sound (758 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch11⟩

/-- Slice 12 of the finite list of target pattern keys. -/
def targetPart12 : List PatternKey := [⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch12 : canonicalTargetsOK (762 : ActiveMask 4) targetPart12 = true := by
  decide +kernel

/-- Slice 12 of the target serialization, with a pattern for every listed key. -/
def certifiedPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart12, canonicalTargetsOK_sound (762 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch12⟩

/-- Slice 13 of the finite list of target pattern keys. -/
def targetPart13 : List PatternKey := [⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch13 : canonicalTargetsOK (1749 : ActiveMask 4) targetPart13 = true := by
  decide +kernel

/-- Slice 13 of the target serialization, with a pattern for every listed key. -/
def certifiedPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart13, canonicalTargetsOK_sound (1749 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch13⟩

/-- Slice 14 of the finite list of target pattern keys. -/
def targetPart14 : List PatternKey := [⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch14 : canonicalTargetsOK (1781 : ActiveMask 4) targetPart14 = true := by
  decide +kernel

/-- Slice 14 of the target serialization, with a pattern for every listed key. -/
def certifiedPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart14, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch14⟩

/-- Slice 15 of the finite list of target pattern keys. -/
def targetPart15 : List PatternKey := [⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch15 : canonicalTargetsOK (1788 : ActiveMask 4) targetPart15 = true := by
  decide +kernel

/-- Slice 15 of the target serialization, with a pattern for every listed key. -/
def certifiedPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart15, canonicalTargetsOK_sound (1788 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch15⟩

end EN.Certificate.ReplayLoss
end

/- EN.Certificate.ReplayLoss.Targets02 -/
section
namespace EN.Certificate.ReplayLoss


/-- Slice 16 of the finite list of target pattern keys. -/
def targetPart16 : List PatternKey := [⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch16 : canonicalTargetsOK (1880 : ActiveMask 4) targetPart16 = true := by
  decide +kernel

/-- Slice 16 of the target serialization, with a pattern for every listed key. -/
def certifiedPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart16, canonicalTargetsOK_sound (1880 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch16⟩

/-- Slice 17 of the finite list of target pattern keys. -/
def targetPart17 : List PatternKey := [⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch17 : canonicalTargetsOK (1881 : ActiveMask 4) targetPart17 = true := by
  decide +kernel

/-- Slice 17 of the target serialization, with a pattern for every listed key. -/
def certifiedPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart17, canonicalTargetsOK_sound (1881 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch17⟩

/-- Slice 18 of the finite list of target pattern keys. -/
def targetPart18 : List PatternKey := [⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch18 : canonicalTargetsOK (1883 : ActiveMask 4) targetPart18 = true := by
  decide +kernel

/-- Slice 18 of the target serialization, with a pattern for every listed key. -/
def certifiedPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart18, canonicalTargetsOK_sound (1883 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch18⟩

/-- Slice 19 of the finite list of target pattern keys. -/
def targetPart19 : List PatternKey := [⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch19 : canonicalTargetsOK (1884 : ActiveMask 4) targetPart19 = true := by
  decide +kernel

/-- Slice 19 of the target serialization, with a pattern for every listed key. -/
def certifiedPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart19, canonicalTargetsOK_sound (1884 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch19⟩

/-- Slice 20 of the finite list of target pattern keys. -/
def targetPart20 : List PatternKey := [⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch20 : canonicalTargetsOK (1885 : ActiveMask 4) targetPart20 = true := by
  decide +kernel

/-- Slice 20 of the target serialization, with a pattern for every listed key. -/
def certifiedPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart20, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch20⟩

/-- Slice 21 of the finite list of target pattern keys. -/
def targetPart21 : List PatternKey := [⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch21 : canonicalTargetsOK (1887 : ActiveMask 4) targetPart21 = true := by
  decide +kernel

/-- Slice 21 of the target serialization, with a pattern for every listed key. -/
def certifiedPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart21, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch21⟩

/-- Slice 22 of the finite list of target pattern keys. -/
def targetPart22 : List PatternKey := [⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch22 : canonicalTargetsOK (5875 : ActiveMask 4) targetPart22 = true := by
  decide +kernel

/-- Slice 22 of the target serialization, with a pattern for every listed key. -/
def certifiedPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart22, canonicalTargetsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch22⟩

/-- Slice 23 of the finite list of target pattern keys. -/
def targetPart23 : List PatternKey := [⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch23 : canonicalTargetsOK (5941 : ActiveMask 4) targetPart23 = true := by
  decide +kernel

/-- Slice 23 of the target serialization, with a pattern for every listed key. -/
def certifiedPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart23, canonicalTargetsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch23⟩

end EN.Certificate.ReplayLoss
end

/- EN.Certificate.ReplayLoss.Targets03 -/
section
namespace EN.Certificate.ReplayLoss


/-- Slice 24 of the finite list of target pattern keys. -/
def targetPart24 : List PatternKey := [⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch24 : canonicalTargetsOK (5943 : ActiveMask 4) targetPart24 = true := by
  decide +kernel

/-- Slice 24 of the target serialization, with a pattern for every listed key. -/
def certifiedPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart24, canonicalTargetsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch24⟩

/-- Slice 25 of the finite list of target pattern keys. -/
def targetPart25 : List PatternKey := [⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch25 : canonicalTargetsOK (5948 : ActiveMask 4) targetPart25 = true := by
  decide +kernel

/-- Slice 25 of the target serialization, with a pattern for every listed key. -/
def certifiedPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart25, canonicalTargetsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch25⟩

/-- Slice 26 of the finite list of target pattern keys. -/
def targetPart26 : List PatternKey := [⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch26 : canonicalTargetsOK (5949 : ActiveMask 4) targetPart26 = true := by
  decide +kernel

/-- Slice 26 of the target serialization, with a pattern for every listed key. -/
def certifiedPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart26, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch26⟩

/-- Slice 27 of the finite list of target pattern keys. -/
def targetPart27 : List PatternKey := [⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch27 : canonicalTargetsOK (5950 : ActiveMask 4) targetPart27 = true := by
  decide +kernel

/-- Slice 27 of the target serialization, with a pattern for every listed key. -/
def certifiedPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart27, canonicalTargetsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch27⟩

/-- Slice 28 of the finite list of target pattern keys. -/
def targetPart28 : List PatternKey := [⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch28 : canonicalTargetsOK (5951 : ActiveMask 4) targetPart28 = true := by
  decide +kernel

/-- Slice 28 of the target serialization, with a pattern for every listed key. -/
def certifiedPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart28, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch28⟩

/-- Slice 29 of the finite list of target pattern keys. -/
def targetPart29 : List PatternKey := [⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch29 : canonicalTargetsOK (6654 : ActiveMask 4) targetPart29 = true := by
  decide +kernel

/-- Slice 29 of the target serialization, with a pattern for every listed key. -/
def certifiedPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart29, canonicalTargetsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch29⟩

/-- Slice 30 of the finite list of target pattern keys. -/
def targetPart30 : List PatternKey := [⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem targetsMatch30 : canonicalTargetsOK (6655 : ActiveMask 4) targetPart30 = true := by
  decide +kernel

/-- Slice 30 of the target serialization, with a pattern for every listed key. -/
def certifiedPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨targetPart30, canonicalTargetsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ targetsMatch30⟩

end EN.Certificate.ReplayLoss
end
