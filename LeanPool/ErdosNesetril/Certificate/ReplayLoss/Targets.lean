/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayLoss.Targets00

/-! Verify a component of the rational objective in the loss inequality. -/




@[expose] public section

namespace EN.Certificate.ReplayLoss

/-- The target keys grouped into the checked enumeration slices. -/
def targetParts :
    List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} := [certifiedPart0,
      certifiedPart1, certifiedPart2, certifiedPart3, certifiedPart4, certifiedPart5,
      certifiedPart6, certifiedPart7, certifiedPart8, certifiedPart9, certifiedPart10,
      certifiedPart11, certifiedPart12, certifiedPart13, certifiedPart14, certifiedPart15,
      certifiedPart16, certifiedPart17, certifiedPart18, certifiedPart19, certifiedPart20,
      certifiedPart21, certifiedPart22, certifiedPart23, certifiedPart24, certifiedPart25,
      certifiedPart26, certifiedPart27, certifiedPart28, certifiedPart29, certifiedPart30]

/-- The canonical keys against which the rows are compared. -/
def targets : Array PatternKey := #[
  ⟨2, 1, 0, 0, #[0, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 0, 0, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 0, 0, 1]⟩,
  ⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩,
  ⟨4, 13, 2, 3, #[0, 1, 0, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩,
  ⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 0, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 0, 1]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩,
  ⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩,
  ⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩,
  ⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩,
  ⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩,
  ⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩,
  ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩,
  ⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩,
  ⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩,
  ⟨4, 31, 1, 4, #[0, 0, 0, 0]⟩,
  ⟨4, 31, 1, 4, #[0, 0, 0, 1]⟩,
  ⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩,
  ⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩,
  ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩,
  ⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 0, 0]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 0, 1]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩,
  ⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩,
  ⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 58, 3, 5, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩,
  ⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩,
  ⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩,
  ⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩,
  ⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩,
  ⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩,
  ⟨6, 246, 4, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 700, 4, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1749, 4, 10, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1884, 8, 10, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩,
  ⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]⟩
]

theorem targetsMatch : targets.toList = targetParts.flatMap Subtype.val := by
  decide +kernel

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  have hmem := List.mem_flatMap.mp (targetsMatch ▸ hk)
  obtain ⟨part, _, hpart⟩ := hmem
  exact part.property k hpart

end EN.Certificate.ReplayLoss
