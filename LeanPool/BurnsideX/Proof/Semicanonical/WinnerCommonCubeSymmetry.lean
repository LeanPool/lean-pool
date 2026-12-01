/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonCubeInterface

/-! # Reverse the SAME actual marked comparison, including its base face -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

theorem RankWinnerMarkedCubeComparisonHypotheses.symm
    {m N M K : ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)}
    (h : RankWinnerMarkedCubeComparisonHypotheses m N M K words otherWords
      signedOcc otherSignedOcc signedRoots otherSignedRoots lengths otherLengths
      cost otherCost oldIndex newIndex baseNew) :
    ∃ baseOld : Finset (Fin N),
      RankWinnerMarkedCubeComparisonHypotheses m M N K otherWords words
        otherSignedOcc signedOcc otherSignedRoots signedRoots otherLengths lengths
        otherCost cost newIndex oldIndex baseOld ∧
      ∀ j, oldIndex j ∈ baseOld ↔ newIndex j ∈ baseNew := by
  classical
  rcases h.base_face with hempty | ⟨k, hbase⟩
  · refine ⟨∅, {
      old_order := h.new_order
      new_order := h.old_order
      base_face := Or.inl rfl
      corner_words := ?_
      marks := ?_
      roots := ?_
      periods := fun j => (h.periods j).symm
      old_marginal := h.new_marginal
      new_marginal := h.old_marginal }, ?_⟩
    · intro T
      simpa [hempty, Finset.symmDiff_def] using (h.corner_words T).symm
    · intro T j
      simpa [hempty, Finset.symmDiff_def] using (h.marks T j).symm
    · intro T j
      simpa [hempty, Finset.symmDiff_def] using (h.roots T j).symm
    · intro j
      simp only [hempty, Finset.notMem_empty, iff_self]
  · have hOldImage (T : Finset (Fin K)) : ({k} ∆ T).image oldIndex =
        {oldIndex k} ∆ T.image oldIndex := by
      rw [Finset.image_symmDiff _ _ h.old_order.injective, Finset.image_singleton]
    have hNewImage (T : Finset (Fin K)) : ({k} ∆ T).image newIndex =
        {newIndex k} ∆ T.image newIndex := by
      rw [Finset.image_symmDiff _ _ h.new_order.injective, Finset.image_singleton]
    refine ⟨{oldIndex k}, {
      old_order := h.new_order
      new_order := h.old_order
      base_face := Or.inr ⟨k, rfl⟩
      corner_words := ?_
      marks := ?_
      roots := ?_
      periods := fun j => (h.periods j).symm
      old_marginal := h.new_marginal
      new_marginal := h.old_marginal }, ?_⟩
    · intro T
      simpa only [hbase, hOldImage T, hNewImage T, symmDiff_symmDiff_cancel_left] using
        (h.corner_words ({k} ∆ T)).symm
    · intro T j
      simpa only [hbase, hOldImage T, hNewImage T, symmDiff_symmDiff_cancel_left] using
        (h.marks ({k} ∆ T) j).symm
    · intro T j
      simpa only [hbase, hOldImage T, hNewImage T, symmDiff_symmDiff_cancel_left] using
        (h.roots ({k} ∆ T) j).symm
    · intro j
      simp only [hbase, Finset.mem_singleton]
      exact ⟨fun heq => congrArg newIndex (h.old_order.injective heq),
        fun heq => congrArg oldIndex (h.new_order.injective heq)⟩

end BurnsideX.Proof
