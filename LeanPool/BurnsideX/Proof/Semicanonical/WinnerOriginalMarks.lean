/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWords
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerOutputInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationLabelIndex

/-! # The actual original mark and measure of a comparison label -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N →
      List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
      minimum corners)

include hData

/-- The original label is a maximal source occurrence with its supplied
aligned root. Its literal body divided by that root's length is exactly the
empty-mask measure, not merely an upper or lower estimate. -/
theorem RankWinnerComparisonDataHypotheses.original_mark (j : Fin N) :
    IsMaximalRankOccurrence n s A (familyOcc ∅ j).1
      (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 ∧
    (familyRoots ∅ j) ^ n ∈ relators n s ∧
    (familyRoots ∅ j).toWord.length = lengths j ∧
    (∃ K : ℕ, (familyOcc ∅ j).2.1 <+:
      (List.replicate K (familyRoots ∅ j).toWord).flatten) ∧
    78 * (familyRoots ∅ j).toWord.length ≤ (familyOcc ∅ j).2.1.length ∧
    ((familyOcc ∅ j).2.1.length : ℚ) /
      ((familyRoots ∅ j).toWord.length : ℚ) = cost j false false false := by
  classical
  have hj : j ∈ Finset.univ \ (∅ : Finset (Fin N)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.notMem_empty j⟩
  have hstage := hData.family.stage ∅
  have hmax := hstage.maximal j hj
  rw [hData.family.source] at hmax
  have hlen := hstage.period_length j hj
  have hmark := ((hData.signed.side ∅ j).unprocessed (Finset.notMem_empty j)).1
  have hrow := hData.tables.represents j false ∅ false false (by simp)
    (by intro i _; simp) (by intro i _; simp)
  simp only [Bool.false_eq_true, ite_false, hmark] at hrow
  refine ⟨hmax, hstage.relator j hj, hlen, hstage.fractional j hj, ?_, ?_⟩
  · simpa only [hlen] using (hData.family.original_bounds j).1
  · simpa only [hlen] using hrow

/-- A tall source row gives the strict literal measure bound at that SAME
position and supplied aligned root. -/
theorem RankWinnerComparisonDataHypotheses.original_mark_measure_gt
    (j : Fin N) (ρ : ℚ) (hρ : ρ < cost j false false false) :
    ρ * ((familyRoots ∅ j).toWord.length : ℚ) <
      ((familyOcc ∅ j).2.1.length : ℚ) := by
  obtain ⟨_, _, hlen, _, _, hrow⟩ := hData.original_mark j
  have hpositive : (0 : ℚ) < (familyRoots ∅ j).toWord.length := by
    rw [hlen]
    exact Nat.cast_pos.mpr (hData.tables.period_pos j)
  rw [← hrow] at hρ
  exact (lt_div_iff₀ hpositive).mp hρ

/-- A positioned eligible source mark identifies its unique original label
in any supplied complete comparison data, with the SAME aligned root, period
length and measure. This is the end-window enumeration bridge after physical
mark placement, before any assertion about other signed rows. -/
theorem RankWinnerComparisonDataHypotheses.label_of_source_mark
    (hn : 16 ≤ n) (M u T : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n s A M u T) (hb : b ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K b.toWord).flatten)
    (hlong : 78 * b.toWord.length ≤ u.length) :
    ∃ j : Fin N, familyOcc ∅ j = (M, u, T) ∧ familyRoots ∅ j = b ∧
      lengths j = b.toWord.length ∧ cost j false false false =
        (u.length : ℚ) / (b.toWord.length : ℚ) := by
  obtain ⟨j, hj, _hunique⟩ := exists_unique_rank_certification_label_index hn hData.family
    (M, u, T) b K hmax hb hu hlong
  obtain ⟨_, _, hlen, _, _, hrow⟩ := hData.original_mark j
  refine ⟨j, hj.1, hj.2, ?_, ?_⟩
  · rw [← hlen, hj.2]
  · simpa only [hj.1, hj.2] using hrow.symm
end

end BurnsideX.Proof
