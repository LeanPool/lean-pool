/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # Boundary-sensitive bounds on the original certification family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Empty-mask source lengths are at most 180 periods. A label with an actual
left neighbour and an actual right neighbour uses the sharper interior bound.
The extracted marks use the same positioned literal family and roots as the run. -/
theorem rank_certification_source_lengths_of_boundary_bounds
    {m n s N interior : ℕ} (hn : 0 < n) (hs : 0 < s)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hBounds : RankPowerBoundaryBounds n s interior A) (j : Fin N) :
    (familyOcc ∅ j).2.1.length ≤ 180 * lengths j ∧
      ((∃ i, i ⋖ j) → (∃ k, j ⋖ k) → (familyOcc ∅ j).2.1.length ≤ interior * lengths j) := by
  have hstage := hFamily.stage ∅
  have hmem (i : Fin N) : i ∈ Finset.univ \ (∅ : Finset (Fin N)) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, Finset.notMem_empty i⟩
  have hmark (i : Fin N) : IsCountedRankMark n s A (familyOcc ∅ i) (familyRoots ∅ i) := by
    have hmax := hstage.maximal i (hmem i)
    rw [hFamily.source] at hmax
    obtain ⟨K, hfrac⟩ := hstage.fractional i (hmem i)
    refine ⟨hmax, hstage.relator i (hmem i), K, hfrac, ?_⟩
    rw [hstage.period_length i (hmem i)]
    exact (hFamily.original_bounds i).1
  have hjlen := hstage.period_length j (hmem j)
  constructor
  · apply le_of_not_gt
    intro hlarge
    obtain ⟨hmax, hrel, K, hfrac, _⟩ := hmark j
    have hroot := root_properties_of_pow_mem_relators n s hn hs (familyRoots ∅ j) hrel
    have hword := ((isMaximalRankOccurrence_iff n s A
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2).mp hmax).2.1
    apply hBounds.1
    refine (hasLargeRankPower_iff n s 180 A).mpr
      ⟨familyRoots ∅ j, hroot.1, hroot.2, hrel, K, (familyOcc ∅ j).2.1, hfrac.isInfix,
      ⟨(familyOcc ∅ j).1, (familyOcc ∅ j).2.2, hword.symm⟩, ?_⟩
    rw [hjlen]
    have hcast : ((180 * lengths j : ℕ) : ℚ) < ((familyOcc ∅ j).2.1.length : ℚ) :=
      Nat.cast_lt.mpr hlarge
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  · rintro ⟨i, hij⟩ ⟨k, hjk⟩
    rw [← hjlen]
    exact hBounds.2 (familyOcc ∅ j) (familyRoots ∅ j) (hmark j)
      ⟨familyOcc ∅ i, familyRoots ∅ i, hmark i, hFamily.ordered hij.lt⟩
      ⟨familyOcc ∅ k, familyRoots ∅ k, hmark k, hFamily.ordered hjk.lt⟩

end BurnsideX.Proof
