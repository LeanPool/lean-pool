/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProcessedMeasureRows

/-! # The actual reserve at every processed mark of a complete signed family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The original source bound and complement diameter give more than
thirty-one periods in each actual processed occurrence, at EVERY corner.
No bound on the intermediate whole words is required. -/
theorem rank_certification_processed_reserve {m n s : ℕ}
    {A : FreeGroup (Fin m)} {N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (_hFamily : RankCertificationFamilyHypotheses m n s N A
      E
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ j : Fin N, (familyOcc ∅ j).2.1.length ≤ (n - 123) * lengths j)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      E
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots)
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 123 ≤ n) (T : Finset (Fin N)) (j : Fin N) (hj : j ∈ T) :
    31 * lengths j < (signedOcc T j).2.1.length := by
  classical
  have hrow := hTables.represents j false ∅ false false (Finset.empty_subset _)
    (by intro i hi; simp) (by intro i hi; simp)
  change ((signedOcc ∅ j).2.1.length : ℚ) / (lengths j : ℚ) =
    cost j false false false at hrow
  have hside := (hSigned.side ∅ j).unprocessed (by simp)
  have hsmall : cost j false false false ≤ (n : ℚ) - 123 := by
    rw [← hrow, hside.1]
    apply (div_le_iff₀ (by exact_mod_cast hTables.period_pos j :
      (0 : ℚ) < lengths j)).mpr
    have hboundQ : ((familyOcc ∅ j).2.1.length : ℚ) ≤
        (((n - 123) * lengths j : ℕ) : ℚ) := Nat.cast_le.mpr (hNarrow j)
    simpa only [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_ofNat] using hboundQ
  exact hTables.processed_length_gt_thirtyone j hsmall T hj

end BurnsideX.Proof
