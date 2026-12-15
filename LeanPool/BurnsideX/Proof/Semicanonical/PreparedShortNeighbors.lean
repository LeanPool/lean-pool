/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedSingletonEffects
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerIrrelevantRows

/-! # Eligible neighbors of short occurrences in a prepared product -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The two effective neighbors of the sole short processed mark are
eligible and linked to it in the certified policy. -/
theorem prepared_short_has_linked_eligible_neighbors
    {m n s N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {sequence : ℕ → Bool} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words
      familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i) (hn : 491 ≤ n)
    (T : Finset (Fin N)) (hOriginal : ∀ k, cost k false false false ≤ (n : ℚ) / 2 + 92)
    (hUnique : ∀ i ∈ T, (signedOcc T i).2.1.length < 78 * lengths i →
      ∀ j ∈ T, (signedOcc T j).2.1.length < 78 * lengths j → i = j)
    (k : Fin N) (hk : k ∈ T) (hShort : (signedOcc T k).2.1.length < 78 * lengths k) :
    ∃ l ∈ T, ∃ q ∈ T, l ⋖ k ∧ k ⋖ q ∧ interacts l k ∧ interacts k q ∧
      78 * lengths l ≤ (signedOcc T l).2.1.length ∧
      78 * lengths q ≤ (signedOcc T q).2.1.length := by
  classical
  obtain ⟨l, hl, q, hq, hlk, hkq, hChangeL, hChangeR⟩ :=
    prepared_ineligible_processed_has_two_effective_neighbours
      hSigned hTables hE hn k (hOriginal k) T hk hShort
  have hL : ∀ i, i ⋖ k → (i ∈ T ↔ true = true) := fun i hi =>
    iff_of_true (hlk.unique_left hi ▸ hl) rfl
  have hR : ∀ i, k ⋖ i → (i ∈ T ↔ true = true) := fun i hi =>
    iff_of_true (hkq.unique_right hi ▸ hq) rfl
  have hMeasure := rank_certification_measure_of_mask hTables T k true true true
    (iff_of_true hk rfl) hL hR
  have hEraseL := rank_certification_measure_of_mask hTables (T.erase l) k false true true
    (iff_of_true (Finset.mem_erase.mpr ⟨hlk.ne.symm, hk⟩) rfl)
    (fun i hi => by
      rw [hi.unique_left hlk]
      simp only [Finset.notMem_erase, Bool.false_eq_true])
    (fun i hi => iff_of_true
      (Finset.mem_erase.mpr ⟨ne_of_gt (hlk.lt.trans hi.lt), (hR i hi).mpr rfl⟩) rfl)
  have hEraseR := rank_certification_measure_of_mask hTables (T.erase q) k true true false
    (iff_of_true (Finset.mem_erase.mpr ⟨hkq.ne, hk⟩) rfl)
    (fun i hi => iff_of_true
      (Finset.mem_erase.mpr ⟨ne_of_lt (hi.lt.trans hkq.lt), (hL i hi).mpr rfl⟩) rfl)
    (fun i hi => by
      rw [hi.unique_right hkq]
      simp only [Finset.notMem_erase, Bool.false_eq_true])
  have hLength (U : Finset (Fin N))
      (heq : ((signedOcc U k).2.1.length : ℚ) / (lengths k : ℚ) =
        ((signedOcc T k).2.1.length : ℚ) / (lengths k : ℚ)) :
      (signedOcc U k).2.1.length = (signedOcc T k).2.1.length := by
    have hd : (lengths k : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hTables.period_pos k))
    have h := congrArg (fun x : ℚ => x * (lengths k : ℚ)) heq
    apply (Nat.cast_inj (R := ℚ)).mp
    simpa only [div_mul_cancel₀ _ hd] using h
  have hIrrelevant := rank_winner_certified_irrelevant_rows hSigned hTables hPolicy
  have hInterL : interacts l k := by
    apply Classical.byContradiction
    intro hNone
    have hRow := hIrrelevant.1 k (fun i hi => hlk.unique_left hi ▸ hNone) true true true
    exact hChangeL (hLength (T.erase l) (hEraseL.trans (hRow.symm.trans hMeasure.symm)))
  have hInterR : interacts k q := by
    apply Classical.byContradiction
    intro hNone
    have hRow := hIrrelevant.2 k (fun i hi => hkq.unique_right hi ▸ hNone) true true true
    exact hChangeR (hLength (T.erase q) (hEraseR.trans (hRow.symm.trans hMeasure.symm)))
  refine ⟨l, hl, q, hq, hlk, hkq, hInterL, hInterR, ?_, ?_⟩
  · exact le_of_not_gt (fun h => hlk.ne (hUnique l hl h k hk hShort))
  · exact le_of_not_gt (fun h => hkq.ne (hUnique k hk hShort q hq h))

end BurnsideX.Proof
