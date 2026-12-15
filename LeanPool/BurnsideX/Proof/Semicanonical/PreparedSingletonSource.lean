/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerPreparedBaseCube
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerMaskBound
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMarginalSides

/-! # Bounds on the source of an ineligible processed occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A processed label whose actual side is ineligible had an oversized
original row. The bound applies at any choice of neighbours. -/
theorem rank_ineligible_processed_original_gt
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (base : Finset (Fin N)) (j : Fin N) (hj : j ∈ base)
    (hShort : (signedOcc base j).2.1.length < 78 * lengths j) :
    ∀ l q, (n : ℚ) - 169 < cost j l false q := by
  obtain ⟨l, q, hrow⟩ := hTables.exists_row_at_corner base j
  simp only [hj, ite_true] at hrow
  have hpos : (0 : ℚ) < lengths j := Nat.cast_pos.mpr (hTables.period_pos j)
  have hsmall : cost j l true q < 78 := by
    rw [← hrow]
    apply (div_lt_iff₀ hpos).mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr hShort
  exact (rank_certification_marginal_side_bounds hTables j l true q hsmall).2

/-- Completing the unique oversized original gives a narrow source for a
fresh winner run. Every other original is at most `n - 169`, so the single
other-label toggle still leaves it below `n - 138`. The exceptional side
itself is below 199 by the actual complementary-row budget. -/
theorem rank_prepared_singleton_source_bounded
    {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (e : Fin N)
    (hUniqueLarge : ∀ i j, (n : ℚ) - 169 < cost i false false false →
      (n : ℚ) - 169 < cost j false false false → i = j)
    (hLarge : (n : ℚ) - 169 < cost e false false false) :
    ¬ HasLargeRankPower n r ((n : ℚ) - 123) (words {e}) := by
  have ratLe {p q : ℕ} (hpq : p ≤ q) : (p : ℚ) ≤ (q : ℚ) := Nat.cast_le.mpr hpq
  have h140 : (140 : ℚ) ≤ (n : ℚ) - 123 := by
    apply (le_sub_iff_add_le).mpr
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      ratLe (show 140 + 123 ≤ n from (Nat.le_add_right 263 228).trans hbound)
  apply not_hasLargeRankPower_of_signed_bounds hCert hSigned hm hn hbound hr hprev {e} _ h140
  intro j
  have hpos : (0 : ℚ) < lengths j := Nat.cast_pos.mpr (hTables.period_pos j)
  apply (div_le_iff₀ hpos).mp
  by_cases hje : j = e
  · subst j
    have hSingleton := rank_certification_measure_of_mask hTables {e} e false true false
      (by simp only [Finset.mem_singleton_self])
      (fun i hi => by simp only [Finset.mem_singleton, Bool.false_eq_true, iff_false]; exact hi.ne)
      (fun i hi => by simp only [Finset.mem_singleton, Bool.false_eq_true, iff_false]; exact
          hi.ne.symm)
    rw [hSingleton]
    have hbudget := (hTables.complement_budget e false false).2
    have hsum := (add_lt_add_left hLarge (cost e false true false)).trans hbudget
    have h199 : (169 : ℚ) + 30 = 199 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        congrArg (fun t : ℕ => (t : ℚ)) (show 169 + 30 = 199 from rfl)
    have hSmall : cost e false true false < 199 := by
      apply lt_of_add_lt_add_left (a := (n : ℚ) - 169)
      rw [← h199, ← add_assoc, sub_add_cancel]
      exact hsum
    apply hSmall.le.trans
    apply (le_sub_iff_add_le).mpr
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      ratLe (show 199 + 123 ≤ n from (Nat.le_add_right 322 169).trans hbound)
  · have hEmpty := rank_certification_measure_of_mask hTables ∅ j false false false
      (by simp only [Finset.notMem_empty, Bool.false_eq_true])
      (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
      (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
    have hMove := (rank_certification_signed_toggle_measure_bounds hSigned hTables ∅ e j
        (Ne.symm hje)).2
    simp only [Finset.notMem_empty, ite_false, Finset.insert_empty, hEmpty] at hMove
    have hOriginal : cost j false false false ≤ (n : ℚ) - 169 :=
      le_of_not_gt (fun hLargeJ => hje (hUniqueLarge j e hLargeJ hLarge))
    have h169 : (138 : ℚ) + 31 = 169 := (Nat.cast_add 138 31).symm
    have hcap : cost j false false false + 31 ≤ (n : ℚ) - 138 := by
      calc
        _ ≤ ((n : ℚ) - 169) + 31 := add_le_add hOriginal le_rfl
        _ = (n : ℚ) - 138 := by rw [← h169, sub_add_eq_sub_sub, sub_add_cancel]
    exact ((hMove.le.trans hcap).trans
      (sub_le_sub_left (ratLe (Nat.le_add_right 123 15)) (n : ℚ)))

end BurnsideX.Proof
