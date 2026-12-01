/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMeasureInterface

/-! # Strict one-turn bounds for any prescribed signed side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hSigned

/-- Toggling any other label changes the literal body length of a signed
side by strictly fewer than thirty-one periods. For an erased label, use
the proved forward face from its erased corner and reverse the inequalities. -/
theorem rank_certification_signed_toggle_length_bounds
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) :
    (signedOcc T j).2.1.length <
        (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length + 31 * lengths j ∧
      (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length <
        (signedOcc T j).2.1.length + 31 * lengths j := by
  by_cases hi : i ∈ T
  · have hface := hSigned.face (T.erase i) i (Finset.notMem_erase i T) j hne.symm
    simpa only [ite_eq_left hi, Finset.insert_erase hi] using
      And.intro hface.length_upper_change hface.length_lower_change
  · have hface := hSigned.face T i hi j hne.symm
    simpa only [ite_eq_right hi] using And.intro hface.length_lower_change hface.length_upper_change

/-- The same actual-toggle estimate in fractional measure, using the
proved positivity of the fixed period length. -/
theorem rank_certification_signed_toggle_measure_bounds
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) :
    ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) <
        ((signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length : ℚ) /
          (lengths j : ℚ) + 31 ∧
      ((signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length : ℚ) /
          (lengths j : ℚ) < ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) + 31 := by
  have hlength := rank_certification_signed_toggle_length_bounds hSigned T i j hne
  have hlow : ((signedOcc T j).2.1.length : ℚ) <
      ((signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length : ℚ) +
        31 * (lengths j : ℚ) := by exact_mod_cast hlength.1
  have hhigh : ((signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length : ℚ) <
      ((signedOcc T j).2.1.length : ℚ) + 31 * (lengths j : ℚ) := by exact_mod_cast hlength.2
  have hpos : (0 : ℚ) < lengths j := Nat.cast_pos.mpr (hTables.period_pos j)
  constructor
  · apply (div_lt_iff₀ hpos).mpr
    simpa only [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)] using hlow
  · apply (div_lt_iff₀ hpos).mpr
    simpa only [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)] using hhigh

/-- If an actual other-label turn raises a side above a threshold, its
measure before that turn was already strictly above threshold minus 31. -/
theorem rank_certification_measure_gt_threshold_sub_thirtyone_of_toggle
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j) (threshold : ℚ)
    (hafter : threshold <
      ((signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length : ℚ) /
        (lengths j : ℚ)) :
    threshold - 31 < ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) := by
  have hchange := (rank_certification_signed_toggle_measure_bounds hSigned hTables T i j hne).2
  linarith only [hchange, hafter]

end

end BurnsideX.Proof
