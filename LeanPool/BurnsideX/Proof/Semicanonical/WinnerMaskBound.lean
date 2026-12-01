/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCoverage
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerMaskAdmissibility
public import LeanPool.BurnsideX.Proof.Turns.LargeOccurrence

/-! # The complete winner-mask word satisfies the sharp semicanonical bound -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
  {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight :
    Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hCert hSigned

/-- Coverage promotes bounds on the stored signed labels to a bound on all
fractional rank powers of the whole output word. The threshold is at least
140 so every possible offending maximal occurrence is covered. -/
theorem not_hasLargeRankPower_of_signed_bounds
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (T : Finset (Fin N)) (threshold : ℚ) (hthreshold : 140 ≤ threshold)
    (hbounded : ∀ j : Fin N, ((signedOcc T j).2.1.length : ℚ) ≤ threshold * (lengths j : ℚ)) :
    ¬HasLargeRankPower n r threshold (words T) := by
  intro hlarge
  obtain ⟨L, u, R, c, K, hmax, hc, hperiod, hmeasure⟩ :=
    hlarge.exists_maximal_occurrence m n hm hn hbound r hr hprev threshold
      ((by norm_num : (16 : ℚ) ≤ 140).trans hthreshold) (words T)
  have hlarge140 : (140 : ℚ) * (c.toWord.length : ℚ) < (u.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg _)).trans_lt hmeasure
  have hlong : 140 * c.toWord.length ≤ u.length := by exact_mod_cast hlarge140.le
  obtain ⟨j, hmark, hroot⟩ := exists_rank_certification_label_of_large_output
    hCert hSigned hm hn hbound hr hprev T c hc L u R K hmax hperiod ((Nat.mul_le_mul_right _
        (Nat.le_succ 139)).trans hlong)
  have hlength := (hSigned.side T j).period_length
  rw [hroot] at hlength
  have hsmall : (u.length : ℚ) ≤ threshold * (c.toWord.length : ℚ) := by
    simpa only [hmark, ← hlength] using hbounded j
  exact (not_lt_of_ge hsmall) hmeasure

/-- The actual winner-mask word has the natural-half bound. Certified
neighbour rules prove admissibility of the actual opposite candidate, finite
profile minima give every signed bound, and coverage rules out every other
large output occurrence. Tie choices may use the paper's six-word rule. -/
theorem not_hasLargeRankPower_of_winner_mask
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hleft : ∀ j i, i ⋖ j → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedLeft j own)
    (hright : ∀ j i, j ⋖ i → ∀ own,
      (∃ l q l' q', cost i l own q ≤ cost i l' (!own) q') → allowedRight j own)
    (hleftBoundary : ∀ j, (∀ i, ¬i ⋖ j) → ∀ own, allowedLeft j own)
    (hrightBoundary : ∀ j, (∀ i, ¬j ⋖ i) → ∀ own, allowedRight j own)
    (minimum : Fin N → Bool → Bool × Bool)
    (hmin : ∀ j own (p : Bool × Bool), allowedLeft j p.1 ∧ allowedRight j p.2 →
      cost j (minimum j own).1 own (minimum j own).2 ≤ cost j p.1 own p.2)
    (choice : ℕ → Bool)
    (hwinner : ∀ j : Fin N,
      cost j (minimum j (choice j.val)).1 (choice j.val) (minimum j (choice j.val)).2 ≤
        cost j (minimum j (!(choice j.val))).1 (!(choice j.val)) (minimum j (!(choice j.val))).2) :
    ¬HasLargeRankPower n r (((n / 2 : ℕ) : ℚ) + 46)
      (words (Finset.univ.filter (fun i : Fin N => choice i.val = true))) := by
  have htracked := rank_winner_mask_tracked_measure_lt_natural_half hTables
    ((Nat.le_add_right 30 461).trans hbound) allowedLeft allowedRight
    hleft hright hleftBoundary hrightBoundary minimum hmin choice hwinner
  have hhalf : 140 ≤ n / 2 := (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr
    ((Nat.le_add_right 280 211).trans hbound)
  have hthreshold : (140 : ℚ) ≤ ((n / 2 : ℕ) : ℚ) + 46 :=
    (Nat.cast_le.mpr hhalf).trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℚ) 46))
  apply not_hasLargeRankPower_of_signed_bounds hCert hSigned hm hn hbound hr hprev
    (Finset.univ.filter (fun i : Fin N => choice i.val = true)) (((n / 2 : ℕ) : ℚ) + 46) hthreshold
  intro j
  exact (div_le_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j) : (0 : ℚ) < lengths j)).mp (htracked
      j).le

end

end BurnsideX.Proof
