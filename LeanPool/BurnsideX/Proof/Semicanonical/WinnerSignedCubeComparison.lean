/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonCubeInterface
public import LeanPool.BurnsideX.Proof.Turns.Measured

/-! # Marked complementary sides agree after comparing the unprocessed cube -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Equality of the actual unprocessed cube fixes every complementary mark
and aligned root. Correcting triangles and protected cores may differ; the
common raw complement and preceding-rank prefix injectivity remove that choice. -/
theorem rank_winner_signed_cube_eq_of_unprocessed_data (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (_hA : A ∈ canonicalWords n (s - 1)) (_hB : B ∈ canonicalWords n (s - 1))
    (_hsmallA : ¬HasLargeRankPower n s ((n : ℚ) - 123) A)
    (_hsmallB : ¬HasLargeRankPower n s ((n : ℚ) - 123) B)
    (_hsource : A = B ∨ IsRankTurnAtLeast n s 15 A B) (N M : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N))
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hOtherData : RankWinnerComparisonDataHypotheses m n s M B otherLengths otherCores
        otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners)
    (f : Fin N → Fin M) (hf : StrictMono f)
    (hlen : ∀ j, lengths j = otherLengths (f j))
    (hcube : ∀ T : Finset (Fin N), words T = otherWords (T.image f) ∧
      ∀ j, j ∉ T → familyOcc T j = otherFamilyOcc (T.image f) (f j) ∧
        familyRoots T j = otherFamilyRoots (T.image f) (f j)) :
    ∀ (T : Finset (Fin N)) (j : Fin N),
      signedOcc T j = otherSignedOcc (T.image f) (f j) ∧
        signedRoots T j = otherSignedRoots (T.image f) (f j) := by
  classical
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hnot (T : Finset (Fin N)) (j : Fin N) (hj : j ∉ T) : f j ∉ T.image f := by
    intro hmem
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hmem
    exact hj (hf.injective hkj ▸ hk)
  intro T j
  by_cases hj : j ∈ T
  · have hj' : f j ∈ T.image f := Finset.mem_image_of_mem f hj
    obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hOld⟩ := hData.signed.processed_diagram T j hj
    obtain ⟨p', d₁', d₂', d₃', e', middle', tail', hNew⟩ :=
      hOtherData.signed.processed_diagram (T.image f) (f j) hj'
    have hmask : (T.erase j).image f = (T.image f).erase (f j) :=
      Finset.image_erase hf.injective T j
    have hsource := (hcube (T.erase j)).2 j (Finset.notMem_erase j T)
    rw [← hmask, ← hsource.1, ← hsource.2, ← (hcube T).1, ← hlen j] at hNew
    let a := familyRoots (T.erase j) j
    let u := (familyOcc (T.erase j) j).2.1
    have hjActive : j ∈ Finset.univ \ T.erase j :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.notMem_erase j T⟩
    have hstage := hData.family.stage (T.erase j)
    have ha : a ^ n ∈ relators n s := hstage.relator j hjActive
    have halength : a.toWord.length = lengths j := hstage.period_length j hjActive
    have hainv : a⁻¹ ^ n ∈ relators n s := by
      simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega)
        hprevCore (a ^ n) ha
    have hacyc := (root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha).2
    obtain ⟨K, hperiod⟩ := hstage.fractional j hjActive
    have hupper : u.length ≤ (n - 46) * a.toWord.length :=
      hstage.upper_le_n_sub_fortysix hjActive
    obtain ⟨hprefix, hlength⟩ := complement_prefix_and_length a hacyc n u K hperiod
      (hupper.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46)))
      ((a ^ n)⁻¹ * FreeGroup.mk u) rfl
    have hsplit : (n - 46) * a.toWord.length + 46 * a.toWord.length = n * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
    have hlong : 46 * a⁻¹.toWord.length ≤ ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length := by
      simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
      omega
    exact rank_complement_witness_data_eq m n hm hn hbound s (by omega) hprevCore
      a⁻¹ hainv (familyOcc (T.erase j) j).1 ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      n hprefix hlong (words T) (hData.family.stage T).canonical
      p d₁ d₂ d₃ e (signedRoots T j) p' d₁' d₂' d₃' e' (otherSignedRoots (T.image f) (f j))
      middle tail middle' tail' (signedOcc T j) (otherSignedOcc (T.image f) (f j))
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, halength] using hOld)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, halength] using hNew)
  · have hOld := (hData.signed.side T j).unprocessed hj
    have hNew := (hOtherData.signed.side (T.image f) (f j)).unprocessed (hnot T j hj)
    exact ⟨hOld.1.trans (((hcube T).2 j hj).1.trans hNew.1.symm),
      hOld.2.trans (((hcube T).2 j hj).2.trans hNew.2.symm)⟩

end BurnsideX.Proof
