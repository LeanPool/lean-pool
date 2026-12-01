/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness

/-! # Same opposite marks for two actual unprocessed sides -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_signed_complement_data_eq_of_two_unprocessed_sides {m n r N M : ℕ}
    {E : Fin N → Fin N → Prop} {otherE : Fin M → Fin M → Prop}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hother : RankCertificationSignedFamilyHypotheses m n r M otherE otherLengths otherWords
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (hupper : ∀ T i, i ∉ T → (familyOcc T i).2.1.length ≤
      (n - 46) * (familyRoots T i).toWord.length)
    (_hotherUpper : ∀ T i, i ∉ T → (otherFamilyOcc T i).2.1.length ≤
      (n - 46) * (otherFamilyRoots T i).toWord.length)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (T : Finset (Fin N)) (S : Finset (Fin M)) (i : Fin N) (j : Fin M)
    (_hword : words T = otherWords S)
    (hmark : signedOcc T i = otherSignedOcc S j)
    (hroot : signedRoots T i = otherSignedRoots S j)
    (hi : i ∉ T) (hj : j ∉ S) :
    signedOcc (if i ∈ T then T.erase i else insert i T) i =
        otherSignedOcc (if j ∈ S then S.erase j else insert j S) j ∧
      signedRoots (if i ∈ T then T.erase i else insert i T) i =
        otherSignedRoots (if j ∈ S then S.erase j else insert j S) j := by
  have hside := h.side T i
  have hotherSide := hother.side S j
  have horig := hside.unprocessed hi
  have hotherOrig := hotherSide.unprocessed hj
  have hB : words (insert i T) = otherWords (insert j S) := by
    calc
      _ = rankCanonicalForm n (r - 1)
          (FreeGroup.mk (signedOcc T i).1 * (signedRoots T i ^ n)⁻¹ *
            FreeGroup.mk (signedOcc T i).2.1 * FreeGroup.mk (signedOcc T i).2.2) := by
        simpa only [ite_eq_right hi] using hside.output
      _ = rankCanonicalForm n (r - 1)
          (FreeGroup.mk (otherSignedOcc S j).1 * (otherSignedRoots S j ^ n)⁻¹ *
            FreeGroup.mk (otherSignedOcc S j).2.1 * FreeGroup.mk (otherSignedOcc S j).2.2) := by
        rw [hmark, hroot]
      _ = _ := by simpa only [ite_eq_right hj] using hotherSide.output.symm
  let a := signedRoots T i
  let V := (a ^ n)⁻¹ * FreeGroup.mk (signedOcc T i).2.1
  have ha : a ^ n ∈ relators n r := hside.relator
  have hahi := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  obtain ⟨K, hu⟩ := hside.fractional
  have hshort : (signedOcc T i).2.1.length ≤ (n - 46) * a.toWord.length := by
    simpa only [horig.1, horig.2, a] using hupper T i hi
  obtain ⟨hVprefix, hVsum⟩ := complement_prefix_and_length a hahi.2 n
    (signedOcc T i).2.1 K hu
      (hshort.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))) V rfl
  have hn46 : (n - 46) * a.toWord.length + 46 * a.toWord.length = n * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 46 ≤ n)]
  have hVlong : 46 * a⁻¹.toWord.length ≤ V.toWord.length := by
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  have haInv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  obtain ⟨p₁, d₁₁, d₁₂, d₁₃, e₁, middle₁, tail₁, hdiag₁⟩ :=
    h.processed_diagram (insert i T) i (Finset.mem_insert_self i T)
  obtain ⟨p₂, d₂₁, d₂₂, d₂₃, e₂, middle₂, tail₂, hdiag₂⟩ :=
    hother.processed_diagram (insert j S) j (Finset.mem_insert_self j S)
  have h₁ : RankComplementDiagramHypotheses m n r (signedOcc T i).1 V.toWord
      (words (insert i T)) p₁ d₁₁ d₁₂ d₁₃ e₁ (signedRoots (insert i T) i)
      middle₁ tail₁ (signedOcc (insert i T) i) a.toWord.length := by
    simpa only [V, a, Finset.erase_insert hi, ← horig.1, ← horig.2,
      hside.period_length] using hdiag₁
  have h₂ : RankComplementDiagramHypotheses m n r (signedOcc T i).1 V.toWord
      (words (insert i T)) p₂ d₂₁ d₂₂ d₂₃ e₂ (otherSignedRoots (insert j S) j)
      middle₂ tail₂ (otherSignedOcc (insert j S) j) a.toWord.length := by
    simpa only [V, a, hB, hmark, hroot, Finset.erase_insert hj, ← hotherOrig.1,
      ← hotherOrig.2, hotherSide.period_length] using hdiag₂
  have hsame := rank_complement_witness_data_eq m n hm hn hbound r hr hprev
    a⁻¹ haInv (signedOcc T i).1 V.toWord n hVprefix hVlong (words (insert i T))
      (h.side (insert i T) i).canonical
      p₁ d₁₁ d₁₂ d₁₃ e₁ (signedRoots (insert i T) i)
      p₂ d₂₁ d₂₂ d₂₃ e₂ (otherSignedRoots (insert j S) j)
      middle₁ tail₁ middle₂ tail₂ (signedOcc (insert i T) i) (otherSignedOcc (insert j S) j)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using h₁)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using h₂)
  simpa only [ite_eq_right hi, ite_eq_right hj] using hsame

end BurnsideX.Proof
