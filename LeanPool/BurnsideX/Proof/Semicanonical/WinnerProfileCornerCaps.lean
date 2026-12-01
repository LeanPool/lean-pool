/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFrameCaps
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerProfileFramePhase
public import Mathlib.Order.Cover

/-! # Actual complement caps and circle phase at any supplied corner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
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
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words
      familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hFamily hSigned

/-- Every actual unprocessed corner has a good complement diagram with
its actual observed side, short removed/prolonged caps, long common middle
and literal power-circle phase. No minimizing or tie hypothesis is used. -/
theorem exists_rank_winner_profile_corner_caps
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (S : Finset (Fin N)) (j : Fin N) (hj : j ∉ S) :
    ∃ removedLeft removedRight capLeft capRight middle : List (Fin m × Bool),
    ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n r (familyOcc S j).1
        ((familyRoots S j ^ n)⁻¹ * FreeGroup.mk (familyOcc S j).2.1).toWord
        (words (insert j S)) p d₁ d₂ d₃ e (signedRoots (insert j S) j)
        middle tail (signedOcc (insert j S) j) (lengths j) ∧
      removedLeft = d₂.toWord ∧ removedRight = e.toWord ∧
      (signedOcc (insert j S) j).1 ++ capLeft = p.toWord ++ d₃.toWord ∧
      ((familyRoots S j ^ n)⁻¹ * FreeGroup.mk (familyOcc S j).2.1).toWord =
        removedLeft ++ middle ++ removedRight ∧
      (signedOcc (insert j S) j).2.1 = capLeft ++ middle ++ capRight ∧
      16 * lengths j ≤ middle.length ∧
      removedLeft.length < 15 * lengths j ∧ removedRight.length < 15 * lengths j ∧
      capLeft.length < 15 * lengths j ∧ capRight.length < 15 * lengths j ∧
      ((signedRoots (insert j S) j) ^ n).toWord.rotate capLeft.length =
        (FreeGroup.invRev ((familyRoots S j) ^ n).toWord).rotate removedLeft.length ∧
      (familyOcc S j).2.1.length ≤ n * lengths j ∧
      ((familyRoots S j ^ n)⁻¹ * FreeGroup.mk (familyOcc S j).2.1).toWord <+:
        (List.replicate n (familyRoots S j)⁻¹.toWord).flatten ∧
      46 * lengths j ≤
        ((familyRoots S j ^ n)⁻¹ * FreeGroup.mk (familyOcc S j).2.1).toWord.length := by
  classical
  have hjActive : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
  have hstage := hFamily.stage S
  let a := familyRoots S j
  let b := signedRoots (insert j S) j
  have ha : a ^ n ∈ relators n r := hstage.relator j hjActive
  have hacyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have halength : a.toWord.length = lengths j := hstage.period_length j hjActive
  obtain ⟨K, hu⟩ := hstage.fractional j hjActive
  obtain ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀, hDiagram⟩ :=
    hSigned.processed_diagram (insert j S) j (Finset.mem_insert_self j S)
  have hDiagram' : RankComplementDiagramHypotheses m n r (familyOcc S j).1
      ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc S j).2.1).toWord
      (words (insert j S)) p₀ d₀₁ d₀₂ d₀₃ e₀ b middle₀ tail₀
      (signedOcc (insert j S) j) a.toWord.length := by
    simpa only [Finset.erase_insert hj, halength] using hDiagram
  obtain ⟨removedLeft, removedRight, capLeft, capRight, middle,
    p, d₁, d₂, d₃, e, tail, hActual, hremovedLeft, hremovedRight, hcap,
    hraw, hbody, _hpartition, hlong,
    hremovedLeftShort, hremovedRightShort, hcapLeftShort, hcapRightShort⟩ :=
      exists_winner_profile_complement_frame_caps
        m n hm hn hbound r hr hprev (words S) (words (insert j S)) a hstage.canonical ha
        (familyOcc S j).1 (familyOcc S j).2.1 (familyOcc S j).2.2 K
        (hstage.maximal j hjActive) hu (hstage.sixteen_periods hjActive)
        (hstage.upper_le_n_sub_fortysix hjActive) (hFamily.face S j hjActive).2.1
        p₀ d₀₁ d₀₂ d₀₃ e₀ b middle₀ tail₀ (signedOcc (insert j S) j) hDiagram'
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hsourceLength : (familyOcc S j).2.1.length ≤ n * a.toWord.length :=
    (hstage.upper_le_n_sub_fortysix hjActive).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
  have hrawPeriod := (complement_prefix_and_length a hacyc n (familyOcc S j).2.1 K hu
    hsourceLength ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc S j).2.1) rfl).1
  have hrawLong : 46 * a.toWord.length ≤
      ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc S j).2.1).toWord.length := by
    have hsum := (complement_prefix_and_length a hacyc n (familyOcc S j).2.1 K hu
      hsourceLength ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc S j).2.1) rfl).2
    have hupper : (familyOcc S j).2.1.length ≤ (n - 46) * a.toWord.length :=
      hstage.upper_le_n_sub_fortysix hjActive
    have hbudget : n * a.toWord.length =
        (n - 46) * a.toWord.length + 46 * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
    omega
  have hb : b ^ n ∈ relators n r := (hSigned.side (insert j S) j).relator
  have hbcyc := (root_properties_of_pow_mem_relators n r (by omega) hr b hb).2
  obtain ⟨J, hperiodB⟩ := (hSigned.side (insert j S) j).fractional
  have hphase : b.toWord.rotate capLeft.length =
      (FreeGroup.invRev a.toWord).rotate removedLeft.length := by
    have h := rank_period_rotations_eq_of_shared_profile_core m n hm hn hbound r hr hprev
      a⁻¹ b hainv hb removedLeft removedRight capLeft capRight middle n J
      (by simpa only [hraw, FreeGroup.toWord_inv] using hrawPeriod)
      (by simpa only [hbody] using hperiodB)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlong)
    simpa only [FreeGroup.toWord_inv] using h.symm
  have hcircle : (b ^ n).toWord.rotate capLeft.length =
      (FreeGroup.invRev (a ^ n).toWord).rotate removedLeft.length := by
    rw [word_pow_of_cyclicallyReduced b hbcyc n, rotate_flatten_replicate, hphase,
      ← rotate_flatten_replicate, word_pow_of_cyclicallyReduced a hacyc n,
      invRev_flatten_replicate]
  have hrawPeriod' : ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc S j).2.1).toWord <+:
      (List.replicate n a⁻¹.toWord).flatten := by
    simpa only [FreeGroup.toWord_inv] using hrawPeriod
  rw [halength] at hActual hlong hremovedLeftShort hremovedRightShort hcapLeftShort hcapRightShort
  rw [halength] at hsourceLength hrawLong
  exact ⟨removedLeft, removedRight, capLeft, capRight, middle,
    p, d₁, d₂, d₃, e, tail, hActual, hremovedLeft, hremovedRight, hcap, hraw, hbody,
    hlong, hremovedLeftShort, hremovedRightShort, hcapLeftShort, hcapRightShort, hcircle,
    hsourceLength, hrawPeriod', hrawLong⟩

end

end BurnsideX.Proof
