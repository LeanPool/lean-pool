/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSignedCosts
public import Mathlib.Tactic.Linarith

/-! # The fixed chosen orientation stays bounded at every ghost corner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A whole-word power bound applies to every actual stored signed side,
with its own aligned current root and the same recorded denominator. -/
theorem RankTurnFamilySideHypotheses.length_le_of_no_large_rank_power
    {ι : Type*} [LinearOrder ι] {m n r : ℕ} {lengths : ι → ℕ}
    {words : Finset ι → FreeGroup (Fin m)}
    {familyOcc : Finset ι → ι →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset ι → ι → FreeGroup (Fin m)} {T : Finset ι} {j : ι}
    {occ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {root : FreeGroup (Fin m)}
    (h : RankTurnFamilySideHypotheses m n r lengths words familyOcc familyRoots T j occ root)
    (hn : 0 < n) (hr : 0 < r) (threshold : ℚ)
    (hsmall : ¬HasLargeRankPower n r threshold (words T)) :
    (occ.2.1.length : ℚ) ≤ threshold * (lengths j : ℚ) := by
  by_contra hbound
  have hroot := root_properties_of_pow_mem_relators n r hn hr root h.relator
  obtain ⟨K, hperiod⟩ := h.fractional
  have hword := ((isMaximalRankOccurrence_iff n r (words T) occ.1 occ.2.1 occ.2.2).mp h.maximal).2.1
  apply hsmall
  apply (hasLargeRankPower_iff n r threshold (words T)).mpr
  refine ⟨root, hroot.1, hroot.2, h.relator, K, occ.2.1, hperiod.isInfix,
    ⟨occ.1, occ.2.2, hword.symm⟩, ?_⟩
  simpa only [h.period_length] using lt_of_not_ge hbound

/-- A lambda-46 bound at the chosen base and the proved strict diameter
put its fixed original orientation below n-46 at every other corner. This
does not require any intermediate word to stay in the working mu domain. -/
theorem rank_certification_fixed_orientation_upper_of_base_bound
    {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (h : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i) (hn : 491 ≤ n) (hr : 0 < r)
    (base : Finset (Fin N))
    (hbase : ∀ j, ((signedOcc base j).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths j : ℚ)) :
    ∀ T j, (j ∈ T ↔ j ∈ base) →
      (signedOcc T j).2.1.length ≤ (n - 46) * (signedRoots T j).toWord.length := by
  classical
  intro T j hmem
  have herase (U : Finset (Fin N)) : U.erase j ⊆ Finset.univ.erase j := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩
  have hdiam : (signedOcc T j).2.1.length < (signedOcc base j).2.1.length + 62 * lengths j := by
    by_cases hj : j ∈ base
    · have hjT := hmem.mpr hj
      have hd := rank_certification_signed_side_diameter h hE (by omega) hr true j
        (T.erase j) (base.erase j) (herase T) (herase base)
      simpa only [ite_true, Finset.insert_erase hjT, Finset.insert_erase hj] using hd.1
    · have hjT : j ∉ T := fun hi => hj (hmem.mp hi)
      have hd := rank_certification_signed_side_diameter h hE (by omega) hr false j
        (T.erase j) (base.erase j) (herase T) (herase base)
      simpa only [Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem hjT,
        Finset.erase_eq_of_notMem hj] using hd.1
  have hdiamQ : ((signedOcc T j).2.1.length : ℚ) <
      ((signedOcc base j).2.1.length : ℚ) + 62 * (lengths j : ℚ) := by
    exact_mod_cast hdiam
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hn
  have hcoefficient : (n : ℚ) / 2 + 108 ≤ (n : ℚ) - 46 := by linarith only [hnQ]
  have hproduct := mul_le_mul_of_nonneg_right hcoefficient (Nat.cast_nonneg (lengths j) :
      (0 : ℚ) ≤ lengths j)
  have hboundQ : ((signedOcc T j).2.1.length : ℚ) ≤
      ((n : ℚ) - 46) * (lengths j : ℚ) := by
    have hchosen := hbase j
    linarith only [hdiamQ, hchosen, hproduct]
  have hboundNat : (signedOcc T j).2.1.length ≤ (n - 46) * lengths j := by
    have hcast : ((signedOcc T j).2.1.length : ℚ) ≤
        ((n - 46 : ℕ) : ℚ) * (lengths j : ℚ) := by
      simpa only [Nat.cast_sub (show 46 ≤ n by omega), Nat.cast_ofNat] using hboundQ
    exact_mod_cast hcast
  simpa only [(h.side T j).period_length] using hboundNat

end BurnsideX.Proof
