/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SignedCapAxisLocality
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCornerMasks

/-! # Actual cap words agree when their own neighbour bits agree -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc
      familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)

include hSigned hE

/-- Matching the actual predecessor bit fixes the entire left cap word
in either own orientation. No equality of outer ambient prefixes is used. -/
theorem rank_signed_left_cap_eq_of_neighbour_bits (own : Bool) (j : Fin N)
    (S T : Finset (Fin N)) (hS : S ⊆ Finset.univ.erase j) (hT : T ⊆ Finset.univ.erase j)
    (hbits : ∀ i, i ⋖ j → (i ∈ S ↔ i ∈ T)) :
    signedLeft (if own then insert j S else S) j =
      signedLeft (if own then insert j T else T) j := by
  classical
  have hfilter : S.filter (fun i => i ⋖ j) = T.filter (fun i => i ⋖ j) := by
    ext i
    simp only [Finset.mem_filter]
    by_cases hi : i ⋖ j
    · rw [hbits i hi]
    · simp only [hi, and_false]
  have hs := (rank_signed_profile_separate_cap_locality hSigned hE own j S hS).1
  have ht := (rank_signed_profile_separate_cap_locality hSigned hE own j T hT).1
  rw [hfilter] at hs
  exact hs.trans ht.symm

/-- Matching the actual successor bit fixes the entire right cap word.
The possibly different left neighbour does not affect this endpoint. -/
theorem rank_signed_right_cap_eq_of_neighbour_bits (own : Bool) (j : Fin N)
    (S T : Finset (Fin N)) (hS : S ⊆ Finset.univ.erase j) (hT : T ⊆ Finset.univ.erase j)
    (hbits : ∀ i, j ⋖ i → (i ∈ S ↔ i ∈ T)) :
    signedRight (if own then insert j S else S) j =
      signedRight (if own then insert j T else T) j := by
  classical
  have hfilter : S.filter (fun i => j ⋖ i) = T.filter (fun i => j ⋖ i) := by
    ext i
    simp only [Finset.mem_filter]
    by_cases hi : j ⋖ i
    · rw [hbits i hi]
    · simp only [hi, and_false]
  have hs := (rank_signed_profile_separate_cap_locality hSigned hE own j S hS).2
  have ht := (rank_signed_profile_separate_cap_locality hSigned hE own j T hT).2
  rw [hfilter] at hs
  exact hs.trans ht.symm

/-- The left directional cost difference is the normalized difference
of the actual left cap lengths. The other neighbour of the first mask may
be arbitrary: its right cap is removed by changing only that axis. -/
theorem rank_signed_left_cap_cost_difference
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (own : Bool) (j : Fin N) (S T : Finset (Fin N))
    (hS : S ⊆ Finset.univ.erase j) (hT : T ⊆ Finset.univ.erase j)
    (l l₀ q₀ : Bool)
    (hSL : ∀ i, i ⋖ j → (i ∈ S ↔ l = true))
    (hTL : ∀ i, i ⋖ j → (i ∈ T ↔ l₀ = true))
    (hTR : ∀ i, j ⋖ i → (i ∈ T ↔ q₀ = true)) :
    (((signedLeft (if own then insert j S else S) j).length : ℚ) -
      (signedLeft (if own then insert j T else T) j).length) / (lengths j : ℚ) =
      cost j l own q₀ - cost j l₀ own q₀ := by
  classical
  obtain ⟨U, hU, hUL, hUR⟩ := exists_certification_neighbour_bit_mask j l q₀
  have hleft := rank_signed_left_cap_eq_of_neighbour_bits hSigned hE own j S U hS hU
    (fun i hi => (hSL i hi).trans (hUL i hi).symm)
  have hright := rank_signed_right_cap_eq_of_neighbour_bits hSigned hE own j U T hU hT
    (fun i hi => (hUR i hi).trans (hTR i hi).symm)
  have hUnot : j ∉ U := fun hj => Finset.notMem_erase j Finset.univ (hU hj)
  have hTnot : j ∉ T := fun hj => Finset.notMem_erase j Finset.univ (hT hj)
  have hown : j ∈ (if own then insert j U else U) ↔
      j ∈ (if own then insert j T else T) := by
    cases own <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      Finset.mem_insert_self, hUnot, hTnot]
  have hbalance := rank_signed_body_left_cap_displacement hSigned
    (if own then insert j U else U) (if own then insert j T else T) j hown hright
  have hbalanceQ :
      ((signedOcc (if own then insert j U else U) j).2.1.length : ℚ) +
        (signedLeft (if own then insert j T else T) j).length =
      ((signedOcc (if own then insert j T else T) j).2.1.length : ℚ) +
        (signedLeft (if own then insert j U else U) j).length := by
    exact_mod_cast hbalance
  have hdifference :
      ((signedLeft (if own then insert j U else U) j).length : ℚ) -
        (signedLeft (if own then insert j T else T) j).length =
      ((signedOcc (if own then insert j U else U) j).2.1.length : ℚ) -
        (signedOcc (if own then insert j T else T) j).2.1.length := by
    linarith only [hbalanceQ]
  have hrowU := hTables.represents j own U l q₀ hU hUL hUR
  have hrowT := hTables.represents j own T l₀ q₀ hT hTL hTR
  rw [hleft, ← hrowU, ← hrowT, ← sub_div]
  exact congrArg (fun z : ℚ => z / (lengths j : ℚ)) hdifference

end

end BurnsideX.Proof
