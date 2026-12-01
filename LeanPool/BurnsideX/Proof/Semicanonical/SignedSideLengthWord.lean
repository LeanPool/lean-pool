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

/-! # Equal actual side words from one retained core cut and total length -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A fixed left cap fixes the phase of the common sixteen-period core.
At the same own bit, equality of total lengths therefore identifies the
literal words and their aligned roots. A scalar value alone is not used. -/
theorem rank_signed_side_words_eq_of_left_cap_and_length {m n s N : ℕ}
    (hn : 16 ≤ n) (hs : 0 < s)
    {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words
      familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (S T : Finset (Fin N)) (i : Fin N) (hown : i ∈ S ↔ i ∈ T)
    (hleft : signedLeft S i = signedLeft T i)
    (hlen : (signedOcc S i).2.1.length = (signedOcc T i).2.1.length) :
    (signedOcc S i).2.1 = (signedOcc T i).2.1 ∧ signedRoots S i = signedRoots T i := by
  classical
  let own := if i ∈ S then true else false
  have hbit : (if i ∈ T then true else false) = own := by
    dsimp only [own]
    by_cases hiS : i ∈ S
    · simp only [hiS, hown.mp hiS, ite_true]
    · have hiT : i ∉ T := fun hi => hiS (hown.mpr hi)
      simp only [hiS, hiT, ite_false]
  let U := signedLeft S i ++ sideCores i own
  have hprefixS : U <+: (signedOcc S i).2.1 := by
    refine ⟨signedRight S i, ?_⟩
    simpa only [U, own] using (hSigned.core_decomposition S i).symm
  have hprefixT : U <+: (signedOcc T i).2.1 := by
    refine ⟨signedRight T i, ?_⟩
    simpa only [U, hleft, hbit] using (hSigned.core_decomposition T i).symm
  obtain ⟨K, hS⟩ := (hSigned.side S i).fractional
  obtain ⟨J, hT⟩ := (hSigned.side T i).fractional
  have hlong : 16 * (signedRoots S i).toWord.length ≤ U.length := by
    rw [(hSigned.side S i).period_length]
    have h := hSigned.core_long i own
    dsimp only [U]
    simp only [List.length_append]
    omega
  have hroot := eq_of_aligned_rank_periods_long n s hn hs
    (signedRoots S i) (signedRoots T i) (hSigned.side S i).relator
      (hSigned.side T i).relator U K J (hprefixS.trans hS) (hprefixT.trans hT) hlong
  have hT' : (signedOcc T i).2.1 <+: (List.replicate J (signedRoots S i).toWord).flatten := by
    simpa only [hroot] using hT
  have hST : (signedOcc S i).2.1 <+: (signedOcc T i).2.1 :=
    List.prefix_of_prefix_length_le
      (hS.trans (flatten_replicate_prefix _ (Nat.le_max_left K J)))
      (hT'.trans (flatten_replicate_prefix _ (Nat.le_max_right K J))) hlen.le
  exact ⟨hST.eq_of_length hlen, hroot⟩

end BurnsideX.Proof
