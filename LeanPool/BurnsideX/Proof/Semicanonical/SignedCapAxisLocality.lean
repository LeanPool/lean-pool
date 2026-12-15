/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSignedCosts
public import LeanPool.BurnsideX.ART.Word.EqualLengthAlignedPeriods

/-! # Each oriented cap reads only its own neighbour axis -/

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

/-- In either fixed own orientation, a face away from the predecessor
preserves the left cap, and a face away from the successor preserves the
right cap. This compares actual words rather than their total length. -/
theorem rank_signed_profile_fixed_cap_face_locality (own : Bool) (j : Fin N)
    (T : Finset (Fin N)) (hT : T ⊆ Finset.univ.erase j)
    (i : Fin N) (hi : i ∈ Finset.univ.erase j \ T) :
    (¬i ⋖ j →
      signedLeft (if own then insert j (insert i T) else insert i T) j =
        signedLeft (if own then insert j T else T) j) ∧
    (¬j ⋖ i →
      signedRight (if own then insert j (insert i T) else insert i T) j =
        signedRight (if own then insert j T else T) j) := by
  have ht := rank_certification_signed_face_at_fixed_side hSigned own j T hT i hi
  have hij : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hi).1
  rcases lt_or_gt_of_ne hij with hij | hji
  · refine ⟨?_, fun _ => (ht.after_context hij).2⟩
    intro hnot
    have hnotE : ¬E i j := by
      intro he
      rcases (hE i j).mp he with hc | hc
      · exact hnot hc
      · exact lt_asymm hij hc.lt
    exact (ht.noninteracting hnotE).2.2.1
  · refine ⟨fun _ => (ht.before_context hji).2, ?_⟩
    intro hnot
    have hnotE : ¬E i j := by
      intro he
      rcases (hE i j).mp he with hc | hc
      · exact lt_asymm hji hc.lt
      · exact hnot hc
    exact (ht.noninteracting hnotE).2.2.2

/-- Erasing every other choice leaves each actual oriented cap unchanged.
The two caps use separate filters, so the other neighbour is never charged
as a possible change to this endpoint. -/
theorem rank_signed_profile_separate_cap_locality (own : Bool) (j : Fin N)
    (T : Finset (Fin N)) (hT : T ⊆ Finset.univ.erase j) :
    signedLeft (if own then insert j T else T) j =
      signedLeft (if own then insert j (T.filter (fun i => i ⋖ j))
        else T.filter (fun i => i ⋖ j)) j ∧
    signedRight (if own then insert j T else T) j =
      signedRight (if own then insert j (T.filter (fun i => j ⋖ i))
        else T.filter (fun i => j ⋖ i)) j := by
  classical
  constructor
  · exact finite_subset_locality (fun i => i ⋖ j) (Finset.univ.erase j)
      (fun U => signedLeft (if own then insert j U else U) j)
      (fun U hU i hi hnot =>
        (rank_signed_profile_fixed_cap_face_locality hSigned hE own j U hU i hi).1 hnot)
      T hT
  · exact finite_subset_locality (fun i => j ⋖ i) (Finset.univ.erase j)
      (fun U => signedRight (if own then insert j U else U) j)
      (fun U hU i hi hnot =>
        (rank_signed_profile_fixed_cap_face_locality hSigned hE own j U hU i hi).2 hnot)
      T hT

end

/-- With one own bit fixed and an unchanged right cap, a change of total
body length is exactly the change of the left cap. The protected core is
the same actual word in both decompositions. -/
theorem rank_signed_body_left_cap_displacement
    {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc
      familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (S T : Finset (Fin N)) (j : Fin N)
    (hown : j ∈ S ↔ j ∈ T) (hright : signedRight S j = signedRight T j) :
    (signedOcc S j).2.1.length + (signedLeft T j).length =
      (signedOcc T j).2.1.length + (signedLeft S j).length := by
  have hS := congrArg List.length (hSigned.core_decomposition S j)
  have hT := congrArg List.length (hSigned.core_decomposition T j)
  simp only [List.length_append, hright, hown] at hS hT
  omega

/-- The actual left cap locates the fixed protected core on the oriented
relator circle. A whole common period identifies its literal phase; no
containing-exponent bound or chosen correcting triangle is needed. -/
theorem rank_signed_profile_core_circle_phase
    {m n r N : ℕ} {E : Fin N → Fin N → Prop}
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc
      familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hn : 0 < n) (hr : 0 < r) (T : Finset (Fin N)) (j : Fin N) :
    ((signedRoots T j) ^ n).toWord.rotate (signedLeft T j).length =
      ((sideCoreRoots j (if j ∈ T then true else false)) ^ n).toWord := by
  classical
  let own := if j ∈ T then true else false
  let core := sideCores j own
  let root := sideCoreRoots j own
  have hside := hSigned.side T j
  obtain ⟨K, hK⟩ := hside.fractional
  obtain ⟨J, hJ⟩ := hSigned.core_fractional j own
  have hcut : signedLeft T j ++ core <+: (List.replicate K (signedRoots T j).toWord).flatten := by
    apply (show signedLeft T j ++ core <+: (signedOcc T j).2.1 from
      ⟨signedRight T j, by simpa only [core, own, List.append_assoc] using
        (hSigned.core_decomposition T j).symm⟩).trans hK
  have hcorePrefix := prefix_rotated_period_after_cut (signedRoots T j).toWord
    (signedLeft T j) core K hcut
  have hlen : ((signedRoots T j).toWord.rotate (signedLeft T j).length).length =
      root.toWord.length := by
    rw [List.length_rotate, hside.period_length]
    exact (hSigned.core_period_length j own).symm
  have hlong : ((signedRoots T j).toWord.rotate (signedLeft T j).length).length ≤ core.length := by
    rw [List.length_rotate, hside.period_length]
    have h := hSigned.core_long j own
    change 16 * lengths j ≤ core.length at h
    omega
  have hperiod := eq_of_equal_length_periodic_prefixes
    ((signedRoots T j).toWord.rotate (signedLeft T j).length) root.toWord core
    K J hcorePrefix hJ hlen hlong
  have hrootCyc := (root_properties_of_pow_mem_relators n r hn hr root
    (hSigned.core_relator j own)).2
  rw [word_pow_of_cyclicallyReduced (signedRoots T j)
    (root_properties_of_pow_mem_relators n r hn hr (signedRoots T j) hside.relator).2 n,
    rotate_flatten_replicate, hperiod]
  exact (word_pow_of_cyclicallyReduced root hrootCyc n).symm

end BurnsideX.Proof
