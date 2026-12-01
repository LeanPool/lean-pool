/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.Proof.Turns.InversePeriodPhase
public import LeanPool.BurnsideX.ART.Word.ReflectedCuts
public import LeanPool.BurnsideX.ART.Word.EqualLengthAlignedPeriods

/-! # The actual signed traversal from one protected core to its opposite -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The actual positive-left inverse followed by the removed prefix and
the retained middle lies on the negative ray rooted at the fixed positive
core. The opposite cap and opposite core prefix lie on their actual ray.
These are positioned word witnesses for the signed splice, not only period
rotations or a scalar displacement estimate. -/
theorem exists_rank_winner_profile_coupled_periodic_traversal
    {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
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
    (T : Finset (Fin N)) (j : Fin N) (hj : j ∉ T)
    (removedLeft removedRight capLeft capRight middle : List (Fin m × Bool))
    (hraw : ((familyRoots T j ^ n)⁻¹ * FreeGroup.mk (familyOcc T j).2.1).toWord =
      removedLeft ++ middle ++ removedRight)
    (hbody : (signedOcc (insert j T) j).2.1 = capLeft ++ middle ++ capRight)
    (hlong : 16 * lengths j ≤ middle.length) :
    ∃ K J H : ℕ,
      (FreeGroup.invRev (signedLeft T j) ++ removedLeft) ++ middle <+:
        (List.replicate K ((sideCoreRoots j false)⁻¹).toWord).flatten ∧
      capLeft ++ middle <+:
        (List.replicate J (signedRoots (insert j T) j).toWord).flatten ∧
      signedLeft (insert j T) j <+:
        (List.replicate H (signedRoots (insert j T) j).toWord).flatten ∧
      ((sideCoreRoots j false)⁻¹).toWord.length =
        (signedRoots (insert j T) j).toWord.length ∧
      ((sideCoreRoots j false)⁻¹).toWord.length ≤ middle.length := by
  classical
  let a := familyRoots T j
  let P := signedLeft T j
  let c := sideCoreRoots j false
  have hjActive : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
  have hstage := hFamily.stage T
  have ha : a ^ n ∈ relators n r := hstage.relator j hjActive
  have hacyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hapos : a.toWord ≠ [] := fun hz =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hpositive := (hSigned.side T j).unprocessed hj
  obtain ⟨I, hI⟩ := hstage.fractional j hjActive
  have hdecomp : (familyOcc T j).2.1 =
      P ++ sideCores j false ++ signedRight T j := by
    simpa only [hpositive.1, hj, ite_false, P] using hSigned.core_decomposition T j
  have hPcore : P ++ sideCores j false <+: (List.replicate I a.toWord).flatten :=
    (show P ++ sideCores j false <+: (familyOcc T j).2.1 from
      ⟨signedRight T j, hdecomp.symm⟩).trans hI
  have hP : P <+: (List.replicate I a.toWord).flatten :=
    (List.prefix_append _ _).trans hPcore
  obtain ⟨Ic, hIc⟩ := hSigned.core_fractional j false
  have hperiod : a.toWord.rotate P.length = c.toWord := by
    apply eq_of_equal_length_periodic_prefixes _ _ (sideCores j false) I Ic
      (prefix_rotated_period_after_cut a.toWord P (sideCores j false) I hPcore) hIc
    · rw [List.length_rotate, hstage.period_length j hjActive]
      exact (hSigned.core_period_length j false).symm
    · rw [List.length_rotate, hstage.period_length j hjActive]
      have h := hSigned.core_long j false
      omega
  have hcGroup : (FreeGroup.mk P)⁻¹ * a * FreeGroup.mk P = c := by
    have h := conjugate_pow_by_periodic_prefix a hapos P I hP 1
    simpa only [pow_one, hperiod, FreeGroup.mk_toWord] using h
  obtain ⟨_, _, ⟨IP, hIP⟩, _⟩ := inverse_rank_fractional_period_properties
    m n hm hn hbound r hr hprev a ha P I hP
  have hinverse : (FreeGroup.mk P)⁻¹ * a⁻¹ * FreeGroup.mk P = c⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hcGroup
  rw [hinverse] at hIP
  have hrotate : c⁻¹.toWord.rotate (FreeGroup.invRev P).length = a⁻¹.toWord := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, ← hperiod,
      invRev_rotate_cancel, FreeGroup.toWord_inv]
  have hsourceLength : (familyOcc T j).2.1.length ≤ n * a.toWord.length :=
    (hstage.upper_le_n_sub_fortysix hjActive).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
  have hrawPeriod := (complement_prefix_and_length a hacyc n (familyOcc T j).2.1
    I hI hsourceLength ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc T j).2.1) rfl).1
  have hremovedMiddle : removedLeft ++ middle <+: (List.replicate n a⁻¹.toWord).flatten := by
    apply (show removedLeft ++ middle <+:
      ((a ^ n)⁻¹ * FreeGroup.mk (familyOcc T j).2.1).toWord from
        ⟨removedRight, hraw.symm⟩).trans
    simpa only [a, FreeGroup.toWord_inv] using hrawPeriod
  have hcpos : c⁻¹.toWord ≠ [] := fun hz =>
    (root_properties_of_pow_mem_relators n r (by omega) hr c
      (hSigned.core_relator j false)).1.ne_one (by
        have h := FreeGroup.toWord_eq_nil_iff.mp hz
        exact inv_eq_one.mp h)
  obtain ⟨K, hK⟩ := append_prefix_rotated_power_of_prefix_power c⁻¹.toWord
    (FreeGroup.invRev P) (removedLeft ++ middle) hcpos IP n hIP
      (by simpa only [hrotate] using hremovedMiddle)
  obtain ⟨J, hJ⟩ := (hSigned.side (insert j T) j).fractional
  have hcapMiddle : capLeft ++ middle <+:
      (List.replicate J (signedRoots (insert j T) j).toWord).flatten :=
    (show capLeft ++ middle <+: (signedOcc (insert j T) j).2.1 from
      ⟨capRight, hbody.symm⟩).trans hJ
  have hbeta : signedLeft (insert j T) j <+:
      (List.replicate J (signedRoots (insert j T) j).toWord).flatten := by
    apply (show signedLeft (insert j T) j <+: (signedOcc (insert j T) j).2.1 from
      ⟨sideCores j true ++ signedRight (insert j T) j, by
        simpa only [Finset.mem_insert_self, ite_true, List.append_assoc] using
          (hSigned.core_decomposition (insert j T) j).symm⟩).trans hJ
  have hlen : c⁻¹.toWord.length = (signedRoots (insert j T) j).toWord.length := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, hSigned.core_period_length j false,
      (hSigned.side (insert j T) j).period_length]
  refine ⟨K, J, J, ?_, hcapMiddle, hbeta, hlen, ?_⟩
  · simpa only [P, c, List.append_assoc] using hK
  · rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, hSigned.core_period_length j false]
    omega

end BurnsideX.Proof
