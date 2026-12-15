/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversionSides
public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramReflection
public import LeanPool.BurnsideX.Proof.Turns.MaximalOrder

/-! # Inverting the constructed ordered signed certification family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Whole-word inversion and reversed indexing give another full signed
family. Marks and protected cores are inverted literally; roots use the
explicit phase at the old right endpoint. Every processed complement diagram
is constructed by reflection of the existing actual diagram. -/
theorem rank_certification_signed_family_inv
    {m n r N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots) :
    let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
      (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    let reverseMask := fun T : Finset (Fin N) => T.image Fin.rev
    RankCertificationSignedFamilyHypotheses m n r N
      (fun i j => E i.rev j.rev) (fun j => lengths j.rev)
      (fun T => (words (reverseMask T))⁻¹)
      (fun T j => inverseOcc (familyOcc (reverseMask T) j.rev))
      (fun T j => inverseRoot (familyOcc (reverseMask T) j.rev).2.1 (familyRoots (reverseMask T)
          j.rev))
      (fun T j => inverseOcc (signedOcc (reverseMask T) j.rev))
      (fun T j => inverseRoot (signedOcc (reverseMask T) j.rev).2.1 (signedRoots (reverseMask T)
          j.rev))
      (fun T j => FreeGroup.invRev (signedRight (reverseMask T) j.rev))
      (fun T j => FreeGroup.invRev (signedLeft (reverseMask T) j.rev))
      (fun j b => FreeGroup.invRev (sideCores j.rev b))
      (fun j b => inverseRoot (sideCores j.rev b) (sideCoreRoots j.rev b)) := by
  classical
  dsimp only
  have hmem (T : Finset (Fin N)) (j : Fin N) : j.rev ∈ T.image Fin.rev ↔ j ∈ T := by
    constructor
    · intro hj
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hj
      exact Fin.rev_injective heq ▸ hi
    · intro hj
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  refine {
    side := ?_
    ordered := ?_
    core_relator := ?_
    core_period_length := ?_
    core_fractional := ?_
    core_long := ?_
    core_decomposition := ?_
    face := ?_
    processed_diagram := ?_ }
  · intro T j
    have hside := hSigned.side (T.image Fin.rev) j.rev
    obtain ⟨K, hfrac⟩ := hside.fractional
    obtain ⟨hrel, hlen, hperiod, _⟩ := inverse_rank_fractional_period_properties
      m n hm hn hbound r hr hprev (signedRoots (T.image Fin.rev) j.rev) hside.relator
      (signedOcc (T.image Fin.rev) j.rev).2.1 K hfrac
    refine {
      canonical := canonicalWords_inv (hprev (r - 1) le_rfl) _ hside.canonical
      maximal := (show IsMaximalRankOccurrence _ _ _ _ _ _ from hside.maximal).inv m n hm hn
          hbound r hprev
      relator := hrel
      fractional := hperiod
      period_length := hlen.trans hside.period_length
      lower := ?_
      output := ?_
      unprocessed := ?_
      processed := ?_ }
    · simpa only [FreeGroup.invRev_length] using hside.lower
    · have hout := rank_turn_output_inv m n hm hn hbound r hr hprev
        (words (if j.rev ∈ T.image Fin.rev then (T.image Fin.rev).erase j.rev
          else insert j.rev (T.image Fin.rev)))
        (signedRoots (T.image Fin.rev) j.rev)
        (signedOcc (T.image Fin.rev) j.rev).1 (signedOcc (T.image Fin.rev) j.rev).2.1
        (signedOcc (T.image Fin.rev) j.rev).2.2 hside.relator K hfrac hside.output
      by_cases hj : j ∈ T
      · simpa only [ite_eq_left hj, ite_eq_left ((hmem T j).mpr hj),
          Finset.image_erase Fin.rev_injective] using hout
      · simpa only [ite_eq_right hj, ite_eq_right (fun h => hj ((hmem T j).mp h)),
          Finset.image_insert] using hout
    · intro hj
      obtain ⟨hocc, hroot⟩ := hside.unprocessed (fun h => hj ((hmem T j).mp h))
      exact ⟨by rw [hocc], by rw [hocc, hroot]⟩
    · intro hj
      simpa only [FreeGroup.invRev_length, Finset.image_erase Fin.rev_injective] using
        hside.processed ((hmem T j).mpr hj)
  · intro T i j hij
    have hji := (hSigned.ordered (T.image Fin.rev)) (Fin.rev_lt_rev.mpr hij)
    have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hSigned.side (T.image Fin.rev)
        j.rev).maximal).end_lt_of_start_lt
      (words (T.image Fin.rev)) (signedOcc (T.image Fin.rev) j.rev).1
      (signedOcc (T.image Fin.rev) j.rev).2.1 (signedOcc (T.image Fin.rev) j.rev).2.2
      (signedOcc (T.image Fin.rev) i.rev).1 (signedOcc (T.image Fin.rev) i.rev).2.1
      (signedOcc (T.image Fin.rev) i.rev).2.2 (hSigned.side (T.image Fin.rev) i.rev).maximal hji
    have hiword := congrArg List.length ((isMaximalRankOccurrence_iff n r (words (T.image Fin.rev))
      (signedOcc (T.image Fin.rev) i.rev).1 (signedOcc (T.image Fin.rev) i.rev).2.1
      (signedOcc (T.image Fin.rev) i.rev).2.2).mp (hSigned.side (T.image Fin.rev)
          i.rev).maximal).2.1
    have hjword := congrArg List.length ((isMaximalRankOccurrence_iff n r (words (T.image Fin.rev))
      (signedOcc (T.image Fin.rev) j.rev).1 (signedOcc (T.image Fin.rev) j.rev).2.1
      (signedOcc (T.image Fin.rev) j.rev).2.2).mp (hSigned.side (T.image Fin.rev)
          j.rev).maximal).2.1
    simp only [List.length_append] at hiword hjword
    simp only [FreeGroup.invRev_length]
    omega
  · intro j b
    obtain ⟨K, hfrac⟩ := hSigned.core_fractional j.rev b
    exact (inverse_rank_fractional_period_properties m n hm hn hbound r hr hprev
      (sideCoreRoots j.rev b) (hSigned.core_relator j.rev b) (sideCores j.rev b) K hfrac).1
  · intro j b
    obtain ⟨K, hfrac⟩ := hSigned.core_fractional j.rev b
    exact (inverse_rank_fractional_period_properties m n hm hn hbound r hr hprev
      (sideCoreRoots j.rev b) (hSigned.core_relator j.rev b) (sideCores j.rev b) K hfrac).2.1.trans
        (hSigned.core_period_length j.rev b)
  · intro j b
    obtain ⟨K, hfrac⟩ := hSigned.core_fractional j.rev b
    exact (inverse_rank_fractional_period_properties m n hm hn hbound r hr hprev
      (sideCoreRoots j.rev b) (hSigned.core_relator j.rev b) (sideCores j.rev b) K hfrac).2.2.1
  · intro j b
    simpa only [FreeGroup.invRev_length] using hSigned.core_long j.rev b
  · intro T j
    simpa only [FreeGroup.invRev_append, List.append_assoc, hmem] using
      congrArg FreeGroup.invRev (hSigned.core_decomposition (T.image Fin.rev) j.rev)
  · intro T i hi j hji
    have hi' : i.rev ∉ T.image Fin.rev := fun h => hi ((hmem T i).mp h)
    have hji' : j.rev ≠ i.rev := fun h => hji (Fin.rev_injective h)
    have hface := hSigned.face (T.image Fin.rev) i.rev hi' j.rev hji'
    simpa only [Fin.rev_rev, Finset.image_insert, hmem] using
      rank_turn_occurrence_transport_inv hm hn hbound hr hprev E i.rev j.rev (lengths j.rev)
        (words (insert i.rev (T.image Fin.rev)))
        (signedOcc (T.image Fin.rev) j.rev) (signedOcc (insert i.rev (T.image Fin.rev)) j.rev)
        (signedRoots (T.image Fin.rev) j.rev) (signedRoots (insert i.rev (T.image Fin.rev)) j.rev)
        (sideCores j.rev (if j.rev ∈ T.image Fin.rev then true else false))
        (signedLeft (T.image Fin.rev) j.rev) (signedRight (T.image Fin.rev) j.rev)
        (signedLeft (insert i.rev (T.image Fin.rev)) j.rev)
        (signedRight (insert i.rev (T.image Fin.rev)) j.rev) hface
  · intro T j hj
    have hj' : j.rev ∈ T.image Fin.rev := (hmem T j).mpr hj
    have hactive : j.rev ∈ Finset.univ \ (T.image Fin.rev).erase j.rev :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩
    have hstage := hCert.stage ((T.image Fin.rev).erase j.rev)
    obtain ⟨K, hfrac⟩ := hstage.fractional j.rev hactive
    have hforward := (hCert.face ((T.image Fin.rev).erase j.rev) j.rev hactive).2.1
    rw [Finset.insert_erase hj'] at hforward
    obtain ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀, hOld⟩ :=
      hSigned.processed_diagram (T.image Fin.rev) j.rev hj'
    have hOld' : RankComplementDiagramHypotheses m n r
        (familyOcc ((T.image Fin.rev).erase j.rev) j.rev).1
        ((familyRoots ((T.image Fin.rev).erase j.rev) j.rev ^ n)⁻¹ *
          FreeGroup.mk (familyOcc ((T.image Fin.rev).erase j.rev) j.rev).2.1).toWord
        (words (T.image Fin.rev)) p₀ d₀₁ d₀₂ d₀₃ e₀ (signedRoots (T.image Fin.rev) j.rev)
        middle₀ tail₀ (signedOcc (T.image Fin.rev) j.rev)
        (familyRoots ((T.image Fin.rev).erase j.rev) j.rev).toWord.length := by
      simpa only [hstage.period_length j.rev hactive] using hOld
    obtain ⟨c, J, hc, hclen, hcfrac, hcphase, hraw, houtput,
      p, d₁, d₂, d₃, e, root, middle, tail, hdiag⟩ := exists_reflected_rank_complement_diagram
        m n hm hn hbound r hr hprev (words ((T.image Fin.rev).erase j.rev))
        (words (T.image Fin.rev)) (familyRoots ((T.image Fin.rev).erase j.rev) j.rev)
        hstage.canonical (hstage.relator j.rev hactive)
        (familyOcc ((T.image Fin.rev).erase j.rev) j.rev).1
        (familyOcc ((T.image Fin.rev).erase j.rev) j.rev).2.1
        (familyOcc ((T.image Fin.rev).erase j.rev) j.rev).2.2 K
        (hstage.maximal j.rev hactive) hfrac (hstage.sixteen_periods hactive)
        (hstage.upper_le_n_sub_fortysix hactive) hforward
        p₀ d₀₁ d₀₂ d₀₃ e₀ (signedRoots (T.image Fin.rev) j.rev) middle₀ tail₀
        (signedOcc (T.image Fin.rev) j.rev) hOld'
    have hside := hSigned.side (T.image Fin.rev) j.rev
    obtain ⟨I, hsidefrac⟩ := hside.fractional
    obtain ⟨hrel, hlen, ⟨H, hperiod⟩, _⟩ := inverse_rank_fractional_period_properties
      m n hm hn hbound r hr hprev (signedRoots (T.image Fin.rev) j.rev) hside.relator
      (signedOcc (T.image Fin.rev) j.rev).2.1 I hsidefrac
    obtain ⟨Q, hdiagfrac⟩ := hdiag.fractional
    have hroot : (FreeGroup.mk (signedOcc (T.image Fin.rev) j.rev).2.1)⁻¹ *
        (signedRoots (T.image Fin.rev) j.rev)⁻¹ *
        FreeGroup.mk (signedOcc (T.image Fin.rev) j.rev).2.1 = root :=
      eq_of_aligned_rank_periods_long n r (by omega) hr _ _ hrel hdiag.relator
        (FreeGroup.invRev (signedOcc (T.image Fin.rev) j.rev).2.1) H Q hperiod hdiagfrac (by
          rw [hlen, hside.period_length, FreeGroup.invRev_length]
          exact hside.lower)
    rw [← hroot, hclen, hstage.period_length j.rev hactive] at hdiag
    refine ⟨p, d₁, d₂, d₃, e, middle, tail, ?_⟩
    simpa only [Finset.image_erase Fin.rev_injective, hcphase] using hdiag

end BurnsideX.Proof
