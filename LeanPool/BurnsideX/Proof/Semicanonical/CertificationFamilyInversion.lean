/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversionSides
public import LeanPool.BurnsideX.Proof.Turns.FamilyInversion
public import LeanPool.BurnsideX.Proof.Turns.InverseWords
public import Mathlib.Order.SuccPred.Nat

/-! # The complete ordered certification family under inversion -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Invert the complete original family, every active stage, each actual
face and every complementary side. The reversed family is complete for the
inverse source, independently of its protected-core choices. -/
theorem rank_certification_family_inv {m n r N : ℕ}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots) :
    let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
      (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    let mirror := fun T : Finset (Fin N) => T.image Fin.rev
    RankCertificationFamilyHypotheses m n r N A⁻¹ (fun i j => E i.rev j.rev)
      (fun j => lengths j.rev) (fun j => FreeGroup.invRev (cores j.rev))
      (fun j => inverseRoot (cores j.rev) (coreRoots j.rev))
      (fun T => (words (mirror T))⁻¹)
      (fun T j => inverseOcc (familyOcc (mirror T) j.rev))
      (fun T j => inverseRoot (familyOcc (mirror T) j.rev).2.1 (familyRoots (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (familyRight (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (familyLeft (mirror T) j.rev))
      (fun T j => inverseOcc (sideOcc (mirror T) j.rev))
      (fun T j => inverseRoot (sideOcc (mirror T) j.rev).2.1 (sideRoots (mirror T) j.rev)) := by
  classical
  dsimp only
  have hmem (T : Finset (Fin N)) (j : Fin N) : j.rev ∈ T.image Fin.rev ↔ j ∈ T := by
    constructor
    · intro hj
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hj
      exact Fin.rev_injective heq ▸ hi
    · intro hj
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have hactive (T : Finset (Fin N)) :
      (Finset.univ \ T.image Fin.rev).image Fin.rev = Finset.univ \ T := by
    rw [Finset.image_sdiff _ _ Fin.rev_injective, Finset.image_univ_of_surjective
        Fin.rev_surjective,
      Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hstages (T : Finset (Fin N)) := rank_turn_family_inv hm hn hbound hr hprev
    (hCert.stage (T.image Fin.rev))
  have hcover (i j : Fin N) : i.rev ⋖ j.rev ↔ j ⋖ i := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    change N - (i.val + 1) + 1 = N - (j.val + 1) ↔ j.val + 1 = i.val
    have hi := i.isLt
    have hj := j.isLt
    omega
  refine {
    source := ?_
    graph := ?_
    ordered := ?_
    complete := ?_
    original_bounds := ?_
    stage := ?_
    face := ?_
    sides := ?_ }
  · simp only [Finset.image_empty, hCert.source]
  · intro i j
    rw [hCert.graph, hcover, hcover, or_comm]
  · intro i j hij
    have hi : i ∈ (Finset.univ \ (∅ : Finset (Fin N)).image Fin.rev).image Fin.rev := by
      rw [hactive]; simp only [Finset.sdiff_empty, Finset.mem_univ]
    have hj : j ∈ (Finset.univ \ (∅ : Finset (Fin N)).image Fin.rev).image Fin.rev := by
      rw [hactive]; simp only [Finset.sdiff_empty, Finset.mem_univ]
    simpa only [Finset.image_empty] using (hstages ∅).ordered i hi j hj hij
  · ext t
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i ∈ (Finset.univ \ (∅ : Finset (Fin N)).image Fin.rev).image Fin.rev := by
        rw [hactive]; simp only [Finset.sdiff_empty, Finset.mem_univ]
      have hstage := hstages ∅
      have hmax := hstage.maximal i hi
      rw [show words ((∅ : Finset (Fin N)).image Fin.rev) = A by
        simpa only [Finset.image_empty] using hCert.source] at hmax
      have hrel := hstage.relator i hi
      obtain ⟨K, hperiod⟩ := hstage.fractional i hi
      have hlen := hstage.period_length i hi
      refine ⟨hmax, _, hrel, K, hperiod, ?_⟩
      rw [hlen, FreeGroup.invRev_length]
      simpa only [Finset.image_empty] using (hCert.original_bounds i.rev).1
    · rintro ⟨hmax, a, ha, K, hperiod, hlong⟩
      obtain ⟨hrel, hlen, ⟨J, hfrac⟩, _⟩ := inverse_rank_fractional_period_properties
        m n hm hn hbound r hr hprev a ha t.2.1 K hperiod
      have hOld : (FreeGroup.invRev t.2.2, FreeGroup.invRev t.2.1, FreeGroup.invRev t.1) ∈
          Set.range (familyOcc ∅) := by
        rw [hCert.complete]
        refine ⟨?_, _, hrel, J, hfrac, ?_⟩
        · simpa only [inv_inv] using
            (show IsMaximalRankOccurrence n r A⁻¹ t.1 t.2.1 t.2.2 from hmax).inv
              m n hm hn hbound r hprev
        · rw [hlen, FreeGroup.invRev_length]
          exact hlong
      obtain ⟨i, hi⟩ := hOld
      refine ⟨i.rev, ?_⟩
      simp only [Finset.image_empty, Fin.rev_rev, hi, FreeGroup.invRev_invRev]
  · intro i
    simpa only [Finset.image_empty, FreeGroup.invRev_length] using hCert.original_bounds i.rev
  · intro T
    simpa only [hactive] using hstages T
  · intro T i hi
    have hiNot : i ∉ T := (Finset.mem_sdiff.mp hi).2
    have hiOld : i.rev ∈ Finset.univ \ T.image Fin.rev :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hiNot ((hmem T i).mp h)⟩
    have hface := hCert.face (T.image Fin.rev) i.rev hiOld
    have hstage := hCert.stage (T.image Fin.rev)
    obtain ⟨K, hperiod⟩ := hstage.fractional i.rev hiOld
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Finset.image_insert] using
        (show IsRankTurn n r (words (T.image Fin.rev))
          (words (insert i.rev (T.image Fin.rev))) from hface.1).inv
            m n hm hn hbound r hr hprev
    · simpa only [Finset.image_insert] using rank_turn_output_inv m n hm hn hbound r hr hprev
        (words (insert i.rev (T.image Fin.rev))) (familyRoots (T.image Fin.rev) i.rev)
        (familyOcc (T.image Fin.rev) i.rev).1 (familyOcc (T.image Fin.rev) i.rev).2.1
        (familyOcc (T.image Fin.rev) i.rev).2.2 (hstage.relator i.rev hiOld) K hperiod hface.2.1
    · intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjNot : j ∉ T := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2
      have hjOld : j.rev ∈ (Finset.univ \ T.image Fin.rev).erase i.rev :=
        Finset.mem_erase.mpr ⟨fun heq => hji (Fin.rev_injective heq),
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hjNot ((hmem T j).mp h)⟩⟩
      have htransport := hface.2.2 j.rev hjOld
      simpa only [Fin.rev_rev, Finset.image_insert] using
        rank_turn_occurrence_transport_inv hm hn hbound hr hprev E i.rev j.rev (lengths j.rev)
          (words (insert i.rev (T.image Fin.rev)))
          (familyOcc (T.image Fin.rev) j.rev) (familyOcc (insert i.rev (T.image Fin.rev)) j.rev)
          (familyRoots (T.image Fin.rev) j.rev) (familyRoots (insert i.rev (T.image Fin.rev)) j.rev)
          (cores j.rev) (familyLeft (T.image Fin.rev) j.rev) (familyRight (T.image Fin.rev) j.rev)
          (familyLeft (insert i.rev (T.image Fin.rev)) j.rev)
          (familyRight (insert i.rev (T.image Fin.rev)) j.rev) htransport
  · intro T j
    have hside := hCert.sides (T.image Fin.rev) j.rev
    obtain ⟨K, hfrac⟩ := hside.fractional
    obtain ⟨hrel, hlen, hperiod, _⟩ := inverse_rank_fractional_period_properties
      m n hm hn hbound r hr hprev (sideRoots (T.image Fin.rev) j.rev) hside.relator
      (sideOcc (T.image Fin.rev) j.rev).2.1 K hfrac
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
          else insert j.rev (T.image Fin.rev))) (sideRoots (T.image Fin.rev) j.rev)
        (sideOcc (T.image Fin.rev) j.rev).1 (sideOcc (T.image Fin.rev) j.rev).2.1
        (sideOcc (T.image Fin.rev) j.rev).2.2 hside.relator K hfrac hside.output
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

end BurnsideX.Proof
