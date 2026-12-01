/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSignedCosts
public import LeanPool.BurnsideX.Proof.Turns.FamilyTransportUniqueness
public import LeanPool.BurnsideX.Proof.Turns.MarkedCuts

/-! # The same left action transports both actual oriented core cuts -/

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
    (hCore : RankCoreHypotheses m n (r - 1) triangles)
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words
      familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hCore hFamily hSigned

/-- A face on the left transports both own orientations by the SAME actual
conjugated relator. A face on the right preserves both prefix cuts literally.
The common multiplier is proved from the other face's retained left context
and aligned root; no assertion about a facing body's length is used. -/
theorem rank_certification_coupled_core_prefix_left_action
    (hn : 16 ≤ n) (hr : 0 < r) (j : Fin N)
    (T : Finset (Fin N)) (hT : T ⊆ Finset.univ.erase j)
    (i : Fin N) (hi : i ∈ Finset.univ.erase j \ T) :
    ∃ H : FreeGroup (Fin m), ∀ own : Bool,
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (FreeGroup.mk ((signedOcc (if own then insert j (insert i T) else insert i T) j).1 ++
          signedLeft (if own then insert j (insert i T) else insert i T) j)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators n k))
        (H * FreeGroup.mk ((signedOcc (if own then insert j T else T) j).1 ++
          signedLeft (if own then insert j T else T) j)) := by
  classical
  have hinot : i ∉ T := (Finset.mem_sdiff.mp hi).2
  have hijne : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hi).1
  have hjnot : j ∉ T := fun hj => Finset.notMem_erase j Finset.univ (hT hj)
  rcases lt_or_gt_of_ne hijne with hij | hji
  · let H := FreeGroup.mk (familyOcc T i).1 * (familyRoots T i ^ n)⁻¹ *
      (FreeGroup.mk (familyOcc T i).1)⁻¹
    have hiT : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hinot⟩
    have hjT : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjnot⟩
    have hiAfter : i ∈ (Finset.univ \ T).erase j := Finset.mem_erase.mpr ⟨hijne, hiT⟩
    have hjface := (hFamily.face T j hjT).2.2 i hiAfter
    have hleft := (hjface.before_context hij).1
    have hroot := hjface.root_eq_of_before hn hr hij ((hFamily.stage T).relator i hiT)
      ((hFamily.stage T).fractional i hiT) ((hFamily.stage T).core_decomposition i hiT)
      ((hFamily.stage T).period_length i hiT) ((hFamily.stage T).core_long i hiT)
    have hnormal (own : Bool) :
        words (if own then insert j (insert i T) else insert i T) =
          rankCanonicalForm n (r - 1) (H * words (if own then insert j T else T)) := by
      let U := if own then insert j T else T
      have hiU : i ∈ Finset.univ \ U := by
        cases own <;> simp only [U, Bool.false_eq_true, ite_false, ite_true]
        · exact hiT
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hijne, hinot]⟩
      have hword := ((isMaximalRankOccurrence_iff n r (words U)
        (familyOcc U i).1 (familyOcc U i).2.1 (familyOcc U i).2.2).mp
          ((hFamily.stage U).maximal i hiU)).2.1
      have hfactor : words U = FreeGroup.mk (familyOcc U i).1 *
          FreeGroup.mk (familyOcc U i).2.1 * FreeGroup.mk (familyOcc U i).2.2 := by
        simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword
      have hface := (hFamily.face U i hiU).2.1
      have hsameLeft : (familyOcc U i).1 = (familyOcc T i).1 := by
        cases own with
        | false => rfl
        | true => exact hleft
      have hsameRoot : familyRoots U i = familyRoots T i := by
        cases own with
        | false => rfl
        | true => exact hroot
      have hH : H = FreeGroup.mk (familyOcc U i).1 * (familyRoots U i ^ n)⁻¹ *
          (FreeGroup.mk (familyOcc U i).1)⁻¹ := by rw [hsameLeft, hsameRoot]
      have hnormalU : words (insert i U) = rankCanonicalForm n (r - 1) (H * words U) := by
        rw [hface]
        congr 1
        rw [hH, hfactor]
        simp only [mul_assoc, inv_mul_cancel_left]
      cases own <;> simpa only [U, Bool.false_eq_true, ite_false, ite_true,
        Finset.insert_comm i j] using hnormalU
    refine ⟨H, ?_⟩
    intro own
    let U := if own then insert j T else T
    let V := if own then insert j (insert i T) else insert i T
    have htransport := rank_certification_signed_face_at_fixed_side hSigned own j T hT i hi
    have hwordU : (words U).toWord =
        ((signedOcc U j).1 ++ signedLeft U j) ++
          (sideCores j own ++ (signedRight U j ++ (signedOcc U j).2.2)) := by
      have hw := ((isMaximalRankOccurrence_iff n r (words U)
        (signedOcc U j).1 (signedOcc U j).2.1 (signedOcc U j).2.2).mp
          (hSigned.side U j).maximal).2.1
      have hjown : (if j ∈ U then true else false) = own := by
        cases own <;> simp [U, hjnot]
      simpa only [hSigned.core_decomposition U j, hjown, List.append_assoc] using hw
    have hwordV : (words V).toWord =
        ((signedOcc V j).1 ++ signedLeft V j) ++
          (sideCores j own ++ (signedRight U j ++ (signedOcc U j).2.2)) := by
      have hw := ((isMaximalRankOccurrence_iff n r (words V)
        (signedOcc V j).1 (signedOcc V j).2.1 (signedOcc V j).2.2).mp
          (hSigned.side V j).maximal).2.1
      have hjown : (if j ∈ V then true else false) = own := by
        cases own <;> simp [V, hjnot, hijne.symm]
      have hR : (signedOcc V j).2.2 = (signedOcc U j).2.2 := (htransport.after_context hij).1
      have hQ : signedRight V j = signedRight U j := (htransport.after_context hij).2
      simpa only [hSigned.core_decomposition V j, hjown, hR, hQ,
        List.append_assoc] using hw
    exact prefix_coset_of_normalized_left_action hCore (words U) (words V) H
      ((signedOcc U j).1 ++ signedLeft U j) ((signedOcc V j).1 ++ signedLeft V j)
      (sideCores j own ++ (signedRight U j ++ (signedOcc U j).2.2))
      hwordU hwordV (hnormal own)
  · refine ⟨1, ?_⟩
    intro own
    have htransport := rank_certification_signed_face_at_fixed_side hSigned own j T hT i hi
    rw [(htransport.before_context hji).1, (htransport.before_context hji).2, one_mul]

/-- The old-quotient relative element between the two actual protected-core
cuts survives every other-label face. This is equality of actual quotient
elements rather than merely a rotation identity for the period words. -/
theorem rank_certification_coupled_core_cut_relative_class_face
    (hn : 16 ≤ n) (hr : 0 < r) (j : Fin N)
    (T : Finset (Fin N)) (hT : T ⊆ Finset.univ.erase j)
    (i : Fin N) (hi : i ∈ Finset.univ.erase j \ T) :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
    (f (FreeGroup.mk ((signedOcc (insert i T) j).1 ++ signedLeft (insert i T) j)))⁻¹ *
      f (FreeGroup.mk ((signedOcc (insert j (insert i T)) j).1 ++
        signedLeft (insert j (insert i T)) j)) =
    (f (FreeGroup.mk ((signedOcc T j).1 ++ signedLeft T j)))⁻¹ *
      f (FreeGroup.mk ((signedOcc (insert j T) j).1 ++ signedLeft (insert j T) j)) := by
  obtain ⟨H, hH⟩ := rank_certification_coupled_core_prefix_left_action hCore hFamily hSigned
    hn hr j T hT i hi
  have hfalse := hH false
  have htrue := hH true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hfalse htrue
  dsimp only
  rw [hfalse, htrue, map_mul, map_mul, mul_inv_rev]
  simp only [mul_assoc, inv_mul_cancel_left]

end

/-- The actual correcting triangle identifies the relative quotient class
of any two positioned core cuts by its removed and prolonged cap words.
All four words are retained separately; their concatenation is not assumed
power-free, and no length-only inference supplies this identity. -/
theorem rank_complement_diagram_relative_core_cut_coset {m n r : ℕ}
    {L V : List (Fin m × Bool)} {B p d₁ d₂ d₃ e root : FreeGroup (Fin m)}
    {middle tail : List (Fin m × Bool)}
    {observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {d : ℕ}
    (h : RankComplementDiagramHypotheses m n r L V B p d₁ d₂ d₃ e root
      middle tail observer d)
    (removed cap alpha beta : List (Fin m × Bool))
    (hremoved : removed = d₂.toWord)
    (hcap : observer.1 ++ cap = p.toWord ++ d₃.toWord) :
    let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
    (f (FreeGroup.mk (L ++ alpha)))⁻¹ * f (FreeGroup.mk (observer.1 ++ beta)) =
      (f (FreeGroup.mk alpha))⁻¹ * f (FreeGroup.mk removed) *
        (f (FreeGroup.mk cap))⁻¹ * f (FreeGroup.mk beta) := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ k ≤ r - 1, relators (m := m) n k))
  have htriangle : f (d₁ * d₂) = f d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using
      ((isCanonicalTriangle_iff n (r - 1) d₁ d₂ d₃).mp h.triangle).2.2.2
  have htriangleMul : f d₁ * f d₂ = f d₃ := by simpa only [map_mul] using htriangle
  have hL : FreeGroup.mk L = p * d₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk h.left
  have hcapGroup : FreeGroup.mk observer.1 * FreeGroup.mk cap = p * d₃ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hcap
  have hprefix : f (FreeGroup.mk observer.1) * f (FreeGroup.mk cap) =
      f (FreeGroup.mk L) * f (FreeGroup.mk removed) := by
    rw [← map_mul, hcapGroup, hL, hremoved, FreeGroup.mk_toWord]
    simp only [map_mul, mul_assoc, htriangleMul]
  have hstart : f (FreeGroup.mk observer.1) =
      f (FreeGroup.mk L) * f (FreeGroup.mk removed) * (f (FreeGroup.mk cap))⁻¹ := by
    rw [← hprefix]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  change (f (FreeGroup.mk (L ++ alpha)))⁻¹ * f (FreeGroup.mk (observer.1 ++ beta)) =
    (f (FreeGroup.mk alpha))⁻¹ * f (FreeGroup.mk removed) *
      (f (FreeGroup.mk cap))⁻¹ * f (FreeGroup.mk beta)
  simp only [← FreeGroup.mul_mk, map_mul, hstart, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

end BurnsideX.Proof
