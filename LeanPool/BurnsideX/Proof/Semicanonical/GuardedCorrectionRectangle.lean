/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPrefixActions
public import LeanPool.BurnsideX.Proof.Turns.SingleGuardPrefixClasses

/-! # Constructing a correction from three guarded corners -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A literal retained current guard recovers the fourth word of a separated
mask square. The old quotient action is independent of the right mask;
canonical marker splicing makes the fourth candidate literal. -/
theorem rank_signed_right_mask_word_of_guarded_three_corners
    {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {cores : Fin N → List (Fin m × Bool)}
    {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : RankCoreHypotheses m n (s - 1) triangles)
    (hn : 16 ≤ n) (hs : 0 < s)
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j)
    (hNoInterior : ∀ k ∈ T, k ≤ i ∨ j ≤ k)
    (sourceHead outputHead Z sourceTail outputTail : List (Fin m × Bool))
    (hSource : A.toWord = sourceHead ++ Z ++ sourceTail)
    (hLeft : (words (T.filter (fun k => k ≤ i))).toWord = outputHead ++ Z ++ sourceTail)
    (hFinal : (words T).toWord = outputHead ++ Z ++ outputTail)
    (c : FreeGroup (Fin m)) (hc : IsPrimitive c)
    (hnot : c ^ n ∉ (⋃ q ≤ s - 1, relators n q))
    (hGuard : (List.replicate 15 c.toWord).flatten <:+: Z) :
    (words (T.filter (fun k => j ≤ k))).toWord = sourceHead ++ Z ++ outputTail := by
  classical
  let L := T.filter (fun k => k ≤ i)
  let R := T.filter (fun k => j ≤ k)
  have hSplit : L ∪ R = T := by
    ext k
    constructor
    · intro hk
      rcases Finset.mem_union.mp hk with hk | hk
      · exact (Finset.mem_filter.mp hk).1
      · exact (Finset.mem_filter.mp hk).1
    · intro hk
      rcases hNoInterior k hk with hkLeft | hkRight
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hk, hkLeft⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hk, hkRight⟩))
  have hKN : i.val + 1 ≤ N := i.isLt
  let S := Finset.univ.filter (fun k : Fin (i.val + 1) => Fin.castLE hKN k ∈ L)
  have hImage : S.image (Fin.castLE hKN) = L := by
    ext k
    constructor
    · intro hk
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hv).2
    · intro hk
      let v : Fin (i.val + 1) := ⟨k.val, by
        have hki := (Finset.mem_filter.mp hk).2
        change k.val ≤ i.val at hki
        omega⟩
      have hCast : Fin.castLE hKN v = k := Fin.ext rfl
      exact Finset.mem_image.mpr ⟨v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hCast] using hk⟩, hCast⟩
  have hRight (k : Fin N) (hk : k ∈ R) : i.val + 1 ≤ k.val := by
    have hjk := (Finset.mem_filter.mp hk).2
    change j.val ≤ k.val at hjk
    change i.val < j.val at hij
    omega
  have hAction := rank_certification_prefix_left_action_independent_of_right_mask
    hFamily hCore hSigned hn hs (i.val + 1) hKN R hRight S
  simp only [hImage, hSplit] at hAction
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ q ≤ s - 1, relators (m := m) n q))
  have hSourceGroup : A = FreeGroup.mk sourceHead * FreeGroup.mk Z * FreeGroup.mk sourceTail := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hSource
  have hLeftGroup : words L = FreeGroup.mk outputHead * FreeGroup.mk Z * FreeGroup.mk
      sourceTail := by
    simpa only [L, ← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hLeft
  have hFinalGroup : words T = FreeGroup.mk outputHead * FreeGroup.mk Z * FreeGroup.mk
      outputTail := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hFinal
  change f (words T) * (f (words R))⁻¹ = f (words L) * (f A)⁻¹ at hAction
  rw [hSourceGroup, hLeftGroup, hFinalGroup] at hAction
  simp only [map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left] at hAction
  have hClass : f (words R) = f (FreeGroup.mk (sourceHead ++ Z ++ outputTail)) := by
    have h := congrArg (fun x => f (FreeGroup.mk sourceHead) *
      ((f (FreeGroup.mk outputHead))⁻¹ * x) * f (words R)) hAction
    simpa only [← FreeGroup.mul_mk, map_mul, mul_assoc, inv_mul_cancel_left,
      mul_inv_cancel_left, inv_mul_cancel_right, mul_inv_cancel_right,
      inv_mul_cancel, mul_one, one_mul] using h.symm
  obtain ⟨before, after, hZ⟩ := hGuard
  have hSourceCanonical : FreeGroup.mk ((sourceHead ++ before) ++
      (List.replicate 15 c.toWord).flatten ++ (after ++ sourceTail)) ∈ canonicalWords n (s - 1) ∧
      FreeGroup.IsReduced ((sourceHead ++ before) ++
        (List.replicate 15 c.toWord).flatten ++ (after ++ sourceTail)) := by
    have hWord : A.toWord = (sourceHead ++ before) ++
        (List.replicate 15 c.toWord).flatten ++ (after ++ sourceTail) := by
      simpa only [← hZ, List.append_assoc] using hSource
    rw [← hWord, FreeGroup.mk_toWord]
    exact ⟨by simpa only [hFamily.source] using (hSigned.side ∅ i).canonical,
      FreeGroup.isReduced_toWord⟩
  have hFinalCanonical : FreeGroup.mk ((outputHead ++ before) ++
      (List.replicate 15 c.toWord).flatten ++ (after ++ outputTail)) ∈ canonicalWords n (s - 1) ∧
      FreeGroup.IsReduced ((outputHead ++ before) ++
        (List.replicate 15 c.toWord).flatten ++ (after ++ outputTail)) := by
    have hWord : (words T).toWord = (outputHead ++ before) ++
        (List.replicate 15 c.toWord).flatten ++ (after ++ outputTail) := by
      simpa only [← hZ, List.append_assoc] using hFinal
    rw [← hWord, FreeGroup.mk_toWord]
    exact ⟨(hSigned.side T i).canonical, FreeGroup.isReduced_toWord⟩
  have hSplice := canonicalWords_marker_splice hCore c hc hnot
    (sourceHead ++ before) (after ++ sourceTail) (outputHead ++ before) (after ++ outputTail)
    hSourceCanonical hFinalCanonical
  have hCandidate : FreeGroup.mk (sourceHead ++ Z ++ outputTail) ∈ canonicalWords n (s - 1) ∧
      FreeGroup.IsReduced (sourceHead ++ Z ++ outputTail) := by
    simpa only [← hZ, List.append_assoc] using hSplice
  have hEqual : words R = FreeGroup.mk (sourceHead ++ Z ++ outputTail) := by
    have hNormal := (hCore.classify _ _).mpr hClass
    rwa [hCore.fixed _ (hSigned.side R i).canonical, hCore.fixed _ hCandidate.1] at hNormal
  change (words R).toWord = _
  rw [hEqual, FreeGroup.toWord_mk, hCandidate.2.reduce_eq]

end BurnsideX.Proof
