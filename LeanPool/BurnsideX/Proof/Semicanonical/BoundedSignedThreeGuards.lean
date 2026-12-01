/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ThreeGuardComplementTail
public import LeanPool.BurnsideX.Proof.Turns.IsolatedTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.RebasedSignedDiagrams
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationToggleTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationFamilyInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversion

/-! # Three guards at a bounded signed corner, including short ghosts -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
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
    (hFamily : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r - 1 → RankCoreHypotheses m n q triangles)

include hSigned hm hn hbound hr hprev

omit [DecidableRel E] in
/-- Isolated transport applies in either actual toggle direction when the
turned signed side itself satisfies the required upper bound. -/
theorem rank_signed_right_body_eq_after_bounded_isolated_left_toggle
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j)
    (hUpper : (signedOcc T i).2.1.length ≤ (n - 46) * (signedRoots T i).toWord.length)
    (hIso : IsRankIsolatedToRight n r (words T) (signedOcc T i) (signedOcc T j)) :
    (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1 = (signedOcc T j).2.1 := by
  classical
  obtain ⟨_, _, G, c, hc, hLeft, hRight, hMarker⟩ :=
    (isRankIsolatedToRight_iff n r (words T) _ _).mp hIso
  obtain ⟨K, hPeriod⟩ := (hSigned.side T i).fractional
  obtain ⟨B, L', _hTurn, hNormal, hMax⟩ := exists_isolated_turn_preserving_right
    m n hm hn hbound r hr hprev (words T) (signedRoots T i) c
      (hSigned.side T i).canonical (hSigned.side T i).relator hc
      (signedOcc T i).1 (signedOcc T i).2.1 G (signedOcc T j).2.1 (signedOcc T j).2.2 K
      (by simpa only [hRight] using (hSigned.side T i).maximal)
      (by simpa only [hLeft] using (hSigned.side T j).maximal) hPeriod
      (by have h := (hSigned.side T i).lower; rw [← (hSigned.side T i).period_length] at h; omega)
      (hUpper.trans (Nat.mul_le_mul_right _ (by omega))) hMarker
  have hB : B = words (if i ∈ T then T.erase i else insert i T) := hNormal.trans (by
    simpa only [hRight] using (hSigned.side T i).output.symm)
  rw [hB] at hMax
  have hFace := rank_certification_signed_toggle_transport hSigned T i j (ne_of_lt hij)
  have hContext := (hFace.after_context hij).1
  have hActual := (hSigned.side (if i ∈ T then T.erase i else insert i T) j).maximal
  rw [hContext] at hActual
  have hEq := maximalRankOccurrence_suffixLength_injOn n r
    (words (if i ∈ T then T.erase i else insert i T))
    (x₁ := ((signedOcc (if i ∈ T then T.erase i else insert i T) j).1,
      (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1, (signedOcc T j).2.2))
    (x₂ := (L', (signedOcc T j).2.1, (signedOcc T j).2.2)) hActual hMax rfl
  exact congrArg (fun x => x.2.1) hEq

omit [DecidableRel E] in
/-- The same literal statement for an actual right toggle. -/
theorem rank_signed_left_body_eq_after_bounded_isolated_right_toggle
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j)
    (hUpper : (signedOcc T j).2.1.length ≤ (n - 46) * (signedRoots T j).toWord.length)
    (hIso : IsRankIsolatedToRight n r (words T) (signedOcc T i) (signedOcc T j)) :
    (signedOcc (if j ∈ T then T.erase j else insert j T) i).2.1 = (signedOcc T i).2.1 := by
  obtain ⟨K, hPeriod⟩ := (hSigned.side T j).fractional
  obtain ⟨R', hMax⟩ := hIso.exists_left_occurrence_after_turn
    m n hm hn hbound r hr hprev (words T)
      (words (if j ∈ T then T.erase j else insert j T)) (signedRoots T j)
      (hSigned.side T j).canonical (hSigned.side T j).relator
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2 K hPeriod
      (by have h := (hSigned.side T j).lower; rw [← (hSigned.side T j).period_length] at h; omega)
      (hUpper.trans (Nat.mul_le_mul_right _ (by omega))) (hSigned.side T j).output
  have hFace := rank_certification_signed_toggle_transport hSigned T j i (ne_of_gt hij)
  have hContext := (hFace.before_context hij).1
  have hActual := (hSigned.side (if j ∈ T then T.erase j else insert j T) i).maximal
  rw [hContext] at hActual
  have hEq := maximalRankOccurrence_start_injOn n r
    (words (if j ∈ T then T.erase j else insert j T))
    (x₁ := ((signedOcc T i).1, (signedOcc (if j ∈ T then T.erase j else insert j T) i).2.1,
      (signedOcc (if j ∈ T then T.erase j else insert j T) i).2.2))
    (x₂ := ((signedOcc T i).1, (signedOcc T i).2.1, R')) hActual hMax rfl
  exact congrArg (fun x => x.2.1) hEq

include hFamily

/-- The actual bounded side may already be processed. Its stored inverse
diagram is recovered at the same cut, so the third guard survives without
assuming that either endpoint is eligible in the family on the output. -/
theorem rank_isolation_after_bounded_left_toggle_of_three_signed_guards
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j)
    (hUpper : (signedOcc T i).2.1.length ≤ (n - 46) * (signedRoots T i).toWord.length)
    (G before between₁ between₂ after : List (Fin m × Bool))
    (c d e : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (hd : d ^ n ∈ relators n r) (he : e ^ n ∈ relators n r)
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G)
    (hGuards : G = before ++ (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after) :
    IsRankIsolatedToRight n r (words (if i ∈ T then T.erase i else insert i T))
      (signedOcc (if i ∈ T then T.erase i else insert i T) i)
      (signedOcc (if i ∈ T then T.erase i else insert i T) j) := by
  have hWordI := ((isMaximalRankOccurrence_iff n r (words T) _ _ _).mp
    (hSigned.side T i).maximal).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n r (words T) _ _ _).mp
    (hSigned.side T j).maximal).2.1
  have hRight : (signedOcc T i).2.2 = G ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    apply List.append_cancel_left (as := (signedOcc T i).1 ++ (signedOcc T i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hMarker : (List.replicate 15 c.toWord).flatten <:+: G := by
    refine ⟨before, between₁ ++ (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after, ?_⟩
    simpa only [List.append_assoc] using hGuards.symm
  have hIso : IsRankIsolatedToRight n r (words T) (signedOcc T i) (signedOcc T j) :=
    (isRankIsolatedToRight_iff n r (words T) _ _).mpr
      ⟨(hSigned.side T i).maximal, (hSigned.side T j).maximal, G, c, hc, hGap, hRight, hMarker⟩
  have hJBody := rank_signed_right_body_eq_after_bounded_isolated_left_toggle
    hSigned hm hn hbound hr hprev T i j hij hUpper hIso
  have hJRight := ((rank_certification_signed_toggle_transport hSigned T i j
    (ne_of_lt hij)).after_context hij).1
  have hOriginalUpper (U : Finset (Fin N)) (k : Fin N) (hk : k ∉ U) :
      (familyOcc U k).2.1.length ≤ (n - 46) * (familyRoots U k).toWord.length :=
    (hFamily.stage U).upper_le_n_sub_fortysix (by
      simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using hk)
  obtain ⟨p, d₁, d₂, d₃, e₀, middle, tail, hDiag⟩ :=
    hSigned.exists_diagram_of_bounded_side hOriginalUpper hm hn hbound hr hprev T i hUpper
  obtain ⟨K, hPeriod⟩ := (hSigned.side T i).fractional
  have hDiag' : RankComplementDiagramHypotheses m n r (signedOcc T i).1
      ((signedRoots T i ^ n)⁻¹ * FreeGroup.mk (signedOcc T i).2.1).toWord
      (words (if i ∈ T then T.erase i else insert i T)) p d₁ d₂ d₃ e₀
      (signedRoots (if i ∈ T then T.erase i else insert i T) i) middle tail
      (signedOcc (if i ∈ T then T.erase i else insert i T) i) (signedRoots T i).toWord.length := by
    simpa only [(hSigned.side T i).period_length] using hDiag
  obtain ⟨gap, hTail⟩ := exists_third_guard_after_actual_complement m n hm hn hbound r hr hprev
    (words T) (words (if i ∈ T then T.erase i else insert i T)) (signedRoots T i)
      (hSigned.side T i).canonical (hSigned.side T i).relator
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2 K
      (hSigned.side T i).maximal hPeriod
      (by simpa only [(hSigned.side T i).period_length] using (hSigned.side T i).lower) hUpper
      (hSigned.side T i).output p d₁ d₂ d₃ e₀
      (signedRoots (if i ∈ T then T.erase i else insert i T) i) middle tail
      (signedOcc (if i ∈ T then T.erase i else insert i T) i) hDiag'
      c d e hc hd before between₁ between₂
      (after ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2)
      (by simpa only [hGuards, List.append_assoc] using hRight)
  let Gnew := gap ++ (List.replicate 15 e.toWord).flatten ++ after
  have hTailNew : (signedOcc (if i ∈ T then T.erase i else insert i T) i).2.2 = Gnew ++
      (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1 ++
      (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.2 := by
    simpa only [Gnew, hJBody, hJRight, List.append_assoc] using hTail
  have hWordINew := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp
    (hSigned.side (if i ∈ T then T.erase i else insert i T) i).maximal).2.1
  have hWordJNew := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp
    (hSigned.side (if i ∈ T then T.erase i else insert i T) j).maximal).2.1
  apply (isRankIsolatedToRight_iff n r _ _ _).mpr
  refine ⟨(hSigned.side (if i ∈ T then T.erase i else insert i T) i).maximal,
    (hSigned.side (if i ∈ T then T.erase i else insert i T) j).maximal, Gnew, e, he, ?_, hTailNew,
        ?_⟩
  · apply List.append_cancel_right (bs :=
      (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1 ++
        (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.2)
    simpa only [hTailNew, List.append_assoc] using hWordJNew.symm.trans hWordINew
  · exact ⟨gap, after, rfl⟩

/-- Reflection keeps the SAME signed face and its current endpoint phase;
the right reference side alone needs the upper bound. -/
theorem rank_isolation_after_bounded_right_toggle_of_three_signed_guards
    (T : Finset (Fin N)) (i j : Fin N) (hij : i < j)
    (hUpper : (signedOcc T j).2.1.length ≤ (n - 46) * (signedRoots T j).toWord.length)
    (G before between₁ between₂ after : List (Fin m × Bool))
    (c d e : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (hd : d ^ n ∈ relators n r) (he : e ^ n ∈ relators n r)
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G)
    (hGuards : G = before ++ (List.replicate 15 c.toWord).flatten ++ between₁ ++
      (List.replicate 15 d.toWord).flatten ++ between₂ ++
      (List.replicate 15 e.toWord).flatten ++ after) :
    IsRankIsolatedToRight n r (words (if j ∈ T then T.erase j else insert j T))
      (signedOcc (if j ∈ T then T.erase j else insert j T) i)
      (signedOcc (if j ∈ T then T.erase j else insert j T) j) := by
  classical
  have hFamilyInv := rank_certification_family_inv hm hn hbound hr hprev hFamily
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound hr hprev hFamily hSigned
  have hMirror (U : Finset (Fin N)) : (U.image Fin.rev).image Fin.rev = U := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hMem : j.rev ∈ T.image Fin.rev ↔ j ∈ T := by
    constructor
    · intro h
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp h
      exact Fin.rev_injective hkj ▸ hk
    · intro h
      exact Finset.mem_image.mpr ⟨j, h, rfl⟩
  have hToggle : (if j.rev ∈ T.image Fin.rev then (T.image Fin.rev).erase j.rev
      else insert j.rev (T.image Fin.rev)).image Fin.rev =
      (if j ∈ T then T.erase j else insert j T) := by
    by_cases hj : j ∈ T
    · simp only [ite_eq_left hj, ite_eq_left (hMem.mpr hj), Finset.image_erase Fin.rev_injective,
        hMirror, Fin.rev_rev]
    · simp only [ite_eq_right hj, ite_eq_right (fun h => hj (hMem.mp h)), Finset.image_insert,
        hMirror, Fin.rev_rev]
  have hWordI := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hSigned.side T i).maximal).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n r _ _ _ _).mp (hSigned.side T j).maximal).2.1
  have hRight : (signedOcc T i).2.2 = G ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    apply List.append_cancel_left (as := (signedOcc T i).1 ++ (signedOcc T i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hGapInv : FreeGroup.invRev (signedOcc T i).2.2 =
      FreeGroup.invRev (signedOcc T j).2.2 ++ FreeGroup.invRev (signedOcc T j).2.1 ++
          FreeGroup.invRev G := by
    simpa only [FreeGroup.invRev_append, List.append_assoc] using congrArg FreeGroup.invRev hRight
  have hcInv : c⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (c ^ n) hc
  have hdInv : d⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (d ^ n) hd
  have heInv : e⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (e ^ n) he
  have hInv := rank_isolation_after_bounded_left_toggle_of_three_signed_guards hFamilyInv hSignedInv
    hm hn hbound hr hprev (T.image Fin.rev) j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    (by
      have hLen := (hSignedInv.side (T.image Fin.rev) j.rev).period_length
      dsimp only at hLen ⊢
      simp only [hMirror, Fin.rev_rev, FreeGroup.invRev_length] at hLen ⊢
      rw [hLen]
      simpa only [(hSigned.side T j).period_length] using hUpper)
    (FreeGroup.invRev G) (FreeGroup.invRev after) (FreeGroup.invRev between₂)
    (FreeGroup.invRev between₁) (FreeGroup.invRev before)
    e⁻¹ d⁻¹ c⁻¹ heInv hdInv hcInv
    (by simpa only [hMirror, Fin.rev_rev] using hGapInv)
    (by simp only [hGuards, FreeGroup.invRev_append, invRev_flatten_replicate,
      ← FreeGroup.toWord_inv, List.append_assoc])
  dsimp only at hInv
  simp only [hToggle, Fin.rev_rev] at hInv
  simpa only [inv_inv, FreeGroup.invRev_invRev] using hInv.inv m n hm hn hbound r hr hprev

end

end BurnsideX.Proof
