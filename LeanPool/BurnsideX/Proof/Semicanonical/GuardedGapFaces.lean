/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.EndpointUniqueness
public import LeanPool.BurnsideX.Proof.Rank.ForeignGapIncomingAvoidance
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationFamilyInversion
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationInteractionBodies

/-! # Actual signed faces separated by a displayed current-rank guard -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N : ℕ} {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hCert : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
    familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hCert hSigned

/-- A literal current-rank guard in the ACTUAL gap protects the right
signed body, including a body already processed at this corner. -/
theorem rank_signed_right_body_eq_after_guarded_left_face
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hij : i < j)
    (G : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (hGuard : (List.replicate 15 c.toWord).flatten <:+: G) :
    (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1 := by
  classical
  have hiActive : i ∈ Finset.univ \ T := by simp only [Finset.mem_sdiff, Finset.mem_univ,
      true_and, hi, not_false_eq_true]
  have hStage := hCert.stage T
  have hUnprocessed := (hSigned.side T i).unprocessed hi
  have hUpper : (signedOcc T i).2.1.length ≤ (n - 30) * (signedRoots T i).toWord.length := by
    rw [hUnprocessed.1, hUnprocessed.2]
    exact (hStage.upper_le_n_sub_fortysix hiActive).trans
      (Nat.mul_le_mul_right _ (by omega : n - 46 ≤ n - 30))
  have hLower : 15 * (signedRoots T i).toWord.length ≤ (signedOcc T i).2.1.length := by
    rw [(hSigned.side T i).period_length]
    exact (Nat.mul_le_mul_right _ (by omega : 15 ≤ 16)).trans (hSigned.side T i).lower
  have hWordI := ((isMaximalRankOccurrence_iff n s (words T) _ _ _).mp
    (hSigned.side T i).maximal).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n s (words T) _ _ _).mp
    (hSigned.side T j).maximal).2.1
  have hSuffix : (signedOcc T i).2.2 = G ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    apply List.append_cancel_left (as := (signedOcc T i).1 ++ (signedOcc T i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  obtain ⟨K, hPeriod⟩ := (hSigned.side T i).fractional
  obtain ⟨B, L', _hTurn, hOutput, hNew⟩ := exists_isolated_turn_preserving_right
    m n hm hn hbound s hs hprev (words T) (signedRoots T i) c
    (hSigned.side T i).canonical (hSigned.side T i).relator hc
    (signedOcc T i).1 (signedOcc T i).2.1 G (signedOcc T j).2.1 (signedOcc T j).2.2 K
    (by simpa only [← hSuffix] using (hSigned.side T i).maximal)
    (by simpa only [← hGap] using (hSigned.side T j).maximal)
    hPeriod hLower hUpper hGuard
  have hB : B = words (insert i T) := hOutput.trans (by
    simpa only [hi, ite_false, hSuffix] using (hSigned.side T i).output.symm)
  rw [hB] at hNew
  have hContext := (hSigned.face T i hi j (ne_of_gt hij)).after_context hij
  have hActual := (hSigned.side (insert i T) j).maximal
  rw [hContext.1] at hActual
  have hEqual : (L', (signedOcc T j).2.1, (signedOcc T j).2.2) =
      ((signedOcc (insert i T) j).1, (signedOcc (insert i T) j).2.1, (signedOcc T j).2.2) :=
    maximalRankOccurrence_suffixLength_injOn n s (words (insert i T)) hNew hActual rfl
  exact (congrArg (fun t => t.2.1) hEqual).symm

/-- The same actual-gap protection in the other direction.  Its proof
uses the left correcting side and preserves the supplied starting cut. -/
theorem rank_signed_left_body_eq_after_guarded_right_face
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (T : Finset (Fin N)) (i j : Fin N) (hj : j ∉ T) (hij : i < j)
    (G : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (hGuard : (List.replicate 15 c.toWord).flatten <:+: G) :
    (signedOcc (insert j T) i).2.1 = (signedOcc T i).2.1 := by
  classical
  have hjActive : j ∈ Finset.univ \ T := by simp only [Finset.mem_sdiff, Finset.mem_univ,
      true_and, hj, not_false_eq_true]
  have hStage := hCert.stage T
  have hUnprocessed := (hSigned.side T j).unprocessed hj
  have hUpper : (signedOcc T j).2.1.length ≤ (n - 30) * (signedRoots T j).toWord.length := by
    rw [hUnprocessed.1, hUnprocessed.2]
    exact (hStage.upper_le_n_sub_fortysix hjActive).trans
      (Nat.mul_le_mul_right _ (by omega : n - 46 ≤ n - 30))
  have hLower : 15 * (signedRoots T j).toWord.length ≤ (signedOcc T j).2.1.length := by
    rw [(hSigned.side T j).period_length]
    exact (Nat.mul_le_mul_right _ (by omega : 15 ≤ 16)).trans (hSigned.side T j).lower
  have hWordI := ((isMaximalRankOccurrence_iff n s (words T) _ _ _).mp
    (hSigned.side T i).maximal).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n s (words T) _ _ _).mp
    (hSigned.side T j).maximal).2.1
  have hSuffix : (signedOcc T i).2.2 = G ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    apply List.append_cancel_left (as := (signedOcc T i).1 ++ (signedOcc T i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  obtain ⟨K, hPeriod⟩ := (hSigned.side T j).fractional
  obtain ⟨B, R', _hTurn, hOutput, hNew⟩ := exists_isolated_turn_preserving_left
    m n hm hn hbound s hs hprev (words T) (signedRoots T j) c
    (hSigned.side T j).canonical (hSigned.side T j).relator hc
    (signedOcc T i).1 (signedOcc T i).2.1 G (signedOcc T j).2.1 (signedOcc T j).2.2 K
    (by simpa only [← hSuffix] using (hSigned.side T i).maximal)
    (by simpa only [← hGap] using (hSigned.side T j).maximal)
    hPeriod hLower hUpper hGuard
  have hB : B = words (insert j T) := hOutput.trans (by
    simpa only [hj, ite_false, ← hGap] using (hSigned.side T j).output.symm)
  rw [hB] at hNew
  have hContext := (hSigned.face T j hj i (ne_of_lt hij)).before_context hij
  have hActual := (hSigned.side (insert j T) i).maximal
  rw [hContext.1] at hActual
  have hEqual : ((signedOcc T i).1, (signedOcc T i).2.1, R') =
      ((signedOcc T i).1, (signedOcc (insert j T) i).2.1, (signedOcc (insert j T) i).2.2) :=
    maximalRankOccurrence_start_injOn n s (words (insert j T)) hNew hActual rfl
  exact (congrArg (fun t => t.2.1) hEqual).symm

/-- Four actual foreign periods in the source gap retain a current guard
between the SAME signed marks after turning the right one.  The left
body is first identified by isolated transport at its actual starting cut. -/
theorem rank_signed_gap_guard_after_right_face_of_four_foreign_periods
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (T : Finset (Fin N)) (i j : Fin N) (hj : j ∉ T) (hij : i < j)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k)) (hc : c ^ n ∈ relators n s)
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (before after : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
      before ++ (List.replicate 4 a.toWord).flatten ++ after) :
    (signedOcc (insert j T) i).2.1 = (signedOcc T i).2.1 ∧
      ∃ G : List (Fin m × Bool),
        (signedOcc (insert j T) j).1 = (signedOcc (insert j T) i).1 ++
          (signedOcc (insert j T) i).2.1 ++ G ∧
        (List.replicate 15 c.toWord).flatten <:+: G := by
  classical
  have hAPrefix : a.toWord <+: (List.replicate 4 a.toWord).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using
      flatten_replicate_prefix a.toWord (by omega : 1 ≤ 4)
  have hGuard : (List.replicate 15 c.toWord).flatten <:+:
      before ++ (List.replicate 4 a.toWord).flatten ++ after :=
    hMarker.trans (hAPrefix.isInfix.trans ⟨before, after, rfl⟩)
  have hGap' : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
      (before ++ (List.replicate 4 a.toWord).flatten ++ after) := by
    simpa only [List.append_assoc] using hGap
  have hBody := rank_signed_left_body_eq_after_guarded_right_face hCert hSigned
    hm hn hbound (by omega) hprev T i j hj hij _ hGap' c hc hGuard
  have hPrefix := ((hSigned.face T j hj i (ne_of_lt hij)).before_context hij).1
  obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hDiag⟩ :=
    hSigned.processed_diagram (insert j T) j (Finset.mem_insert_self _ _)
  have hUnprocessed := (hSigned.side T j).unprocessed hj
  let P := (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ before
  have hSourceLeft : (familyOcc ((insert j T).erase j) j).1 =
      P ++ (List.replicate 4 a.toWord).flatten ++ after := by
    simpa only [Finset.erase_insert hj, hUnprocessed.1, P]
      using hGap
  have hAvoid : ¬a.toWord <:+: d₁.toWord := by
    intro hInfix
    exact (isPowerFreeModulo_iff n (s - 1) 15 d₁).mp (IsCanonicalTriangle.free hDiag.triangle).1 c
      (root_properties_of_pow_mem_relators n s (by omega) (by omega) c hc).1
      (relator_not_mem_earlier_of_definition n s (by omega) (by omega) (c ^ n) hc)
      (hMarker.trans hInfix)
  obtain ⟨hRetained, hStart⟩ :=
    rank_foreign_periodic_gap_before_actual_complement_of_incoming_avoidance
      hm hn hbound hs hprev a ha hcan hnot _ _ P after hSourceLeft
        (words (insert j T)) p d₁ d₂ d₃ e (signedRoots (insert j T) j) middle tail
          (signedOcc (insert j T) j) (lengths j) hDiag hAvoid
  have hLeftLength : ((signedOcc (insert j T) i).1 ++
      (signedOcc (insert j T) i).2.1).length ≤ P.length := by
    simp only [hPrefix, hBody, P, List.length_append]
    omega
  have hLeftWord := ((isMaximalRankOccurrence_iff n s (words (insert j T)) _ _ _).mp
    (hSigned.side (insert j T) i).maximal).2.1
  have hRightWord := ((isMaximalRankOccurrence_iff n s (words (insert j T)) _ _ _).mp
    (hSigned.side (insert j T) j).maximal).2.1
  have hLeftPrefix : (signedOcc (insert j T) i).1 ++ (signedOcc (insert j T) i).2.1 <+:
      (words (insert j T)).toWord := ⟨(signedOcc (insert j T) i).2.2, hLeftWord.symm⟩
  have hRightPrefix : (signedOcc (insert j T) j).1 <+: (words (insert j T)).toWord :=
    ⟨(signedOcc (insert j T) j).2.1 ++ (signedOcc (insert j T) j).2.2,
      by simpa only [List.append_assoc] using hRightWord.symm⟩
  obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le hLeftPrefix hRightPrefix
    (by omega)
  refine ⟨hBody, G, hG.symm, ?_⟩
  obtain ⟨beforeMarker, afterMarker, hMarkerCut⟩ := hMarker
  obtain ⟨rest, hRest⟩ := hRetained
  have hThree : (List.replicate 3 a.toWord).flatten =
      a.toWord ++ (List.replicate 2 a.toWord).flatten := by
    rw [show 3 = 1 + 2 from rfl, List.replicate_add, List.flatten_append]
    simp only [List.replicate_one, List.flatten_singleton]
  have hMarkerWord : (words (insert j T)).toWord = (P ++ beforeMarker) ++
      (List.replicate 15 c.toWord).flatten ++
        (afterMarker ++ (List.replicate 2 a.toWord).flatten ++ rest) := by
    calc
      _ = (P ++ (List.replicate 3 a.toWord).flatten) ++ rest := hRest.symm
      _ = _ := by rw [hThree, ← hMarkerCut]; simp only [List.append_assoc]
  have hGapWord : (words (insert j T)).toWord =
      ((signedOcc (insert j T) i).1 ++ (signedOcc (insert j T) i).2.1) ++ G ++
        ((signedOcc (insert j T) j).2.1 ++ (signedOcc (insert j T) j).2.2) := by
    simpa only [← hG, List.append_assoc] using hRightWord
  apply isInfix_of_literal_interval_containment (words (insert j T)).toWord
    (P ++ beforeMarker) (List.replicate 15 c.toWord).flatten
    (afterMarker ++ (List.replicate 2 a.toWord).flatten ++ rest)
    ((signedOcc (insert j T) i).1 ++ (signedOcc (insert j T) i).2.1) G
    ((signedOcc (insert j T) j).2.1 ++ (signedOcc (insert j T) j).2.2)
    hMarkerWord hGapWord
  · simp only [List.length_append] at hLeftLength ⊢
    omega
  · have hGLength := congrArg List.length hG
    have hMarkerLength := congrArg List.length hMarkerCut
    simp only [List.length_append] at hGLength hMarkerLength ⊢
    omega

/-- Reflect the SAME signed cube to retain a guard after turning the left
mark.  The inverse period is used only with the earlier-rank core laws. -/
theorem rank_signed_gap_guard_after_left_face_of_four_foreign_periods
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hij : i < j)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k)) (hc : c ^ n ∈ relators n s)
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (before after : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
      before ++ (List.replicate 4 a.toWord).flatten ++ after) :
    (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1 ∧
      ∃ G : List (Fin m × Bool),
        (signedOcc (insert i T) j).1 = (signedOcc (insert i T) i).1 ++
          (signedOcc (insert i T) i).2.1 ++ G ∧
        (List.replicate 15 c.toWord).flatten <:+: G := by
  classical
  have hCertInv := rank_certification_family_inv hm hn hbound (by omega : 0 < s) hprev hCert
  have hSignedInv := rank_certification_signed_family_inv hm hn hbound (by omega : 0 < s)
    hprev hCert hSigned
  have hMirror (U : Finset (Fin N)) : (U.image Fin.rev).image Fin.rev = U := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hiInv : i.rev ∉ T.image Fin.rev := by
    intro hmem
    obtain ⟨k, hk, hki⟩ := Finset.mem_image.mp hmem
    exact hi (Fin.rev_injective hki ▸ hk)
  have hcInv : c⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega) hprev (c ^ n) hc
  have hNotInv : a⁻¹ ^ n ∉ (⋃ k ≤ s, relators n k) := by
    intro hmem
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hks, hrel⟩ := Set.mem_iUnion.mp hk
    have hback : a ^ n ∈ relators n k := by
      by_cases hk0 : k = 0
      · subst k
        rw [relators_zero, Set.mem_singleton_iff] at hrel ⊢
        simpa only [inv_pow, inv_inv, inv_one] using congrArg Inv.inv hrel
      · simpa only [inv_pow, inv_inv] using relators_inv_of_core n k (by omega) (by omega)
          (fun q hq => hprev q (by omega)) (a⁻¹ ^ n) hrel
    exact hnot (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hks, hback⟩⟩)
  have hMarkerInv : (List.replicate 15 c⁻¹.toWord).flatten <:+: a⁻¹.toWord := by
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using invRev_isInfix hMarker
  have hWordI := ((isMaximalRankOccurrence_iff n s (words T) _ _ _).mp
    (hSigned.side T i).maximal).2.1
  have hWordJ := ((isMaximalRankOccurrence_iff n s (words T) _ _ _).mp
    (hSigned.side T j).maximal).2.1
  have hSuffix : (signedOcc T i).2.2 = before ++ (List.replicate 4 a.toWord).flatten ++
      after ++ (signedOcc T j).2.1 ++ (signedOcc T j).2.2 := by
    apply List.append_cancel_left (as := (signedOcc T i).1 ++ (signedOcc T i).2.1)
    simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
  have hGapInv : FreeGroup.invRev (signedOcc T i).2.2 =
      FreeGroup.invRev (signedOcc T j).2.2 ++ FreeGroup.invRev (signedOcc T j).2.1 ++
        FreeGroup.invRev after ++ (List.replicate 4 a⁻¹.toWord).flatten ++ FreeGroup.invRev
            before := by
    simpa only [FreeGroup.invRev_append, invRev_flatten_replicate, ← FreeGroup.toWord_inv,
      List.append_assoc] using congrArg FreeGroup.invRev hSuffix
  have hInv := rank_signed_gap_guard_after_right_face_of_four_foreign_periods hCertInv hSignedInv
    hm hn hbound hs hprev (T.image Fin.rev) j.rev i.rev hiInv (Fin.rev_lt_rev.mpr hij)
    a⁻¹ c⁻¹ ha.inv (IsCyclicallyCanonical.inv_of_core hprev hcan) hNotInv hcInv hMarkerInv
    (FreeGroup.invRev after) (FreeGroup.invRev before)
    (by simpa only [hMirror, Fin.rev_rev] using hGapInv)
  dsimp only at hInv
  simp only [Finset.image_insert, hMirror, Fin.rev_rev] at hInv
  obtain ⟨hBodyInv, G, hGapInvNew, hGuardInv⟩ := hInv
  have hBody : (signedOcc (insert i T) j).2.1 = (signedOcc T j).2.1 := by
    simpa only [FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hBodyInv
  have hNewSuffix : (signedOcc (insert i T) i).2.2 = FreeGroup.invRev G ++
      (signedOcc (insert i T) j).2.1 ++ (signedOcc (insert i T) j).2.2 := by
    simpa only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] using
      congrArg FreeGroup.invRev hGapInvNew
  have hNewWordI := ((isMaximalRankOccurrence_iff n s (words (insert i T)) _ _ _).mp
    (hSigned.side (insert i T) i).maximal).2.1
  have hNewWordJ := ((isMaximalRankOccurrence_iff n s (words (insert i T)) _ _ _).mp
    (hSigned.side (insert i T) j).maximal).2.1
  refine ⟨hBody, FreeGroup.invRev G, ?_, ?_⟩
  · apply List.append_cancel_right (bs :=
      (signedOcc (insert i T) j).2.1 ++ (signedOcc (insert i T) j).2.2)
    simpa only [hNewSuffix, List.append_assoc] using hNewWordJ.symm.trans hNewWordI
  · simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv, inv_inv] using
      invRev_isInfix hGuardInv

/-- An actual four-period gap with a current marker blocks the policy's
OR interaction.  All four two-label corners are supplied by the same
signed family, and both processed-body cases use the retained guards above. -/
theorem rank_no_interaction_of_four_foreign_periods_in_actual_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words signedOcc
      signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (i j : Fin N) (hij : i < j)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k)) (hc : c ^ n ∈ relators n s)
    (hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord)
    (before after : List (Fin m × Bool))
    (hGap : (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++
      before ++ (List.replicate 4 a.toWord).flatten ++ after) : ¬interacts i j := by
  classical
  have hne : i ≠ j := ne_of_lt hij
  obtain ⟨hBodyJ₀, Gᵢ, hGapI, hGuardI⟩ :=
    rank_signed_gap_guard_after_left_face_of_four_foreign_periods hCert hSigned
      hm hn hbound hs hprev ∅ i j (Finset.notMem_empty _) hij a c ha hcan hnot hc hMarker
      before after hGap
  obtain ⟨hBodyI₀, Gⱼ, hGapJ, hGuardJ⟩ :=
    rank_signed_gap_guard_after_right_face_of_four_foreign_periods hCert hSigned
      hm hn hbound hs hprev ∅ i j (Finset.notMem_empty _) hij a c ha hcan hnot hc hMarker
      before after hGap
  simp only [Finset.insert_empty] at hBodyJ₀ hBodyI₀ hGapI hGapJ
  have hBodyJ₁ := rank_signed_right_body_eq_after_guarded_left_face hCert hSigned
    hm hn hbound (by omega) hprev {j} i j (by simpa only [Finset.mem_singleton] using hne)
      hij Gⱼ hGapJ c hc hGuardJ
  have hBodyI₁ := rank_signed_left_body_eq_after_guarded_right_face hCert hSigned
    hm hn hbound (by omega) hprev {i} i j (by simpa only [Finset.mem_singleton] using hne.symm)
      hij Gᵢ hGapI c hc hGuardI
  have hCases (T : Finset (Fin N)) (hT : T ⊆ {i, j}) :
      T = ∅ ∨ T = {i} ∨ T = {j} ∨ T = {i, j} := by
    rcases Finset.subset_singleton_iff.mp (Finset.subset_insert_iff.mp hT) with hErase | hErase
    · by_cases hi : i ∈ T
      · exact Or.inr (Or.inl (by simpa only [hErase, Finset.insert_empty] using
          (Finset.insert_erase hi).symm))
      · exact Or.inl (by simpa only [Finset.erase_eq_of_notMem hi] using hErase)
    · by_cases hi : i ∈ T
      · exact Or.inr (Or.inr (Or.inr (by simpa only [hErase] using (Finset.insert_erase hi).symm)))
      · exact Or.inr (Or.inr (Or.inl (by simpa only [Finset.erase_eq_of_notMem hi] using hErase)))
  have hNoJ (T : Finset (Fin N)) (hT : T ⊆ {i, j}) :
      (signedOcc T j).2.1.length =
        (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length := by
    rcases hCases T hT with rfl | rfl | rfl | rfl
    · simpa only [Finset.notMem_empty, ite_false, Finset.insert_empty] using
        (congrArg List.length hBodyJ₀).symm
    · simpa [hne] using congrArg List.length hBodyJ₀
    · simpa [hne] using (congrArg List.length hBodyJ₁).symm
    · simpa [hne] using congrArg List.length hBodyJ₁
  have hNoI (T : Finset (Fin N)) (hT : T ⊆ {i, j}) :
      (signedOcc T i).2.1.length =
        (signedOcc (if j ∈ T then T.erase j else insert j T) i).2.1.length := by
    rcases hCases T hT with rfl | rfl | rfl | rfl
    · simpa only [Finset.notMem_empty, ite_false, Finset.insert_empty] using
        (congrArg List.length hBodyI₀).symm
    · simpa [hne, hne.symm] using (congrArg List.length hBodyI₁).symm
    · simpa [hne, hne.symm] using congrArg List.length hBodyI₀
    · simpa [hne, hne.symm, Finset.pair_comm] using congrArg List.length hBodyI₁
  intro hEssential
  obtain ⟨_, T, hT, hChanged⟩ :=
    (rank_winner_interaction_iff_body_change hSigned sequence interacts allowedLeft allowedRight
      hPolicy i j).mp hEssential
  rcases hChanged with hChanged | hChanged
  · exact hChanged (hNoJ T hT)
  · exact hChanged (hNoI T hT)

end

end BurnsideX.Proof
