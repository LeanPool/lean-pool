/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationSeparatedGuardProfiles
public import LeanPool.BurnsideX.Proof.Rank.PeriodicSpanBoundary
public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramRealization

/-! # Actual signed-label endpoints before a separated external guard -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two original markers, separated by an actual foreign periodic span of
at least two periods, construct the external guard AND all strict signed
endpoint bounds. The largest processed label is controlled by its actual
full complement diagram; earlier labels end before it, and later labels
retain their original right contexts. -/
theorem rank_certification_guard_and_bounds_at_every_mask_of_original_markers
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 2 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (selected : Finset (Fin J)) (first c a : FreeGroup (Fin m))
    (hFirst : first ^ n ∈ relators n r) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (r - 1) a)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (basePrefix between tail : List (Fin m × Bool)) (N : ℕ)
    (hBase : A.toWord = basePrefix ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hMarkers : ∀ i ∈ selected, ∃ P : List (Fin m × Bool),
      (familyOcc ∅ i).2.2 = P ++ (List.replicate 15 first.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail)
    (hSpan : between ++ (List.replicate 15 c.toWord).flatten <:+:
      (List.replicate N a.toWord).flatten)
    (hLong : 2 * a.toWord.length ≤ (between ++ (List.replicate 15 c.toWord).flatten).length) :
    ∀ S : Finset (Fin J), S ⊆ selected → ∃ outputHead : List (Fin m × Bool),
      (words S).toWord = outputHead ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      ∀ j ∈ selected, (signedOcc S j).1.length + (signedOcc S j).2.1.length <
        (outputHead ++ (List.replicate 15 c.toWord).flatten).length := by
  classical
  intro S hSselected
  obtain ⟨outputHead, hWord⟩ :=
    rank_certification_suffix_guard_at_every_mask_of_original_markers hm hn hbound (by omega) hprev
      hFamily hSigned selected first c hFirst basePrefix tail hBase
      (by intro i hi; obtain ⟨P, hP⟩ := hMarkers i hi; exact ⟨P, between, hP⟩) S hSselected
  have hFirstPos : 0 < first.toWord.length := List.length_pos_iff.mpr (fun heq =>
    (root_properties_of_pow_mem_relators n r (by omega) (by omega) first hFirst).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp heq))
  have hLeftBound (j : Fin J) (hj : j ∈ selected) (hleft : ∀ q ∈ S, q < j) :
      (signedOcc S j).1.length + (signedOcc S j).2.1.length <
        (outputHead ++ (List.replicate 15 c.toWord).flatten).length := by
    have hctx := hSigned.right_context_and_cap_eq_empty_of_left_mask j S hleft
    have horig := ((hSigned.side ∅ j).unprocessed (by simp)).1
    obtain ⟨P, hP⟩ := hMarkers j hj
    have hw := ((isMaximalRankOccurrence_iff n r (words S) _ _ _).mp (hSigned.side S j).maximal).2.1
    rw [hctx.1, horig, hP] at hw
    have hlen := congrArg List.length (hw.symm.trans hWord)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen ⊢
    omega
  refine ⟨outputHead, hWord, ?_⟩
  by_cases hEmpty : S = ∅
  · intro j hj
    exact hLeftBound j hj (by simp only [hEmpty, Finset.notMem_empty, false_implies, implies_true])
  have hNonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  let i := S.max' hNonempty
  let T := S.erase i
  have hi : i ∈ S := Finset.max'_mem S hNonempty
  have hiT : i ∉ T := Finset.notMem_erase i S
  have hInsert : insert i T = S := Finset.insert_erase hi
  have hLeft (q : Fin J) (hq : q ∈ T) : q < i :=
    lt_of_le_of_ne (Finset.le_max' S q (Finset.mem_erase.mp hq).2) (Finset.mem_erase.mp hq).1
  have hContext := hSigned.right_context_and_cap_eq_empty_of_left_mask i T hLeft
  have hOld := ((hSigned.side T i).unprocessed hiT).1
  have hOriginal := ((hSigned.side ∅ i).unprocessed (by simp)).1
  have hRight : (familyOcc T i).2.2 = (familyOcc ∅ i).2.2 := by
    simpa only [hOld, hOriginal] using hContext.1
  have hactive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiT⟩
  obtain ⟨K, hfrac⟩ := (hFamily.stage T).fractional i hactive
  have hNormal := (hFamily.face T i hactive).2.1
  rw [hInsert] at hNormal
  obtain ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀, hDiag₀⟩ := hSigned.processed_diagram S i hi
  have hPeriod := (hFamily.stage T).period_length i hactive
  obtain ⟨p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, _hD, hE, _hL, hR, _hRaw, hFullWord,
      hContainsStart, _hContainsEnd⟩ :=
    exists_full_rank_complement_diagram m n hm hn hbound r (by omega) hprev
      (words T) (words S) (familyRoots T i) (hFamily.stage T).canonical
      ((hFamily.stage T).relator i hactive)
      (familyOcc T i).1 (familyOcc T i).2.1 (familyOcc T i).2.2 K
      ((hFamily.stage T).maximal i hactive) hfrac
      ((hFamily.stage T).sixteen_periods hactive)
      ((hFamily.stage T).upper_le_n_sub_fortysix hactive) hNormal
      p₀ d₀₁ d₀₂ d₀₃ e₀ (signedRoots S i) middle₀ tail₀ (signedOcc S i)
      (by simpa only [T, hPeriod] using hDiag₀)
  obtain ⟨P, hMarkersI⟩ := hMarkers i (hSselected hi)
  obtain ⟨rest, _hFirstCut, _hRestNonempty, hq⟩ := second_rank_guard_retained_by_free_incoming_side
    (by omega) (by omega) first c e₂ q hFirst hE.free.2.1 P between tail
      (hR.symm.trans (hRight.trans hMarkersI))
  have hSpanWord : (words S).toWord =
      (p.toWord ++ d₃.toWord ++ middle ++ e₃.toWord ++ rest) ++
        (between ++ (List.replicate 15 c.toWord).flatten) ++ tail := by
    simpa only [hq, List.append_assoc] using hFullWord
  obtain ⟨I, hI⟩ := (hSigned.side S i).fractional
  have hiBound := rank_fractional_occurrence_ends_before_foreign_periodic_span m n hm hn hbound r
      hr hprev
    a (signedRoots S i) ha hcan hnot (hSigned.side S i).relator N I (words S)
    (p.toWord ++ d₃.toWord ++ middle ++ e₃.toWord ++ rest)
    (between ++ (List.replicate 15 c.toWord).flatten) tail
    (signedOcc S i).1 (signedOcc S i).2.1 (signedOcc S i).2.2 hSpanWord
    (((isMaximalRankOccurrence_iff n r (words S) _ _ _).mp (hSigned.side S i).maximal).2.1)
    hSpan hLong hI (by simp only [List.length_append]; omega)
  have hiBound' : (signedOcc S i).1.length + (signedOcc S i).2.1.length <
      (outputHead ++ (List.replicate 15 c.toWord).flatten).length := by
    have hlen := congrArg List.length (hSpanWord.symm.trans hWord)
    simp only [List.length_append] at hlen hiBound ⊢
    omega
  intro j hj
  rcases lt_trichotomy j i with hji | hji | hij
  · have hend := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hSigned.side S
      j).maximal).end_lt_of_start_lt (words S) _ _ _ _ _ _
      (hSigned.side S i).maximal (hSigned.ordered S hji)
    omega
  · simpa only [hji] using hiBound'
  · exact hLeftBound j hj (fun q hq => (Finset.le_max' S q hq).trans_lt hij)

end BurnsideX.Proof
