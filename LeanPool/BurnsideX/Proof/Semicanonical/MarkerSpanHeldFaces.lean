/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.TwoHeldForeignPower

/-! # Retain whole copies from an actual span of periodic current markers

The FINAL marker prevents the first incoming cap from swallowing the
preceding complete copies.  The FIRST marker protects the left mark and
prevents the second incoming cap from swallowing the next copies.  No
complete final marker is asserted to survive the two faces.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
  {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
  {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
    familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n s N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)

include hSigned hbound hs in
omit [DecidableRel E] in
private theorem marker_span_prefix_retained_after_right_face
    (T : Finset (Fin N)) (j : Fin N) (hj : j ∉ T)
    (a c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (copies : ℕ) (P after : List (Fin m × Bool))
    (hSource : (signedOcc T j).1 = P ++ (List.replicate copies a.toWord).flatten ++
      (List.replicate 15 c.toWord).flatten ++ after) :
    P ++ (List.replicate copies a.toWord).flatten <+: (words (insert j T)).toWord := by
  classical
  obtain ⟨p, d₁, d₂, d₃, e, middle, tail, hDiag⟩ :=
    hSigned.processed_diagram (insert j T) j (Finset.mem_insert_self _ _)
  have hOriginal := (hSigned.side T j).unprocessed hj
  have hSource' : (familyOcc ((insert j T).erase j) j).1 =
      (P ++ (List.replicate copies a.toWord).flatten) ++
        (List.replicate 15 c.toWord).flatten ++ after := by
    simpa only [Finset.erase_insert hj, hOriginal.1] using hSource
  have hAvoid : ¬(List.replicate 15 c.toWord).flatten <:+: d₁.toWord :=
    (isPowerFreeModulo_iff n (s - 1) 15 d₁).mp (IsCanonicalTriangle.free hDiag.triangle).1 c
      (root_properties_of_pow_mem_relators n s (by omega) (by omega) c hc).1
      (relator_not_mem_earlier_of_definition n s (by omega) (by omega) (c ^ n) hc)
  have hPast : (P ++ (List.replicate copies a.toWord).flatten).length < p.toWord.length := by
    by_contra hBefore
    apply hAvoid
    apply isInfix_of_literal_interval_containment (familyOcc ((insert j T).erase j) j).1
      (P ++ (List.replicate copies a.toWord).flatten) (List.replicate 15 c.toWord).flatten after
      p.toWord d₁.toWord [] hSource' (by simpa only [List.append_nil] using hDiag.left) (by omega)
    have hSourceLength := congrArg List.length hSource'
    have hCapLength := congrArg List.length hDiag.left
    simp only [List.length_append] at hSourceLength hCapLength ⊢
    omega
  have hPrefix : P ++ (List.replicate copies a.toWord).flatten <+:
      (familyOcc ((insert j T).erase j) j).1 :=
    ⟨(List.replicate 15 c.toWord).flatten ++ after,
      by simpa only [List.append_assoc] using hSource'.symm⟩
  have hP : p.toWord <+: (familyOcc ((insert j T).erase j) j).1 := ⟨d₁.toWord, hDiag.left.symm⟩
  exact (List.prefix_of_prefix_length_le hPrefix hP hPast.le).trans
    ⟨d₃.toWord ++ middle ++ tail, by simpa only [List.append_assoc] using hDiag.word.symm⟩

include hm hn hbound hs hprev hFamily hSigned in
/-- A span of `copies+1` actual phase-aligned current markers retains
`copies-1` whole blocks through either choice of the two held faces.
The supplied final marker is used only to bound the first incoming cap. -/
theorem rank_marker_span_retained_at_cut_after_optional_held_faces
    (T : Finset (Fin N)) (i j : Fin N) (hi : i ∉ T) (hj : j ∉ T) (hij : i < j)
    (a c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (H : List (Fin m × Bool))
    (hBlock : a.toWord = (List.replicate 15 c.toWord).flatten ++ H)
    (copies : ℕ) (hCopies : 1 ≤ copies) (before after : List (Fin m × Bool))
    (hGap : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
      before ++ (List.replicate copies a.toWord).flatten ++
        (List.replicate 15 c.toWord).flatten ++ after)
    (ownLeft ownRight : Bool) :
    ∃ P Q : List (Fin m × Bool),
      (words (if ownLeft then insert i (if ownRight then insert j T else T)
        else if ownRight then insert j T else T)).toWord =
        P ++ (List.replicate (copies - 1) a.toWord).flatten ++ Q ∧
      (signedOcc (if ownLeft then insert i (if ownRight then insert j T else T)
        else if ownRight then insert j T else T) i).1.length ≤ P.length ∧
      (ownLeft = false → (signedOcc (if ownLeft then insert i (if ownRight then insert j T else T)
        else if ownRight then insert j T else T) i).1.length +
        (signedOcc (if ownLeft then insert i (if ownRight then insert j T else T)
        else if ownRight then insert j T else T) i).2.1.length ≤ P.length) ∧
      (ownLeft = false → P = (signedOcc (if ownLeft then insert i (if ownRight then insert j T
          else T)
        else if ownRight then insert j T else T) i).1 ++
        (signedOcc (if ownLeft then insert i (if ownRight then insert j T else T)
        else if ownRight then insert j T else T) i).2.1 ++ before) := by
  classical
  have hMarker : (List.replicate 15 c.toWord).flatten <:+: a.toWord :=
    (show (List.replicate 15 c.toWord).flatten <+: a.toWord from ⟨H, hBlock.symm⟩).isInfix
  let U := if ownRight then insert j T else T
  have hiU : i ∉ U := by
    cases ownRight
    · exact hi
    · change i ∉ insert j T
      simpa only [Finset.mem_insert] using not_or_intro (ne_of_lt hij) hi
  have hSuffix : ∃ retainedTail : List (Fin m × Bool),
      (signedOcc U i).2.2 = before ++ (List.replicate copies a.toWord).flatten ++ retainedTail := by
    cases ownRight
    · change ∃ retainedTail, (signedOcc T i).2.2 =
        before ++ (List.replicate copies a.toWord).flatten ++ retainedTail
      refine ⟨(List.replicate 15 c.toWord).flatten ++ after ++
        (signedOcc T j).2.1 ++ (signedOcc T j).2.2, ?_⟩
      have hWordI := ((isMaximalRankOccurrence_iff n s (words T) _ _ _).mp
        (hSigned.side T i).maximal).2.1
      have hWordJ := ((isMaximalRankOccurrence_iff n s (words T) _ _ _).mp
        (hSigned.side T j).maximal).2.1
      apply List.append_cancel_left (as := (signedOcc T i).1 ++ (signedOcc T i).2.1)
      simpa only [hGap, List.append_assoc] using hWordI.symm.trans hWordJ
    · change ∃ retainedTail, (signedOcc (insert j T) i).2.2 =
        before ++ (List.replicate copies a.toWord).flatten ++ retainedTail
      have hAPrefix : a.toWord <+: (List.replicate copies a.toWord).flatten := by
        simpa only [List.replicate_one, List.flatten_singleton] using
          flatten_replicate_prefix a.toWord hCopies
      have hGuard : (List.replicate 15 c.toWord).flatten <:+:
          before ++ (List.replicate copies a.toWord).flatten ++
            (List.replicate 15 c.toWord).flatten ++ after :=
        hMarker.trans (hAPrefix.isInfix.trans
          ⟨before, (List.replicate 15 c.toWord).flatten ++ after, by simp only [List.append_assoc]⟩)
      have hGap' : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++
          (before ++ (List.replicate copies a.toWord).flatten ++
            (List.replicate 15 c.toWord).flatten ++ after) := by
        simpa only [List.append_assoc] using hGap
      have hBody := rank_signed_left_body_eq_after_guarded_right_face hFamily hSigned
        hm hn hbound (by omega) hprev T i j hj hij _ hGap' c hc hGuard
      have hPrefix := ((hSigned.face T j hj i (ne_of_lt hij)).before_context hij).1
      let P := (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ before
      have hRetained := marker_span_prefix_retained_after_right_face hbound hs hSigned
        T j hj a c hc copies P after (by simpa only [P, List.append_assoc] using hGap)
      obtain ⟨retainedTail, hRetainedWord⟩ := hRetained
      refine ⟨retainedTail, ?_⟩
      have hWordI := ((isMaximalRankOccurrence_iff n s (words (insert j T)) _ _ _).mp
        (hSigned.side (insert j T) i).maximal).2.1
      apply List.append_cancel_left (as := (signedOcc (insert j T) i).1 ++
        (signedOcc (insert j T) i).2.1)
      simpa only [hPrefix, hBody, P, List.append_assoc] using hWordI.symm.trans hRetainedWord.symm
  obtain ⟨retainedTail, hSuffix⟩ := hSuffix
  cases ownLeft
  · change ∃ P Q : List (Fin m × Bool),
      (words U).toWord = P ++ (List.replicate (copies - 1) a.toWord).flatten ++ Q ∧
      (signedOcc U i).1.length ≤ P.length ∧
      (false = false → (signedOcc U i).1.length + (signedOcc U i).2.1.length ≤ P.length) ∧
      (false = false → P = (signedOcc U i).1 ++ (signedOcc U i).2.1 ++ before)
    have hWordI := ((isMaximalRankOccurrence_iff n s (words U) _ _ _).mp
      (hSigned.side U i).maximal).2.1
    have hSplit : (List.replicate copies a.toWord).flatten =
        (List.replicate (copies - 1) a.toWord).flatten ++ a.toWord := by
      conv_lhs => rw [show copies = (copies - 1) + 1 by omega,
        List.replicate_add, List.flatten_append]
      simp only [List.replicate_one, List.flatten_singleton]
    refine ⟨(signedOcc U i).1 ++ (signedOcc U i).2.1 ++ before,
      a.toWord ++ retainedTail, ?_, ?_, ?_, by intro _; rfl⟩
    · simpa only [hSuffix, hSplit, List.append_assoc] using hWordI
    · simp only [List.length_append]
      omega
    · intro _hFalse
      simp only [List.length_append]
      omega
  · change ∃ P Q : List (Fin m × Bool),
      (words (insert i U)).toWord = P ++ (List.replicate (copies - 1) a.toWord).flatten ++ Q ∧
      (signedOcc (insert i U) i).1.length ≤ P.length ∧
      (true = false → (signedOcc (insert i U) i).1.length +
        (signedOcc (insert i U) i).2.1.length ≤ P.length) ∧
      (true = false → P = (signedOcc (insert i U) i).1 ++
        (signedOcc (insert i U) i).2.1 ++ before)
    obtain ⟨P, Q, hWord, hStart⟩ :=
      rank_foreign_power_suffix_retained_at_output_cut_after_left_face
        hm hn hbound hs hprev hFamily hSigned U i hiU a c hc hMarker
          copies hCopies before retainedTail hSuffix
    exact ⟨P, Q, hWord, hStart, by simp, by simp⟩

include hm hn hbound hs hprev hFamily hSigned in
/-- At a consecutive source cut the actual marker span is unchanged by
all outside bits.  Thus the same nine-copy conclusion from eleven markers
is available at EVERY actual mask, including masks with either held bit absent. -/
theorem rank_marker_span_retained_at_actual_cut_at_any_mask
    (i j : Fin N) (hij : i ⋖ j) (a c : FreeGroup (Fin m))
    (hc : c ^ n ∈ relators n s) (H : List (Fin m × Bool))
    (hBlock : a.toWord = (List.replicate 15 c.toWord).flatten ++ H)
    (copies : ℕ) (hCopies : 1 ≤ copies) (before after : List (Fin m × Bool))
    (hGap : (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++
      before ++ (List.replicate copies a.toWord).flatten ++
        (List.replicate 15 c.toWord).flatten ++ after)
    (base : Finset (Fin N)) :
    ∃ P Q : List (Fin m × Bool),
      (words base).toWord = P ++ (List.replicate (copies - 1) a.toWord).flatten ++ Q ∧
      (signedOcc base i).1.length ≤ P.length ∧
      (i ∉ base → (signedOcc base i).1.length + (signedOcc base i).2.1.length ≤ P.length) ∧
      (i ∉ base → P = (signedOcc base i).1 ++ (signedOcc base i).2.1 ++ before) := by
  classical
  let G := before ++ (List.replicate copies a.toWord).flatten ++
    (List.replicate 15 c.toWord).flatten ++ after
  let T := (base.erase i).erase j
  have hiT : i ∉ T := fun hi => (Finset.notMem_erase i base) (Finset.mem_of_mem_erase hi)
  have hjT : j ∉ T := Finset.notMem_erase _ _
  have hPairEmpty : T.filter (fun k => k = i ∨ k = j) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hkT, hPair⟩ := Finset.mem_filter.mp hk
    rcases hPair with rfl | rfl
    · exact hiT hkT
    · exact hjT hkT
  have hGapT : (signedOcc T j).1 = (signedOcc T i).1 ++ (signedOcc T i).2.1 ++ G := by
    apply (rank_signed_body_gap_iff_at_pair_mask hSigned hFamily.graph T i j hij G).mpr
    rw [hPairEmpty]
    simpa only [G, List.append_assoc] using hGap
  have hRetained := rank_marker_span_retained_at_cut_after_optional_held_faces
    hm hn hbound hs hprev hFamily hSigned T i j hiT hjT hij.lt a c hc H hBlock copies hCopies
      before after (by simpa only [G, List.append_assoc] using hGapT)
        (if i ∈ base then true else false) (if j ∈ base then true else false)
  have hMask : (if (if i ∈ base then true else false) then
      insert i (if (if j ∈ base then true else false) then insert j T else T)
      else if (if j ∈ base then true else false) then insert j T else T) = base := by
    ext k
    by_cases hI : i ∈ base <;> by_cases hJ : j ∈ base <;>
      by_cases hkI : k = i <;> by_cases hkJ : k = j <;>
        simp [hI, hJ, hkI, hkJ, T, hij.ne.symm]
  rw [hMask] at hRetained
  obtain ⟨P, Q, hWord, hStart, hEnd, hCut⟩ := hRetained
  refine ⟨P, Q, hWord, hStart, ?_, ?_⟩
  · intro hiBase
    exact hEnd (by simp only [hiBase, ↓reduceIte])
  · intro hiBase
    exact hCut (by simp only [hiBase, ↓reduceIte])

end

end BurnsideX.Proof
