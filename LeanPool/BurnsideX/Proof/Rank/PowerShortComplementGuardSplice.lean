/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PreservedMarkerContexts
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # The actual original turn between two repeated smoothing guards -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A guard in the SAME cut of U and its actual normalized square determines
the square's between-guard class. The given positioned prefix/suffix classes
then make IH11 transplant that literal middle as the ORIGINAL source turn.
No preservation of the source guards by an arbitrary turn is assumed. -/
theorem exists_rank_turn_with_guarded_normalized_square_middle {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (A U a g : FreeGroup (Fin m)) (hg : IsPrimitive g)
    (hgnot : g ^ n ∉ (⋃ i ≤ r, relators n i))
    (hA : A ∈ canonicalWords n r)
    (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n (r + 1) A L u R)
    (ha : a ^ n ∈ relators n (r + 1))
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (H before after T Pu Su middle : List (Fin m × Bool))
    (hLeft : L = H ++ (List.replicate 15 g.toWord).flatten ++ before)
    (hRight : R = after ++ (List.replicate 15 g.toWord).flatten ++ T)
    (hUword : U.toWord = Pu ++ (List.replicate 15 g.toWord).flatten ++ Su)
    (hSquareWord : (rankCanonicalForm n r (U ^ 2)).toWord =
      Pu ++ (List.replicate 15 g.toWord).flatten ++ middle ++
        (List.replicate 15 g.toWord).flatten ++ Su)
    (hPrefix : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk
        Pu) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))
        ((a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk after))
    (hSuffix : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk
        Su) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk before)) :
    ∃ B : FreeGroup (Fin m), IsRankTurn n (r + 1) A B ∧
      B = rankCanonicalForm n r (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) ∧
      B.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ middle ++
        (List.replicate 15 g.toWord).flatten ++ T := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  let square := rankCanonicalForm n r (U ^ 2)
  have hUgroup : U = FreeGroup.mk Pu * g ^ 15 * FreeGroup.mk Su := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hUword
  have hSquareGroup : square = FreeGroup.mk Pu * g ^ 15 * FreeGroup.mk middle * g ^ 15 *
      FreeGroup.mk Su := by
    simpa only [square, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hSquareWord
  have hCircleClass : f (FreeGroup.mk middle) = f (FreeGroup.mk Su) * f (FreeGroup.mk Pu) := by
    apply mul_left_cancel (a := f (FreeGroup.mk Pu) * f (g ^ 15))
    apply mul_right_cancel (b := f (g ^ 15) * f (FreeGroup.mk Su))
    have h := rankCanonicalForm_preserves_coset hprev (U ^ 2)
    change f square = f (U ^ 2) at h
    rw [hSquareGroup, hUgroup] at h
    simpa only [map_mul, map_pow, pow_two, mul_assoc] using h
  let V := FreeGroup.mk before * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk after
  have hMiddleClass : f (FreeGroup.mk middle) = f V := by
    rw [hCircleClass, hPrefix, hSuffix]
    simp only [V, f, map_mul, map_inv, mul_assoc]
  have hSquareCan : square ∈ canonicalWords n r := rankCanonicalForm_mem hprev _
  have hNormalizedSquare : square = rankCanonicalForm n r
      (FreeGroup.mk Pu * g ^ 15 * V * g ^ 15 * FreeGroup.mk Su) := by
    have hClass : f square = f (FreeGroup.mk Pu * g ^ 15 * V * g ^ 15 * FreeGroup.mk Su) := by
      rw [hSquareGroup]
      simp only [map_mul, hMiddleClass]
    have h := (hprev.classify square
      (FreeGroup.mk Pu * g ^ 15 * V * g ^ 15 * FreeGroup.mk Su)).mpr hClass
    simpa only [hprev.fixed square hSquareCan] using h
  have hSourceWord : A.toWord = H ++ (List.replicate 15 g.toWord).flatten ++
      (before ++ u ++ after) ++ (List.replicate 15 g.toWord).flatten ++ T := by
    have h := ((isMaximalRankOccurrence_iff n (r + 1) A L u R).mp hmax).2.1
    simpa only [hLeft, hRight, List.append_assoc] using h
  have hInput : FreeGroup.mk H * g ^ 15 * V * g ^ 15 * FreeGroup.mk T =
      FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R := by
    rw [hLeft, hRight]
    simp only [V, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, mul_assoc]
  have hWord := rankCanonicalForm_middle_of_two_preserved_markers hprev g g hg hg hgnot hgnot
    A square V hA H (before ++ u ++ after) T Pu middle Su hSourceWord hSquareWord hNormalizedSquare
  rw [hInput] at hWord
  let B := rankCanonicalForm n r (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)
  refine ⟨B, ?_, rfl, hWord⟩
  apply (isRankTurn_iff n (r + 1) A B).mpr
  refine ⟨hA, L, u, R, a, K, hmax, ha, hu, ?_⟩
  simp only [B, Nat.add_sub_cancel]

/-- Place the preceding algebraic splice at an ACTUAL common-tail guard.
The same source period occurs immediately before and after the designated
mark; the two cap classes and prefix class come from the selected cuts. -/
theorem exists_original_rank_turn_of_shared_tail_square_guard {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (A D U a g sourceCap outputCap : FreeGroup (Fin m)) (hg : IsPrimitive g)
    (hgnot : g ^ n ∉ (⋃ i ≤ r, relators n i)) (hA : A ∈ canonicalWords n r)
    (L u R actualTail initialTail beforeTail oldTail oldBefore guardBefore guardAfter oldAfter
        middle : List (Fin m × Bool))
    (K : ℕ) (hmax : IsMaximalRankOccurrence n (r + 1) A L u R)
    (ha : a ^ n ∈ relators n (r + 1)) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hDword : D.toWord = u ++ actualTail) (hPrevious : D.toWord <:+ L) (hNext : actualTail <+: R)
    (hDcuts : D.toWord = (u ++ initialTail) ++ oldTail ++ sourceCap.toWord)
    (hUcuts : U.toWord = beforeTail ++ oldTail ++ outputCap.toWord)
    (hGuard : oldTail = oldBefore ++ guardBefore ++ (List.replicate 15 g.toWord).flatten ++
        guardAfter ++ oldAfter)
    (hSquareWord : (rankCanonicalForm n r (U ^ 2)).toWord =
      (beforeTail ++ oldBefore ++ guardBefore) ++ (List.replicate 15 g.toWord).flatten ++ middle ++
        (List.replicate 15 g.toWord).flatten ++ (guardAfter ++ oldAfter ++ outputCap.toWord))
    (hPrefix : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk
        beforeTail) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))
        ((a ^ n)⁻¹ * FreeGroup.mk (u ++ initialTail)))
    (hCaps : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) sourceCap =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) outputCap) :
    ∃ H before after T : List (Fin m × Bool), ∃ B : FreeGroup (Fin m),
      L = H ++ (List.replicate 15 g.toWord).flatten ++ before ∧
      R = after ++ (List.replicate 15 g.toWord).flatten ++ T ∧
      D.toWord = u ++ after ++ (List.replicate 15 g.toWord).flatten ++ before ∧
      IsRankTurn n (r + 1) A B ∧
      B = rankCanonicalForm n r (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) ∧
      B.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ middle ++
        (List.replicate 15 g.toWord).flatten ++ T := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  let after := initialTail ++ oldBefore ++ guardBefore
  let before := guardAfter ++ oldAfter ++ sourceCap.toWord
  let Pu := beforeTail ++ oldBefore ++ guardBefore
  let Su := guardAfter ++ oldAfter ++ outputCap.toWord
  have hPeriod : D.toWord = u ++ after ++ (List.replicate 15 g.toWord).flatten ++ before := by
    rw [hDcuts, hGuard]
    simp only [after, before, List.append_assoc]
  have hTail : actualTail = after ++ (List.replicate 15 g.toWord).flatten ++ before := by
    apply List.append_cancel_left (as := u)
    simpa only [List.append_assoc] using hDword.symm.trans hPeriod
  obtain ⟨previous, hPreviousWord⟩ := hPrevious
  obtain ⟨next, hNextWord⟩ := hNext
  let H := previous ++ u ++ after
  let T := before ++ next
  have hLeft : L = H ++ (List.replicate 15 g.toWord).flatten ++ before := by
    rw [← hPreviousWord, hPeriod]
    simp only [H, List.append_assoc]
  have hRight : R = after ++ (List.replicate 15 g.toWord).flatten ++ T := by
    rw [← hNextWord, hTail]
    simp only [T, List.append_assoc]
  have hUword : U.toWord = Pu ++ (List.replicate 15 g.toWord).flatten ++ Su := by
    rw [hUcuts, hGuard]
    simp only [Pu, Su, List.append_assoc]
  have hPuClass : f (FreeGroup.mk Pu) = f ((a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk after) := by
    have hPrefix' : f (FreeGroup.mk beforeTail) = f ((a ^ n)⁻¹ * FreeGroup.mk
        (u ++ initialTail)) := hPrefix
    simp only [Pu, after, ← FreeGroup.mul_mk, map_mul, mul_assoc]
    rw [hPrefix']
    simp only [← FreeGroup.mul_mk, map_mul, map_inv, mul_assoc]
  have hSuClass : f (FreeGroup.mk Su) = f (FreeGroup.mk before) := by
    have hCaps' : f sourceCap = f outputCap := hCaps
    simp only [Su, before, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, map_mul]
    rw [hCaps']
  obtain ⟨B, hTurn, hTarget, hWord⟩ := exists_rank_turn_with_guarded_normalized_square_middle hprev
    A U a g hg hgnot hA L u R K hmax ha hu H before after T Pu Su middle hLeft hRight
    hUword hSquareWord hPuClass hSuClass
  exact ⟨H, before, after, T, B, hLeft, hRight, hPeriod, hTurn, hTarget, hWord⟩

/-- The positioned square overlap supplies the SAME guard cuts in U and
its normalized square. A marker in that overlap therefore gives an ACTUAL
original-u turn whose between-guard period is a rotation of the supplied C. -/
theorem exists_original_rank_turn_of_positioned_smoothing_arc_guard {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n r triangles)
    (A D U C a g sourceCap outputCap seam : FreeGroup (Fin m)) (hg : IsPrimitive g)
    (hgnot : g ^ n ∉ (⋃ i ≤ r, relators n i)) (hA : A ∈ canonicalWords n r)
    (L u R actualTail initialTail beforeTail oldTail smoothHead smoothTail middle arcBefore
        commonArc arcAfter : List (Fin m × Bool))
    (K : ℕ) (hmax : IsMaximalRankOccurrence n (r + 1) A L u R)
    (ha : a ^ n ∈ relators n (r + 1)) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hDword : D.toWord = u ++ actualTail) (hPrevious : D.toWord <:+ L) (hNext : actualTail <+: R)
    (hDcuts : D.toWord = (u ++ initialTail) ++ oldTail ++ sourceCap.toWord)
    (hUcuts : U.toWord = beforeTail ++ oldTail ++ outputCap.toWord)
    (hWindow : U.toWord = smoothHead ++ middle ++ smoothTail)
    (hParts : middle = arcBefore ++ commonArc ++ arcAfter)
    (hPosition : commonArc ≠ [] →
      smoothHead.length + arcBefore.length = max smoothHead.length beforeTail.length ∧
      smoothHead.length + arcBefore.length + commonArc.length =
        min (smoothHead.length + middle.length) (beforeTail.length + oldTail.length))
    (hMarker : (List.replicate 15 g.toWord).flatten <:+: commonArc)
    (hSquare : (rankCanonicalForm n r (U ^ 2)).toWord =
      smoothHead ++ middle ++ seam.toWord ++ middle ++ smoothTail)
    (hPrefix : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk
        beforeTail) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))
        ((a ^ n)⁻¹ * FreeGroup.mk (u ++ initialTail)))
    (hCaps : QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) sourceCap =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) outputCap)
    (hPeriod : List.IsRotated (seam.toWord ++ middle) C.toWord) :
    ∃ H before after T outputMiddle : List (Fin m × Bool), ∃ B : FreeGroup (Fin m),
      L = H ++ (List.replicate 15 g.toWord).flatten ++ before ∧
      R = after ++ (List.replicate 15 g.toWord).flatten ++ T ∧
      IsRankTurn n (r + 1) A B ∧
      B = rankCanonicalForm n r (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) ∧
      B.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ outputMiddle ++
        (List.replicate 15 g.toWord).flatten ++ T ∧
      List.IsRotated ((List.replicate 15 g.toWord).flatten ++ before ++ u ++ after) D.toWord ∧
      List.IsRotated ((List.replicate 15 g.toWord).flatten ++ outputMiddle) C.toWord := by
  have hRootPositive : 0 < g.toWord.length := List.length_pos_iff.mpr (fun h =>
    hg.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hCommonNonempty : commonArc ≠ [] := by
    intro hnil
    have h := hMarker.length_le
    simp only [hnil, List.length_nil, PowerRemainder.length_flatten_replicate] at h
    omega
  obtain ⟨hStartPosition, hEndPosition⟩ := hPosition hCommonNonempty
  have hCommonWindow : U.toWord = (smoothHead ++ arcBefore) ++ commonArc ++ (arcAfter ++
      smoothTail) := by
    rw [hWindow, hParts]
    simp only [List.append_assoc]
  obtain ⟨oldBefore, oldAfter, hBefore, hAfter, hOldTail⟩ :=
      exists_pieces_of_literal_interval_containment
    U.toWord (smoothHead ++ arcBefore) commonArc (arcAfter ++ smoothTail) beforeTail oldTail
        outputCap.toWord
    hCommonWindow hUcuts
    (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)
  obtain ⟨guardBefore, guardAfter, hGuard⟩ := hMarker
  have hGuardTail : oldTail = oldBefore ++ guardBefore ++ (List.replicate 15 g.toWord).flatten ++
      guardAfter ++ oldAfter := by
    rw [hOldTail, ← hGuard]
    simp only [List.append_assoc]
  let Pu := beforeTail ++ oldBefore ++ guardBefore
  let Su := guardAfter ++ oldAfter ++ outputCap.toWord
  let outputMiddle := guardAfter ++ arcAfter ++ seam.toWord ++ arcBefore ++ guardBefore
  have hPu : Pu = (smoothHead ++ arcBefore) ++ guardBefore := by
    rw [hBefore]
  have hSu : Su = guardAfter ++ arcAfter ++ smoothTail := by
    simpa only [Su, List.append_assoc] using congrArg (fun w => guardAfter ++ w) hAfter.symm
  have hSquareGuard : (rankCanonicalForm n r (U ^ 2)).toWord =
      Pu ++ (List.replicate 15 g.toWord).flatten ++ outputMiddle ++
        (List.replicate 15 g.toWord).flatten ++ Su := by
    rw [hPu, hSu]
    rw [hParts, ← hGuard] at hSquare
    simpa only [outputMiddle, List.append_assoc] using hSquare
  obtain ⟨H, before, after, T, B, hL, hR, hSourcePeriod, hTurn, hTarget, hWord⟩ :=
    exists_original_rank_turn_of_shared_tail_square_guard hprev A D U a g sourceCap outputCap hg
        hgnot hA
      L u R actualTail initialTail beforeTail oldTail oldBefore guardBefore guardAfter oldAfter
          outputMiddle
      K hmax ha hu hDword hPrevious hNext hDcuts hUcuts hGuardTail hSquareGuard hPrefix hCaps
  refine ⟨H, before, after, T, outputMiddle, B, hL, hR, hTurn, hTarget, hWord, ?_, ?_⟩
  · have h := List.isRotated_append
      (l := (List.replicate 15 g.toWord).flatten ++ before) (l' := u ++ after)
    simpa only [hSourcePeriod, List.append_assoc] using h
  · have hRotation : List.IsRotated
        ((List.replicate 15 g.toWord).flatten ++ outputMiddle) (seam.toWord ++ middle) := by
      have h := List.isRotated_append
        (l := (List.replicate 15 g.toWord).flatten ++ guardAfter ++ arcAfter)
        (l' := seam.toWord ++ arcBefore ++ guardBefore)
      simpa only [outputMiddle, hParts, ← hGuard, List.append_assoc] using h
    exact hRotation.trans hPeriod

end BurnsideX.Proof
