/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedPhaseOwnerSelection
public import LeanPool.BurnsideX.ART.Word.ReflectedPeriodicMarkerBudget

/-! # Reflected periodic endpoints and foreign powers in prepared words -/

@[expose] public section
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations
section ActualPrefixStop

variable {m n r Ns : ℕ} {C : FreeGroup (Fin m)}
    {lengths : Fin Ns → ℕ}
    {cores : Fin Ns → List (Fin m × Bool)} {coreRoots : Fin Ns → FreeGroup (Fin m)}
    {words : Finset (Fin Ns) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin Ns) → Fin Ns →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)}
    {sideCores : Fin Ns → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)}
    {cost : Fin Ns → Bool → Bool → Bool → ℚ}
    {interacts : Fin Ns → Fin Ns → Prop}
    {allowedLeft allowedRight : Fin Ns → Bool → Prop}
    {minimum : Fin Ns → Bool → Bool × Bool}
    {corners : Fin Ns → Bool → Finset (Fin Ns)} {choice : ℕ → Bool}
    (hRun : RankWinnerRunHypotheses m n (r + 1) Ns C lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice)

include hRun in
theorem rank_signed_endpoints_bracket_original_foreign_power
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (T : Finset (Fin Ns)) (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (N : ℕ) (hN : 3 ≤ N) (P S : List (Fin m × Bool))
    (hWord : (words T).toWord = P ++ (List.replicate N a.toWord).flatten ++ S)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate J b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (i j : Fin Ns)
    (hLongI : 78 * (signedRoots T i).toWord.length ≤ (signedOcc T i).2.1.length)
    (hLongJ : 78 * (signedRoots T j).toWord.length ≤ (signedOcc T j).2.1.length)
    (hStart : (signedOcc T i).1.length ≤ P.length + a.toWord.length)
    (hEnd : P.length + 3 * a.toWord.length ≤
      (signedOcc T j).1.length + (signedOcc T j).2.1.length) :
    (signedOcc T i).1.length ≤ P.length ∧
      P.length + N * a.toWord.length ≤ (signedOcc T j).1.length + (signedOcc T j).2.1.length := by
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hPos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hLocalWord : (a ^ N).toWord = [] ++ (List.replicate N a.toWord).flatten ++ [] := by
    simp only [word_pow_of_cyclicallyReduced a hcan.cyclicallyReduced N, List.nil_append,
        List.append_nil]
  have hNoInside (k : Fin Ns)
      (hLong : 78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length) :
      ¬(P.length < (signedOcc T k).1.length ∧
        (signedOcc T k).1.length + (signedOcc T k).2.1.length < P.length + N * a.toWord.length)
            := by
    intro hInside
    obtain ⟨L, R, _, hL, hR, _, _, hMax⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
        (hRun.signed.side T k).maximal).in_common_middle
      m n hm hn hbound (r + 1) hCore (words T) (a ^ N)
      (signedOcc T k).1 (signedOcc T k).2.1 (signedOcc T k).2.2 P S [] []
      (List.replicate N a.toWord).flatten hWord hLocalWord hInside.1
      (by simpa only [PowerRemainder.length_flatten_replicate] using hInside.2)
    obtain ⟨J, hPeriod⟩ := (hRun.signed.side T k).fractional
    apply hSmall
    exact ⟨L, (signedOcc T k).2.1, R, hL, hR,
      by simpa only [List.nil_append, List.append_nil] using hMax,
      signedRoots T k, J, (hRun.signed.side T k).relator, hPeriod, hLong⟩
  have hOriginalI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T i).maximal).2.1
  have hOriginalJ := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side T j).maximal).2.1
  constructor
  · by_contra hNot
    have hIEnd : P.length + N * a.toWord.length ≤
        (signedOcc T i).1.length + (signedOcc T i).2.1.length := by
      have hNo := hNoInside i hLongI
      omega
    have hShiftedWord : (words T).toWord = (P ++ a.toWord) ++
        (List.replicate 2 a.toWord).flatten ++ ((List.replicate (N - 3) a.toWord).flatten ++
            S) := by
      rw [hWord]
      conv_lhs => rw [show N = 1 + (2 + (N - 3)) by omega,
        List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
      simp only [List.replicate_one, List.flatten_singleton, List.append_assoc]
    obtain ⟨J, hPeriod⟩ := (hRun.signed.side T i).fractional
    have hShort := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots T i) ha hcan hnot
      (hRun.signed.side T i).relator 2 J (words T) (P ++ a.toWord)
      (List.replicate 2 a.toWord).flatten ((List.replicate (N - 3) a.toWord).flatten ++ S)
      (signedOcc T i).1 (signedOcc T i).2.1 (signedOcc T i).2.2
      hShiftedWord hOriginalI (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
      hPeriod (by simpa only [List.length_append] using hStart)
    have hMul := Nat.mul_le_mul_right a.toWord.length hN
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hShort
    omega
  · by_contra hNot
    have hJStart : (signedOcc T j).1.length ≤ P.length := by
      have hNo := hNoInside j hLongJ
      omega
    have hFirstWord : (words T).toWord = P ++ (List.replicate 2 a.toWord).flatten ++
        ((List.replicate (N - 2) a.toWord).flatten ++ S) := by
      rw [hWord]
      conv_lhs => rw [show N = 2 + (N - 2) by omega, List.replicate_add, List.flatten_append]
      simp only [List.append_assoc]
    obtain ⟨J, hPeriod⟩ := (hRun.signed.side T j).fractional
    have hShort := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound (r + 1) (by omega) hCore a (signedRoots T j) ha hcan hnot
      (hRun.signed.side T j).relator 2 J (words T) P (List.replicate 2 a.toWord).flatten
      ((List.replicate (N - 2) a.toWord).flatten ++ S)
      (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
      hFirstWord hOriginalJ (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate])
      hPeriod hJStart
    simp only [PowerRemainder.length_flatten_replicate] at hShort
    omega

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (B : FreeGroup (Fin m)) (hB : B ∈ canonicalWords n (r + 1))
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (mask : Finset (Fin Ns)) (i j : Fin Ns)
    (hNoInterior : ∀ k ∈ mask, k ≤ i ∨ j ≤ k)
    (hFinalBound : ∀ k, ((signedOcc mask k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hJChoice : choice j.val = true)
    (oldCutRight sourceBeforeRight inputBeforeRight
      retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail
      retained lostRight capRight : List (Fin m × Bool))
    (hSourceWord : C.toWord = sourceBeforeRight ++ oldCutRight)
    (hInputWord : B.toWord = inputBeforeRight ++ oldCutRight)
    (hCoherentSource : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail)
    (hCoherentOutput : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail)
    (hCoherentRightOutput : (words (mask.filter (fun k => j ≤ k))).toWord =
      retainedSourceHead ++ retained ++ retainedOutputTail)
    (hSourceTail : retainedSourceTail = lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)
    (hOutputTail : retainedOutputTail = capRight ++ (signedOcc mask j).2.1 ++ (signedOcc mask
        j).2.2)
    (hCapRight : ∀ b, b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: capRight)
    (hSourceWholeRight : oldCutRight.length < (familyOcc ∅ i).2.2.length)
    (originalStart : ℕ)
    (hOriginI : (signedOcc mask i).1.length ≤ originalStart)
    (owner : Fin Ns) (hOwnerBefore : owner ≤ j)
    (hWholeRight : (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤
        oldCutRight.length)
    (hFirstWholeRight : ∀ k : Fin Ns,
      (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤ oldCutRight.length → owner ≤ k)
    (rightHead F : List (Fin m × Bool))
    (hSourceCutRight : oldCutRight = rightHead ++ retainedSourceTail)
    (hRetainedCutRight : retained = F ++ rightHead)
    (period markRoot : FreeGroup (Fin m)) (hPeriodPrimitive : IsPrimitive period)
    (hPeriodCanonical : IsCyclicallyCanonical n r period)
    (hPeriodAbsent : period ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (hMarkRoot : markRoot ^ n ∈ relators n (r + 1))
    (d : ℕ) (hd : d = 15 ∨ d = 30)
    (block gap pre post : List (Fin m × Bool))
    (hRotation : List.IsRotated block period.toWord)
    (hBlock : block = (List.replicate d markRoot.toWord).flatten ++ gap)
    (M : ℕ) (hM : 1 ≤ M)
    (hWord : (words mask).toWord = pre ++ (List.replicate M block).flatten ++ post)
    (hInside : originalStart ≤ pre.length)
    (hGlobal : (if d = 15 then 4 else 3) + 2 ≤
      ((Finset.range M).filter (fun k =>
        (signedOcc mask i).1.length + (signedOcc mask i).2.1.length ≤ pre.length + k *
            block.length ∧
        pre.length + k * block.length + (List.replicate d markRoot.toWord).flatten.length ≤
          (signedOcc mask owner).1.length)).card)

namespace rank_right_prepared_owner_selected_marker_budget

private abbrev ReflectedMarkerBudgetConstraints : Prop :=
    let marker : List (Fin m × Bool) := (List.replicate d markRoot.toWord).flatten
    let inverseMarker : List (Fin m × Bool) := (List.replicate d markRoot⁻¹.toWord).flatten
    let inverseBlock : List (Fin m × Bool) := inverseMarker ++ FreeGroup.invRev gap
    let inversePre : List (Fin m × Bool) := FreeGroup.invRev post ++ FreeGroup.invRev gap
    let inversePost : List (Fin m × Bool) := inverseMarker ++ FreeGroup.invRev pre
    let newSuffix : List (Fin m × Bool) := rightHead ++ retainedOutputTail
    ∀ (_ : FreeGroup.invRev marker = inverseMarker),
    ∀ (_ : marker.length + gap.length = block.length),
    ∀ (_ : inverseMarker.length = marker.length),
    ∀ (_ : inverseBlock.length = block.length),
    ∀ (_ : 0 < marker.length),
    ∀ (_ : (words mask).toWord.length = pre.length + M * block.length + post.length),
    ∀ (_ : (words mask)⁻¹.toWord = inversePre ++ (List.replicate (M - 1) inverseBlock).flatten
      ++ inversePost),
    ∀ (_ : inverseBlock ~r period⁻¹.toWord),
    ∀ (_ : period⁻¹ ^ n ∉ ⋃ q, ⋃ (_ : q ≤ r + 1), relators n q),
    ∀ (_ : markRoot⁻¹ ^ n ∈ relators n (r + 1)),
    ∀ (_ : C⁻¹.toWord = FreeGroup.invRev oldCutRight ++ FreeGroup.invRev sourceBeforeRight),
    ∀ (_ : (words (Finset.image Fin.rev ({k ∈ Finset.image Fin.rev mask | k ≤
      j.rev})))⁻¹.toWord =
      FreeGroup.invRev newSuffix ++ FreeGroup.invRev sourceBeforeRight),
    ∀ (_ : newSuffix <:+ (words mask).toWord),
    ∀ (_ : FreeGroup.invRev newSuffix <+: (words mask)⁻¹.toWord),
    ∀ (_ : (FreeGroup.invRev (familyOcc ∅ owner).2.2).length + (FreeGroup.invRev (familyOcc ∅
      owner).2.1).length ≤
      (FreeGroup.invRev oldCutRight).length),
    ∀ (_ : ∀ (k : Fin Ns),
      (FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) k.rev).2.2).length +
            (FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) k.rev).2.1).length ≤
          (FreeGroup.invRev oldCutRight).length →
        k ≤ owner.rev),
    ∀ (_ : (FreeGroup.invRev oldCutRight).length < (FreeGroup.invRev (familyOcc (Finset.image
      Fin.rev ∅) i.rev.rev).2.2).length),
    ∀ (_ : inversePre.length + (M - 1) * inverseBlock.length ≤ (words mask).toWord.length -
      originalStart),
    {k ∈ Finset.range M |
          (words mask).toWord.length - (rightHead ++ retainedOutputTail).length ≤ pre.length +
      k * block.length ∧
            pre.length + k * block.length + (List.replicate d markRoot.toWord).flatten.length
      ≤
              (signedOcc mask owner).1.length}.card ≤
      if d = 15 then 4 else 3

include hRun hm hn hbound hr hprev B mask i j oldCutRight sourceBeforeRight inputBeforeRight
    retainedSourceTail retainedOutputTail lostRight capRight hSourceTail hOutputTail hCapRight
    originalStart hOriginI owner hOwnerBefore hWholeRight hFirstWholeRight rightHead
    hSourceCutRight period markRoot hPeriodPrimitive hPeriodCanonical hMarkRoot d hd block gap
    pre post hBlock M hInside hGlobal in
private theorem right_budget_of_reflected_owner
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (hRunRight : RankWinnerRunHypotheses m n (r + 1) Ns C⁻¹ (fun j => lengths j.rev) (fun j =>
      FreeGroup.invRev (cores j.rev))
      (fun j => (FreeGroup.mk (cores j.rev))⁻¹ * (coreRoots j.rev)⁻¹ * FreeGroup.mk (cores
      j.rev))
      (fun T => (words (Finset.image Fin.rev T))⁻¹)
      (fun T j =>
        (FreeGroup.invRev (familyOcc (Finset.image Fin.rev T) j.rev).2.2,
          FreeGroup.invRev (familyOcc (Finset.image Fin.rev T) j.rev).2.1,
          FreeGroup.invRev (familyOcc (Finset.image Fin.rev T) j.rev).1))
      (fun T j =>
        (FreeGroup.mk (familyOcc (Finset.image Fin.rev T) j.rev).2.1)⁻¹ * (familyRoots
      (Finset.image Fin.rev T) j.rev)⁻¹ *
          FreeGroup.mk (familyOcc (Finset.image Fin.rev T) j.rev).2.1)
      (fun T j => FreeGroup.invRev (familyRight (Finset.image Fin.rev T) j.rev))
      (fun T j => FreeGroup.invRev (familyLeft (Finset.image Fin.rev T) j.rev))
      (fun T j =>
        (FreeGroup.invRev (sideOcc (Finset.image Fin.rev T) j.rev).2.2,
          FreeGroup.invRev (sideOcc (Finset.image Fin.rev T) j.rev).2.1,
          FreeGroup.invRev (sideOcc (Finset.image Fin.rev T) j.rev).1))
      (fun T j =>
        (FreeGroup.mk (sideOcc (Finset.image Fin.rev T) j.rev).2.1)⁻¹ * (sideRoots
      (Finset.image Fin.rev T) j.rev)⁻¹ *
          FreeGroup.mk (sideOcc (Finset.image Fin.rev T) j.rev).2.1)
      (fun T j =>
        (FreeGroup.invRev (signedOcc (Finset.image Fin.rev T) j.rev).2.2,
          FreeGroup.invRev (signedOcc (Finset.image Fin.rev T) j.rev).2.1,
          FreeGroup.invRev (signedOcc (Finset.image Fin.rev T) j.rev).1))
      (fun T j =>
        (FreeGroup.mk (signedOcc (Finset.image Fin.rev T) j.rev).2.1)⁻¹ * (signedRoots
      (Finset.image Fin.rev T) j.rev)⁻¹ *
          FreeGroup.mk (signedOcc (Finset.image Fin.rev T) j.rev).2.1)
      (fun T j => FreeGroup.invRev (signedRight (Finset.image Fin.rev T) j.rev))
      (fun T j => FreeGroup.invRev (signedLeft (Finset.image Fin.rev T) j.rev))
      (fun j b => FreeGroup.invRev (sideCores j.rev b))
      (fun j b => (FreeGroup.mk (sideCores j.rev b))⁻¹ * (sideCoreRoots j.rev b)⁻¹ *
      FreeGroup.mk (sideCores j.rev b))
      (fun j l own q => cost j.rev q own l) (fun i j => interacts i.rev j.rev) (fun j own =>
      allowedRight j.rev own)
      (fun j own => allowedLeft j.rev own) (fun j own => ((minimum j.rev own).2, (minimum
      j.rev own).1))
      (fun j own => Finset.image Fin.rev (corners j.rev own)) fun k => if k < Ns then choice
      (Ns - (k + 1)) else false)
    (hCanonicalRight : B⁻¹ ∈ canonicalWords n (r + 1))
    (hMirrorRight : ∀ (T : Finset (Fin Ns)), Finset.image Fin.rev (Finset.image Fin.rev T) =
      T)
    (hNoInteriorRight : ∀ k ∈ Finset.image Fin.rev mask, k ≤ j.rev ∨ i.rev ≤ k)
    (hFinalBoundRight : ∀ (k : Fin Ns),
      (↑(FreeGroup.invRev (signedOcc (Finset.image Fin.rev (Finset.image Fin.rev mask))
      k.rev).2.1).length : ℚ) ≤
        ((↑n : ℚ) / 2 + 46) * (↑(lengths k.rev) : ℚ))
    (hChoiceRight : (if (↑j.rev : ℕ) < Ns then choice (Ns - ((↑j.rev : ℕ) + 1)) else false) =
      true)
    (hInputRight : B⁻¹.toWord = FreeGroup.invRev oldCutRight ++ FreeGroup.invRev
      inputBeforeRight)
    (hWordI : (words mask).toWord = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++
      (signedOcc mask i).2.2) :
    ReflectedMarkerBudgetConstraints (m := m) (n := n) (r := r) (Ns := Ns) (C := C) (words :=
      words) (familyOcc := familyOcc) (signedOcc := signedOcc) mask i j oldCutRight
      sourceBeforeRight retainedOutputTail originalStart owner rightHead period markRoot d block
      gap pre post M := by
  unfold ReflectedMarkerBudgetConstraints
  classical
  intro marker inverseMarker inverseBlock inversePre inversePost newSuffix hInverseMarker
    hBlockLength hInverseMarkerLength hInverseBlockLength hMarkerPos hWordLength hInversePower
    hRotateInverse hNotInverse hMarkInverse hSourceInverse hLeftOnlyInverse hSuffixRetained
    hPrefixRetained hWholeInverse hLastInverse hSourceRightInverse hWindowEnd
  have hHeldInverse : (words mask).toWord.length - originalStart ≤
      (FreeGroup.invRev (signedOcc ((mask.image Fin.rev).image Fin.rev) i.rev.rev).2.2).length +
        (FreeGroup.invRev (signedOcc ((mask.image Fin.rev).image Fin.rev) i.rev.rev).2.1).length
            := by
    have hIWord := congrArg List.length hWordI
    simp only [List.length_append] at hIWord
    simp only [hMirrorRight, Fin.rev_rev, FreeGroup.invRev_length]
    omega
  have hReflected : ((Finset.range (M - 1)).filter (fun k =>
      (FreeGroup.invRev (signedOcc mask owner).2.2).length +
        (FreeGroup.invRev (signedOcc mask owner).2.1).length ≤
          inversePre.length + k * inverseBlock.length ∧
        inversePre.length + k * inverseBlock.length + inverseMarker.length ≤
          (FreeGroup.invRev newSuffix).length)).card ≤ if d = 15 then 4 else 3 := by
    by_cases hSame : owner = j
    · subst owner
      have hOldCut : FreeGroup.invRev oldCutRight =
          FreeGroup.invRev (familyOcc ∅ j).2.2 ++ FreeGroup.invRev (familyOcc ∅ j).2.1 ++
            FreeGroup.invRev lostRight ++ FreeGroup.invRev rightHead := by
        simp only [hSourceCutRight, hSourceTail, FreeGroup.invRev_append, List.append_assoc]
      have hNewCut : FreeGroup.invRev newSuffix =
          FreeGroup.invRev (signedOcc mask j).2.2 ++ FreeGroup.invRev (signedOcc mask j).2.1 ++
            FreeGroup.invRev capRight ++ FreeGroup.invRev rightHead := by
        simp only [newSuffix, hOutputTail, FreeGroup.invRev_append, List.append_assoc]
      have hAvoidInverse : ¬(List.replicate 15 markRoot⁻¹.toWord).flatten <:+:
          FreeGroup.invRev capRight := by
        intro hSub
        have hOriginal := invRev_isInfix hSub
        apply hCapRight markRoot hMarkRoot
        simpa only [FreeGroup.invRev_invRev, invRev_flatten_replicate, FreeGroup.toWord_inv] using
            hOriginal
      rcases hd with rfl | rfl
      · simpa only [hMirrorRight, Fin.rev_rev, Finset.image_empty, inverseMarker, inverseBlock,
          FreeGroup.invRev_length, ite_eq_left rfl, ite_true] using
          rank_capped_post_owner_corridor_marker_count_le_four_of_changed_prefix (hRun :=
              hRunRight)
            hm hn hbound hr hprev B⁻¹ hCanonicalRight (FreeGroup.invRev oldCutRight)
            (FreeGroup.invRev newSuffix) (FreeGroup.invRev (sourceBeforeRight))
            (FreeGroup.invRev (inputBeforeRight)) (FreeGroup.invRev lostRight)
            (FreeGroup.invRev capRight) (FreeGroup.invRev rightHead) hSourceInverse hInputRight
            (mask.image Fin.rev) j.rev i.rev hNoInteriorRight hSourceRightInverse
            (by simpa only [Fin.rev_rev] using hLastInverse)
            (by simpa only [Finset.image_empty, Fin.rev_rev] using hOldCut)
            (by simpa only [hMirrorRight, Fin.rev_rev] using hNewCut) hLeftOnlyInverse
            (by simpa only [hMirrorRight] using hPrefixRetained) hFinalBoundRight hChoiceRight
            ((words mask).toWord.length - originalStart) hHeldInverse
            period⁻¹ markRoot⁻¹ hPeriodPrimitive.inv (hPeriodCanonical.inv_of_core hCore)
            hNotInverse hMarkInverse hAvoidInverse inverseBlock (FreeGroup.invRev gap)
            inversePre inversePost hRotateInverse rfl (M - 1)
            (by simpa only [hMirrorRight] using hInversePower) hWindowEnd
      · simpa only [hMirrorRight, Fin.rev_rev, Finset.image_empty, inverseMarker, inverseBlock,
          FreeGroup.invRev_length, ite_eq_right (show (30 : ℕ) ≠ 15 by omega)] using
          rank_capped_prepared_owner_selected_marker_budget (hRun := hRunRight)
            hm hn hbound hr hprev B⁻¹ hCanonicalRight (FreeGroup.invRev oldCutRight)
            (FreeGroup.invRev newSuffix) (FreeGroup.invRev (sourceBeforeRight))
            (FreeGroup.invRev (inputBeforeRight)) (FreeGroup.invRev lostRight)
            (FreeGroup.invRev capRight) (FreeGroup.invRev rightHead) hSourceInverse hInputRight
            (mask.image Fin.rev) j.rev i.rev hNoInteriorRight hSourceRightInverse
            (by simpa only [Fin.rev_rev] using hLastInverse)
            (by simpa only [Finset.image_empty, Fin.rev_rev] using hOldCut)
            (by simpa only [hMirrorRight, Fin.rev_rev] using hNewCut) hLeftOnlyInverse
            (by simpa only [hMirrorRight] using hPrefixRetained) hFinalBoundRight hChoiceRight
            ((words mask).toWord.length - originalStart) hHeldInverse
            period⁻¹ markRoot⁻¹ hPeriodPrimitive.inv (hPeriodCanonical.inv_of_core hCore)
            hNotInverse hMarkInverse hAvoidInverse 30 (Or.inr rfl) inverseBlock (FreeGroup.invRev
                gap)
            inversePre inversePost hRotateInverse rfl (M - 1)
            (by simpa only [hMirrorRight] using hInversePower) hWindowEnd
    · have hStrict : j.rev < owner.rev := Fin.rev_lt_rev.mpr (lt_of_le_of_ne hOwnerBefore hSame)
      simpa only [hMirrorRight, Fin.rev_rev, Finset.image_empty, inverseMarker, inverseBlock,
        FreeGroup.invRev_length] using
        rank_post_whole_prepared_owner_selected_marker_budget (hRun := hRunRight)
          hm hn hbound hr hprev B⁻¹ hCanonicalRight (FreeGroup.invRev oldCutRight)
          (FreeGroup.invRev newSuffix) (FreeGroup.invRev (sourceBeforeRight))
          (FreeGroup.invRev (inputBeforeRight)) hSourceInverse hInputRight
          (mask.image Fin.rev) j.rev owner.rev i.rev hStrict hNoInteriorRight hSourceRightInverse
          (by simpa only [Finset.image_empty, Fin.rev_rev] using hWholeInverse) hLastInverse
          hLeftOnlyInverse (by simpa only [hMirrorRight] using hPrefixRetained)
          hFinalBoundRight hChoiceRight ((words mask).toWord.length - originalStart)
          hHeldInverse period⁻¹ markRoot⁻¹ hPeriodPrimitive.inv (hPeriodCanonical.inv_of_core
              hCore)
          hNotInverse hMarkInverse d hd inverseBlock (FreeGroup.invRev gap) inversePre inversePost
          hRotateInverse rfl (M - 1) (by simpa only [hMirrorRight] using hInversePower) hWindowEnd
  have hOwnerWord := congrArg List.length
    (((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hRun.signed.side mask
        owner).maximal).2.1)
  have hNewSuffixLength : newSuffix.length ≤ (words mask).toWord.length :=
    hSuffixRetained.length_le
  have hOwnerSuffix : (words mask).toWord.length - (signedOcc mask owner).1.length =
      (signedOcc mask owner).2.2.length + (signedOcc mask owner).2.1.length := by
    simp only [List.length_append] at hOwnerWord
    omega
  have hSuffixCancel : (words mask).toWord.length -
      ((words mask).toWord.length - newSuffix.length) = newSuffix.length := by omega
  have hOriginalGlobal := periodic_right_marker_card_le_of_reflected_prefix_bound
    (words mask).toWord.length pre.length post.length block.length marker.length gap.length M
    ((words mask).toWord.length - newSuffix.length) (signedOcc mask owner).1.length
    ((signedOcc mask i).1.length + (signedOcc mask i).2.1.length) (if d = 15 then 4 else 3)
    hWordLength hBlockLength (Nat.sub_le _ _) (by
      simp only [List.length_append] at hOwnerWord
      omega)
    hMarkerPos
    (by
      simp only [inversePre, List.length_append, FreeGroup.invRev_length,
        hInverseBlockLength, hInverseMarkerLength] at hReflected
      rw [hOwnerSuffix, hSuffixCancel]
      simpa only [Nat.add_assoc] using hReflected)
    hGlobal
  exact hOriginalGlobal

end rank_right_prepared_owner_selected_marker_budget

open rank_right_prepared_owner_selected_marker_budget

include hRun hm hn hbound hr hprev B hB hSourceSmall mask i j hNoInterior hFinalBound hJChoice
    oldCutRight sourceBeforeRight inputBeforeRight retainedSourceHead retainedSourceTail
    retainedOutputHead retainedOutputTail retained lostRight capRight hSourceWord hInputWord
    hCoherentSource hCoherentOutput hCoherentRightOutput hSourceTail hOutputTail hCapRight
    hSourceWholeRight originalStart hOriginI owner hOwnerBefore hWholeRight hFirstWholeRight
    rightHead F hSourceCutRight hRetainedCutRight period markRoot hPeriodPrimitive
    hPeriodCanonical hPeriodAbsent hMarkRoot d hd block gap pre post hRotation hBlock M hM hWord
    hInside hGlobal in
theorem rank_right_prepared_owner_selected_marker_budget :
    ((Finset.range M).filter (fun k =>
      (words mask).toWord.length - (rightHead ++ retainedOutputTail).length ≤
        pre.length + k * block.length ∧
      pre.length + k * block.length + (List.replicate d markRoot.toWord).flatten.length ≤
        (signedOcc mask owner).1.length)).card ≤ if d = 15 then 4 else 3 := by
  classical
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  have hPreviousRight : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles :=
    fun k hk => hprev k (by omega)
  have hSourceCanonicalRight : C ∈ canonicalWords n r := by
    have hStageCan : words ∅ ∈ canonicalWords n r := (hRun.family.stage ∅).canonical
    simpa only [hRun.family.source] using hStageCan
  have hRunRight := rank_winner_run_inv_of_previous
    (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound) (s := r + 1) (hs := by omega)
    (triangles := triangles) (hprev := hPreviousRight) (A := C) (hA := hSourceCanonicalRight)
    (hsmall := hSourceSmall) (hRun := hRun)
  dsimp only at hRunRight
  have hCanonicalRight : B⁻¹ ∈ canonicalWords n (r + 1) :=
    (rank_canonical_set_succ m n hm hn hbound r hr triangles hprev).inv B hB
  have hMirrorRight (T : Finset (Fin Ns)) : (T.image Fin.rev).image Fin.rev = T := by
    simp only [Finset.image_image, Function.comp_def, Fin.rev_rev]
    change Finset.image id T = T
    exact Finset.image_id
  have hMirrorRightFilter :
      (((mask.image Fin.rev).filter (fun k => k ≤ j.rev)).image Fin.rev) =
        mask.filter (fun k => j ≤ k) := by
    ext k
    constructor
    · intro hk
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨old, hold, hOld⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · simpa only [← hOld, Fin.rev_rev] using hold
      · exact Fin.rev_le_rev.mp (show v.rev.rev ≤ j.rev by
          simpa only [Fin.rev_rev] using (Finset.mem_filter.mp hv).2)
    · intro hk
      refine Finset.mem_image.mpr ⟨k.rev, Finset.mem_filter.mpr ⟨?_, ?_⟩, Fin.rev_rev k⟩
      · exact Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, rfl⟩
      · exact Fin.rev_le_rev.mpr (Finset.mem_filter.mp hk).2
  have hNoInteriorRight : ∀ k ∈ mask.image Fin.rev, k ≤ j.rev ∨ i.rev ≤ k := by
    intro k hk
    obtain ⟨old, hold, rfl⟩ := Finset.mem_image.mp hk
    rcases hNoInterior old hold with hLeft | hRight
    · exact Or.inr (Fin.rev_le_rev.mpr hLeft)
    · exact Or.inl (Fin.rev_le_rev.mpr hRight)
  have hFinalBoundRight (k : Fin Ns) :
      ((FreeGroup.invRev (signedOcc ((mask.image Fin.rev).image Fin.rev) k.rev).2.1).length : ℚ) ≤
        ((n : ℚ) / 2 + 46) * (lengths k.rev : ℚ) := by
    simpa only [hMirrorRight, FreeGroup.invRev_length] using hFinalBound k.rev
  have hChoiceRight : (if j.rev.val < Ns then choice (Ns - (j.rev.val + 1)) else false) = true := by
    simpa only [ite_eq_left j.rev.isLt, ← Fin.val_rev, Fin.rev_rev] using hJChoice
  have hInputRight : B⁻¹.toWord = FreeGroup.invRev oldCutRight ++
      FreeGroup.invRev (inputBeforeRight) := by
    simp only [FreeGroup.toWord_inv, hInputWord, FreeGroup.invRev_append]
  have hWordI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side mask i).maximal).2.1
  let marker := (List.replicate d markRoot.toWord).flatten
  let inverseMarker := (List.replicate d markRoot⁻¹.toWord).flatten
  let inverseBlock := inverseMarker ++ FreeGroup.invRev gap
  let inversePre := FreeGroup.invRev post ++ FreeGroup.invRev gap
  let inversePost := inverseMarker ++ FreeGroup.invRev pre
  let newSuffix := rightHead ++ retainedOutputTail
  have hInverseMarker : FreeGroup.invRev marker = inverseMarker := by
    simp only [marker, inverseMarker, invRev_flatten_replicate, FreeGroup.toWord_inv]
  have hBlockLength : marker.length + gap.length = block.length := by
    simpa only [marker, List.length_append] using congrArg List.length hBlock.symm
  have hInverseMarkerLength : inverseMarker.length = marker.length := by
    simp only [inverseMarker, marker, PowerRemainder.length_flatten_replicate,
      FreeGroup.toWord_inv, FreeGroup.invRev_length]
  have hInverseBlockLength : inverseBlock.length = block.length := by
    simpa only [inverseBlock, List.length_append, hInverseMarkerLength, FreeGroup.invRev_length]
        using
      hBlockLength
  have hMarkerPos : 0 < marker.length := by
    have hRootPos : 0 < markRoot.toWord.length := List.length_pos_iff.mpr (fun h =>
      (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) markRoot
          hMarkRoot).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp h))
    simp only [marker, PowerRemainder.length_flatten_replicate]
    exact Nat.mul_pos (by rcases hd with rfl | rfl <;> omega) hRootPos
  have hWordLength := congrArg List.length hWord
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hWordLength
  have hInversePower : (words mask)⁻¹.toWord =
      inversePre ++ (List.replicate (M - 1) inverseBlock).flatten ++ inversePost := by
    rw [FreeGroup.toWord_inv, hWord]
    simpa only [inversePre, inversePost, inverseBlock, hInverseMarker, hBlock] using
      invRev_marked_power_prefix_window pre post marker gap M hM
  have hRotateInverse : List.IsRotated inverseBlock period⁻¹.toWord := by
    have hFirst : List.IsRotated (FreeGroup.invRev block) period⁻¹.toWord := by
      apply List.IsRotated.symm
      obtain ⟨k, hk⟩ := hRotation.symm
      refine ⟨period.toWord.length - k % period.toWord.length, ?_⟩
      rw [← hk, invRev_rotate, FreeGroup.toWord_inv]
    have hSecond : List.IsRotated inverseBlock (FreeGroup.invRev block) := by
      rw [hBlock, FreeGroup.invRev_append, hInverseMarker]
      change List.IsRotated (inverseMarker ++ FreeGroup.invRev gap)
        (FreeGroup.invRev gap ++ inverseMarker)
      exact List.isRotated_append
    exact hSecond.trans hFirst
  have hNotInverse : period⁻¹ ^ n ∉ (⋃ q ≤ r + 1, relators n q) := by
    intro hMem
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨hqr, hRel⟩ := Set.mem_iUnion.mp hq
    have hBack : (period⁻¹ ^ n)⁻¹ ∈ relators n q := by
      by_cases hCurrent : q = r + 1
      · subst q
        exact relators_inv_of_core n (r + 1) (by omega) (by omega) hCore _ hRel
      · exact (hCore q (by omega)).rel_inv _ hRel
    rw [inv_pow, inv_inv] at hBack
    exact hPeriodAbsent (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqr, hBack⟩⟩)
  have hMarkInverse : markRoot⁻¹ ^ n ∈ relators n (r + 1) := by
    simpa only [inv_pow] using
      relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (markRoot ^ n) hMarkRoot
  have hSourceInverse : C⁻¹.toWord = FreeGroup.invRev oldCutRight ++
      FreeGroup.invRev (sourceBeforeRight) := by
    simp only [FreeGroup.toWord_inv, hSourceWord, FreeGroup.invRev_append]
  have hRightOnlyCut : (words (mask.filter (fun k => j ≤ k))).toWord =
      (sourceBeforeRight) ++ newSuffix := by
    have hTail : retainedSourceHead ++ F = sourceBeforeRight := by
      apply List.append_cancel_right (bs := oldCutRight)
      simpa only [hSourceCutRight, hRetainedCutRight, List.append_assoc] using
        hCoherentSource.symm.trans hSourceWord
    calc
      (words (mask.filter (fun k => j ≤ k))).toWord = (retainedSourceHead ++ F) ++ newSuffix := by
        simpa only [hRetainedCutRight, newSuffix, List.append_assoc] using hCoherentRightOutput
      _ = (sourceBeforeRight) ++ newSuffix := by rw [hTail]
  have hLeftOnlyInverse : (words
      (((mask.image Fin.rev).filter (fun k => k ≤ j.rev)).image Fin.rev))⁻¹.toWord =
      FreeGroup.invRev newSuffix ++ FreeGroup.invRev (sourceBeforeRight) := by
    simp only [hMirrorRightFilter, FreeGroup.toWord_inv, hRightOnlyCut, FreeGroup.invRev_append]
  have hSuffixRetained : newSuffix <:+ (words mask).toWord := by
    refine ⟨retainedOutputHead ++ F, ?_⟩
    simpa only [newSuffix, hRetainedCutRight, List.append_assoc] using hCoherentOutput.symm
  have hPrefixRetained : FreeGroup.invRev newSuffix <+: (words mask)⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv] using invRev_isSuffix hSuffixRetained
  have hWholeInverse :
      (FreeGroup.invRev (familyOcc ∅ owner).2.2).length +
        (FreeGroup.invRev (familyOcc ∅ owner).2.1).length ≤ (FreeGroup.invRev oldCutRight).length
            := by
    simpa only [FreeGroup.invRev_length, Nat.add_comm] using hWholeRight
  have hLastInverse (k : Fin Ns)
      (hk : (FreeGroup.invRev (familyOcc ((∅ : Finset (Fin Ns)).image Fin.rev) k.rev).2.2).length +
        (FreeGroup.invRev (familyOcc ((∅ : Finset (Fin Ns)).image Fin.rev) k.rev).2.1).length ≤
          (FreeGroup.invRev oldCutRight).length) : k ≤ owner.rev := by
    apply Fin.rev_le_rev.mp
    simpa only [Finset.image_empty, FreeGroup.invRev_length, Nat.add_comm, Fin.rev_rev] using
      hFirstWholeRight k.rev (by simpa only [Finset.image_empty, FreeGroup.invRev_length,
          Nat.add_comm] using hk)
  have hSourceRightInverse : (FreeGroup.invRev oldCutRight).length <
      (FreeGroup.invRev (familyOcc ((∅ : Finset (Fin Ns)).image Fin.rev) i.rev.rev).2.2).length
          := by
    simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using hSourceWholeRight
  have hWindowEnd : inversePre.length + (M - 1) * inverseBlock.length ≤
      (words mask).toWord.length - originalStart := by
    have hMultiply : M * block.length = (M - 1) * block.length + block.length := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul]
    simp only [inversePre, List.length_append, FreeGroup.invRev_length, hInverseBlockLength]
    omega
  exact right_budget_of_reflected_owner
    hRun hm hn hbound hr hprev B mask i j oldCutRight sourceBeforeRight inputBeforeRight
    retainedSourceTail retainedOutputTail lostRight capRight hSourceTail hOutputTail
    hCapRight originalStart hOriginI owner hOwnerBefore hWholeRight hFirstWholeRight
    rightHead hSourceCutRight period markRoot hPeriodPrimitive hPeriodCanonical hMarkRoot d
    hd block gap pre post hBlock M hInside hGlobal hCore hRunRight hCanonicalRight hMirrorRight
    hNoInteriorRight hFinalBoundRight hChoiceRight hInputRight hWordI hInverseMarker
    hBlockLength hInverseMarkerLength hInverseBlockLength hMarkerPos hWordLength hInversePower
    hRotateInverse hNotInverse hMarkInverse hSourceInverse hLeftOnlyInverse hSuffixRetained
    hPrefixRetained hWholeInverse hLastInverse hSourceRightInverse hWindowEnd

end
section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (B : FreeGroup (Fin m)) (hB : B ∈ canonicalWords n (r + 1))
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (mask : Finset (Fin Ns)) (i j : Fin Ns)
    (hNoInterior : ∀ k ∈ mask, k ≤ i ∨ j ≤ k)
    (hFinalBound : ∀ k, ((signedOcc mask k).2.1.length : ℚ) ≤
      ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hJChoice : choice j.val = true)
    (oldCutRight inputBeforeRight
      retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail
      retained lostRight capRight : List (Fin m × Bool))
    (hInputWord : B.toWord = inputBeforeRight ++ oldCutRight)
    (hCoherentSource : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail)
    (hCoherentOutput : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail)
    (hCoherentRightOutput : (words (mask.filter (fun k => j ≤ k))).toWord =
      retainedSourceHead ++ retained ++ retainedOutputTail)
    (hSourceTail : retainedSourceTail = lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)
    (hOutputTail : retainedOutputTail = capRight ++ (signedOcc mask j).2.1 ++ (signedOcc mask
        j).2.2)
    (hCapRight : ∀ b, b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: capRight)
    (hSourceWholeRight : oldCutRight.length < (familyOcc ∅ i).2.2.length)
    (hj : j ∈ mask)
    (hEligibleI : 78 * lengths i ≤ (signedOcc mask i).2.1.length)
    (hEligibleJ : 78 * lengths j ≤ (signedOcc mask j).2.1.length)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyclic : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (N : ℕ) (hN : 15 ≤ N) (originalPre originalPost : List (Fin m × Bool))
    (hOriginalWord : (words mask).toWord = originalPre ++ (List.replicate N a.toWord).flatten ++
        originalPost)
    (hinterior : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n (r + 1) ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))

namespace rank_right_selected_phase_owner

variable
    (_hi : i ∈ mask)
    (hOriginI : (signedOcc mask i).1.length ≤ originalPre.length)
    (hTerminalJ : originalPre.length + N * a.toWord.length ≤
      (signedOcc mask j).1.length + (signedOcc mask j).2.1.length)
    (rightHead F : List (Fin m × Bool))
    (hSourceCutRight : oldCutRight = rightHead ++ retainedSourceTail)
    (hRetainedCutRight : retained = F ++ rightHead)
    (hFNonempty : F ≠ [])
    (markRootR : FreeGroup (Fin m)) (hRootR : markRootR ^ n ∈ relators n (r + 1))
    (dR : ℕ) (hdR : dR = 15 ∨ dR = 30)
    (blockR gapR preR postR cropBeforeR cropAfterR : List (Fin m × Bool))
    (hRotationR : List.IsRotated blockR a.toWord)
    (hBlockR : blockR = (List.replicate dR markRootR.toWord).flatten ++ gapR)
    (countR : ℕ) (hCountR : countR = N - 1)
    (hWordR : (words mask).toWord = preR ++ (List.replicate countR blockR).flatten ++ postR)
    (hStartR : originalPre.length ≤ preR.length)
    (hEndR : preR.length + countR * blockR.length ≤ originalPre.length + N * a.toWord.length)
    (hCropR : (List.replicate N a.toWord).flatten =
      cropBeforeR ++ (List.replicate countR blockR).flatten ++ cropAfterR)
    (hThreeRight : (List.replicate 2 blockR).flatten ++
      (List.replicate dR markRootR.toWord).flatten <:+: rightHead ++ capRight)

private abbrev ReflectedInputOwnerConstraints : Prop :=
    let marker : List (Fin m × Bool) := (List.replicate dR markRootR.toWord).flatten
    let inverseMarker : List (Fin m × Bool) := (List.replicate dR markRootR⁻¹.toWord).flatten
    let inverseBlock : List (Fin m × Bool) := inverseMarker ++ FreeGroup.invRev gapR
    let inversePre : List (Fin m × Bool) := FreeGroup.invRev postR ++ FreeGroup.invRev gapR
    let inversePost : List (Fin m × Bool) := inverseMarker ++ FreeGroup.invRev preR
    let inversePeriod : FreeGroup (Fin m) := FreeGroup.mk inverseBlock
    ∀ (_ : FreeGroup.invRev marker = inverseMarker),
    ∀ (_ : inverseBlock ~r a⁻¹.toWord),
    ∀ (_ : markRootR⁻¹ ^ n ∈ relators n (r + 1)),
    ∀ (inverseIndex : ℕ),
    ∀ (_ : a⁻¹.toWord.rotate inverseIndex = inverseBlock),
    ∀ (_ : FreeGroup.IsCyclicallyReduced inverseBlock),
    ∀ (_ : inversePeriod.toWord = inverseBlock),
    ∀ (_ : IsPrimitive inversePeriod),
    ∀ (_ : IsCyclicallyCanonical n r inversePeriod),
    ∀ (_ : inversePeriod ^ n ∉ ⋃ q, ⋃ (_ : q ≤ r + 1), relators n q),
    ∀ (_ : (words mask)⁻¹.toWord = inversePre ++ (List.replicate (countR - 1)
      inversePeriod.toWord).flatten ++ inversePost),
    ∀ (_ : (List.replicate N a⁻¹.toWord).flatten =
      FreeGroup.invRev cropAfterR ++ FreeGroup.invRev gapR ++ (List.replicate (countR - 1)
      inversePeriod.toWord).flatten ++
        (inverseMarker ++ FreeGroup.invRev cropBeforeR)),
    ∀ (_ : (FreeGroup.mk (List.replicate (countR - 1) inversePeriod.toWord).flatten).toWord =
      (List.replicate (countR - 1) inversePeriod.toWord).flatten),
    ∃ owner,
      i < owner ∧
        owner ≤ j ∧
          (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤ oldCutRight.length
      ∧
            (∀ (k : Fin Ns), (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤
      oldCutRight.length → owner ≤ k) ∧
              78 * (signedRoots mask owner).toWord.length ≤ (signedOcc mask owner).2.1.length
      ∧
                originalPre.length + N * a.toWord.length ≤
                  (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length

section

variable
    (hCore : ∀ k ≤ r + 1 - 1, RankCoreHypotheses m n k triangles)
    (hRunRight : RankWinnerRunHypotheses m n (r + 1) Ns C⁻¹ (fun j => lengths j.rev) (fun j =>
      FreeGroup.invRev (cores j.rev))
      (fun j => (FreeGroup.mk (cores j.rev))⁻¹ * (coreRoots j.rev)⁻¹ * FreeGroup.mk (cores
      j.rev))
      (fun T => (words (Finset.image Fin.rev T))⁻¹)
      (fun T j =>
        (FreeGroup.invRev (familyOcc (Finset.image Fin.rev T) j.rev).2.2,
          FreeGroup.invRev (familyOcc (Finset.image Fin.rev T) j.rev).2.1,
          FreeGroup.invRev (familyOcc (Finset.image Fin.rev T) j.rev).1))
      (fun T j =>
        (FreeGroup.mk (familyOcc (Finset.image Fin.rev T) j.rev).2.1)⁻¹ * (familyRoots
      (Finset.image Fin.rev T) j.rev)⁻¹ *
          FreeGroup.mk (familyOcc (Finset.image Fin.rev T) j.rev).2.1)
      (fun T j => FreeGroup.invRev (familyRight (Finset.image Fin.rev T) j.rev))
      (fun T j => FreeGroup.invRev (familyLeft (Finset.image Fin.rev T) j.rev))
      (fun T j =>
        (FreeGroup.invRev (sideOcc (Finset.image Fin.rev T) j.rev).2.2,
          FreeGroup.invRev (sideOcc (Finset.image Fin.rev T) j.rev).2.1,
          FreeGroup.invRev (sideOcc (Finset.image Fin.rev T) j.rev).1))
      (fun T j =>
        (FreeGroup.mk (sideOcc (Finset.image Fin.rev T) j.rev).2.1)⁻¹ * (sideRoots
      (Finset.image Fin.rev T) j.rev)⁻¹ *
          FreeGroup.mk (sideOcc (Finset.image Fin.rev T) j.rev).2.1)
      (fun T j =>
        (FreeGroup.invRev (signedOcc (Finset.image Fin.rev T) j.rev).2.2,
          FreeGroup.invRev (signedOcc (Finset.image Fin.rev T) j.rev).2.1,
          FreeGroup.invRev (signedOcc (Finset.image Fin.rev T) j.rev).1))
      (fun T j =>
        (FreeGroup.mk (signedOcc (Finset.image Fin.rev T) j.rev).2.1)⁻¹ * (signedRoots
      (Finset.image Fin.rev T) j.rev)⁻¹ *
          FreeGroup.mk (signedOcc (Finset.image Fin.rev T) j.rev).2.1)
      (fun T j => FreeGroup.invRev (signedRight (Finset.image Fin.rev T) j.rev))
      (fun T j => FreeGroup.invRev (signedLeft (Finset.image Fin.rev T) j.rev))
      (fun j b => FreeGroup.invRev (sideCores j.rev b))
      (fun j b => (FreeGroup.mk (sideCores j.rev b))⁻¹ * (sideCoreRoots j.rev b)⁻¹ *
      FreeGroup.mk (sideCores j.rev b))
      (fun j l own q => cost j.rev q own l) (fun i j => interacts i.rev j.rev) (fun j own =>
      allowedRight j.rev own)
      (fun j own => allowedLeft j.rev own) (fun j own => ((minimum j.rev own).2, (minimum
      j.rev own).1))
      (fun j own => Finset.image Fin.rev (corners j.rev own)) fun k => if k < Ns then choice
      (Ns - (k + 1)) else false)
    (hCanonicalRight : B⁻¹ ∈ canonicalWords n (r + 1))
    (hMirrorRight : ∀ (T : Finset (Fin Ns)), Finset.image Fin.rev (Finset.image Fin.rev T) =
      T)
    (hMirrorRightFilter : Finset.image Fin.rev ({k ∈ Finset.image Fin.rev mask | k ≤ j.rev}) =
      {k ∈ mask | j ≤ k})
    (hNoInteriorRight : ∀ k ∈ Finset.image Fin.rev mask, k ≤ j.rev ∨ i.rev ≤ k)
    (hFinalBoundRight : ∀ (k : Fin Ns),
      (↑(FreeGroup.invRev (signedOcc (Finset.image Fin.rev (Finset.image Fin.rev mask))
      k.rev).2.1).length : ℚ) ≤
        ((↑n : ℚ) / 2 + 46) * (↑(lengths k.rev) : ℚ))
    (hChoiceRight : (if (↑j.rev : ℕ) < Ns then choice (Ns - ((↑j.rev : ℕ) + 1)) else false) =
      true)
    (hJLongRight : 78 *
        ((FreeGroup.mk (signedOcc (Finset.image Fin.rev (Finset.image Fin.rev mask))
      j.rev.rev).2.1)⁻¹ *
                (signedRoots (Finset.image Fin.rev (Finset.image Fin.rev mask)) j.rev.rev)⁻¹ *
              FreeGroup.mk (signedOcc (Finset.image Fin.rev (Finset.image Fin.rev mask))
      j.rev.rev).2.1).toWord.length ≤
      (FreeGroup.invRev (signedOcc (Finset.image Fin.rev (Finset.image Fin.rev mask))
      j.rev.rev).2.1).length)
    (hInputRight : B⁻¹.toWord = FreeGroup.invRev oldCutRight ++ FreeGroup.invRev
      inputBeforeRight)

include hm hn hbound hCore a N hcyclic hinterior in
private theorem reflected_crop_has_no_large_interior_occurrence
    (before middle after : List (Fin m × Bool))
    (hMiddle : (FreeGroup.mk middle).toWord = middle)
    (hCrop : (List.replicate N a⁻¹.toWord).flatten = before ++ middle ++ after) :
    ¬(∃ L' u R' : List (Fin m × Bool), L' ≠ [] ∧ R' ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk middle) L' u R' ∧
      ∃ b J, b ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J b.toWord).flatten ∧
        78 * b.toWord.length ≤ u.length) := by
  rintro ⟨L', u, R', hL, hR, hMax, b, K, hb, hPeriod, hLong⟩
  have hLocalWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hMax).2.1
  rw [hMiddle] at hLocalWord
  have hTarget : (a⁻¹ ^ N).toWord =
      (before ++ L') ++ u ++
        (R' ++ after) := by
    rw [word_pow_of_cyclicallyReduced a⁻¹ (hcyclic.inv_of_core hCore).cyclicallyReduced N,
      hCrop, hLocalWord]
    simp only [List.append_assoc]
  have hMaxLarge := hMax.of_same_neighbors m n hm hn hbound (r + 1) hCore
    (FreeGroup.mk middle) (a⁻¹ ^ N)
    L' u R' (before ++ L')
    (R' ++ after) hTarget
    (by simp only [List.getLast?_append_of_ne_nil _ hL])
    (by simp only [List.head?_append_of_ne_nil R' hR])
  have hMaxBack := hMaxLarge.inv m n hm hn hbound (r + 1) hCore
  simp only [inv_pow, inv_inv] at hMaxBack
  obtain ⟨hbInv, hbLength, ⟨J, hPeriodInv⟩, _⟩ := inverse_rank_fractional_period_properties
    m n hm hn hbound (r + 1) (by omega) hCore b hb u K hPeriod
  apply hinterior
  refine ⟨FreeGroup.invRev (R' ++ after),
      FreeGroup.invRev u,
    FreeGroup.invRev (before ++ L'), ?_, ?_,
    hMaxBack, (FreeGroup.mk u)⁻¹ * b⁻¹ * FreeGroup.mk u, J, hbInv, hPeriodInv,
    by simpa only [hbLength, FreeGroup.invRev_length] using hLong⟩
  · intro hNil
    have hLength := congrArg List.length hNil
    simp only [FreeGroup.invRev_length, List.length_append, List.length_nil] at hLength
    exact hR (List.length_eq_zero_iff.mp (by omega))
  · intro hNil
    have hLength := congrArg List.length hNil
    simp only [FreeGroup.invRev_length, List.length_append, List.length_nil] at hLength
    exact hL (List.length_eq_zero_iff.mp (by omega))

include hRun hm hn hbound hr hprev B mask i j oldCutRight inputBeforeRight retainedSourceHead
    retainedSourceTail retainedOutputHead retainedOutputTail retained lostRight capRight
    hCoherentSource hCoherentOutput hCoherentRightOutput hSourceTail hOutputTail hCapRight
    hSourceWholeRight hj hEligibleI a ha hcyclic hnot N hN originalPre originalPost
    hOriginalWord hinterior hOriginI rightHead F hSourceCutRight hRetainedCutRight hFNonempty
    markRootR hRootR dR hdR blockR gapR preR postR cropBeforeR cropAfterR hRotationR hBlockR
    countR hCountR hWordR hStartR hEndR hThreeRight hCore hRunRight hCanonicalRight hMirrorRight
    hMirrorRightFilter hNoInteriorRight hFinalBoundRight hChoiceRight hJLongRight hInputRight in
private theorem right_owner_of_reflected_input
    (_ : (signedOcc mask j).2.2.length ≤ originalPost.length) :
    ReflectedInputOwnerConstraints (m := m) (n := n) (r := r) (Ns := Ns) (words := words)
      (familyOcc := familyOcc) (signedOcc := signedOcc) (signedRoots := signedRoots) mask i j
      oldCutRight a N originalPre markRootR dR gapR preR postR cropBeforeR cropAfterR countR := by
  unfold ReflectedInputOwnerConstraints
  classical
  intro marker inverseMarker inverseBlock inversePre inversePost inversePeriod hInverseMarker
    hRotationInverse hRootInverse inverseIndex hInverseRotate hInverseReduced
    hInversePeriodWord hInversePrimitive hInverseCanonical hInverseAbsent hInverseFoldWord
    hInverseCrop hInversePowerWord
  let inverseHalf : List (Fin m × Bool) := (List.replicate 15 markRootR⁻¹.toWord).flatten
  let inverseGap : List (Fin m × Bool) := if dR = 15 then FreeGroup.invRev gapR else
    inverseHalf ++ FreeGroup.invRev gapR
  have hInverseSmall := reflected_crop_has_no_large_interior_occurrence
    hm hn hbound a hcyclic N hinterior hCore
    (FreeGroup.invRev cropAfterR ++ FreeGroup.invRev gapR)
    (List.replicate (countR - 1) inversePeriod.toWord).flatten
    (inverseMarker ++ FreeGroup.invRev cropBeforeR) hInversePowerWord
    (by simpa only [List.append_assoc] using hInverseCrop)
  have hSourceInverse : C⁻¹.toWord = FreeGroup.invRev retainedSourceTail ++
      FreeGroup.invRev retained ++ FreeGroup.invRev retainedSourceHead := by
    simp only [FreeGroup.toWord_inv, hCoherentSource, FreeGroup.invRev_append, List.append_assoc]
  have hLeftOnlyInverse : (words
      (((mask.image Fin.rev).filter (fun k => k ≤ j.rev)).image Fin.rev))⁻¹.toWord =
      FreeGroup.invRev retainedOutputTail ++ FreeGroup.invRev retained ++ FreeGroup.invRev
          retainedSourceHead := by
    simp only [hMirrorRightFilter, FreeGroup.toWord_inv, hCoherentRightOutput,
      FreeGroup.invRev_append, List.append_assoc]
  have hFinalInverse : (words ((mask.image Fin.rev).image Fin.rev))⁻¹.toWord =
      FreeGroup.invRev retainedOutputTail ++ FreeGroup.invRev retained ++ FreeGroup.invRev
          retainedOutputHead := by
    simp only [hMirrorRight, FreeGroup.toWord_inv, hCoherentOutput, FreeGroup.invRev_append,
        List.append_assoc]
  have hBigGuardsInverse : inverseMarker ++ FreeGroup.invRev gapR ++ inverseMarker ++
      FreeGroup.invRev gapR ++ inverseMarker <:+:
        FreeGroup.invRev capRight ++ FreeGroup.invRev rightHead := by
    simpa only [hBlockR, FreeGroup.invRev_append, invRev_flatten_replicate, FreeGroup.toWord_inv,
      inverseMarker, List.replicate_succ, List.replicate_zero, List.flatten_cons,
          List.flatten_nil,
      List.append_nil, List.append_assoc] using invRev_isInfix hThreeRight
  have hHalfBlock : inverseBlock = inverseHalf ++ inverseGap := by
    rcases hdR with rfl | rfl
    · simp only [inverseBlock, inverseMarker, inverseHalf, inverseGap, ite_eq_left rfl]
    · have hDouble : (List.replicate 30 markRootR⁻¹.toWord).flatten = inverseHalf ++ inverseHalf
        := by
        simp only [inverseHalf, show 30 = 15 + 15 from rfl, List.replicate_add,
            List.flatten_append]
      simp only [inverseBlock, inverseMarker, inverseGap, hDouble,
        ite_eq_right (show (30 : ℕ) ≠ 15 by omega), List.append_assoc]
  have hGuardsInverse : inverseHalf ++ inverseGap ++ inverseHalf ++ inverseGap ++ inverseHalf <:+:
      FreeGroup.invRev capRight ++ FreeGroup.invRev rightHead := by
    apply List.IsInfix.trans (l₂ := inverseMarker ++ FreeGroup.invRev gapR ++ inverseMarker ++
      FreeGroup.invRev gapR ++ inverseMarker) ?_ hBigGuardsInverse
    rcases hdR with rfl | rfl
    · simpa only [inverseGap, inverseMarker, inverseHalf, ite_eq_left rfl] using
        (List.infix_refl (inverseHalf ++ FreeGroup.invRev gapR ++ inverseHalf ++ FreeGroup.invRev
            gapR ++ inverseHalf))
    · refine ⟨[], inverseHalf, ?_⟩
      simp only [inverseGap, inverseMarker, inverseHalf, ite_eq_right (show (30 : ℕ) ≠ 15 by
          omega),
        show 30 = 15 + 15 from rfl, List.replicate_add, List.flatten_append,
        List.nil_append, List.append_assoc]
  have hAvoidInverse : ¬inverseHalf <:+: FreeGroup.invRev capRight := by
    intro hSub
    apply hCapRight markRootR hRootR
    simpa only [inverseHalf, FreeGroup.invRev_invRev, invRev_flatten_replicate,
      FreeGroup.toWord_inv] using invRev_isInfix hSub
  have hSourceHeadInverse : FreeGroup.invRev retainedSourceTail =
      FreeGroup.invRev (familyOcc ∅ j).2.2 ++ FreeGroup.invRev (familyOcc ∅ j).2.1 ++
        FreeGroup.invRev lostRight := by
    simp only [hSourceTail, FreeGroup.invRev_append, List.append_assoc]
  have hOutputHeadInverse : FreeGroup.invRev retainedOutputTail =
      FreeGroup.invRev (signedOcc mask j).2.2 ++ FreeGroup.invRev (signedOcc mask j).2.1 ++
        FreeGroup.invRev capRight := by
    simp only [hOutputTail, FreeGroup.invRev_append, List.append_assoc]
  have hCutInverse : FreeGroup.invRev oldCutRight =
      FreeGroup.invRev retainedSourceTail ++ FreeGroup.invRev rightHead := by
    simp only [hSourceCutRight, FreeGroup.invRev_append]
  have hZInverse : FreeGroup.invRev retained = FreeGroup.invRev rightHead ++ FreeGroup.invRev
      F := by
    simp only [hRetainedCutRight, FreeGroup.invRev_append]
  have hFInverse : FreeGroup.invRev F ≠ [] := by
    intro hEmpty
    have hLength := congrArg List.length hEmpty
    simp only [FreeGroup.invRev_length, List.length_nil] at hLength
    exact hFNonempty (List.length_eq_zero_iff.mp hLength)
  have hSourceRightInverse : (FreeGroup.invRev oldCutRight).length <
      (FreeGroup.invRev (familyOcc ((∅ : Finset (Fin Ns)).image Fin.rev) i.rev.rev).2.2).length
          := by
    simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using hSourceWholeRight
  have hPhaseWordLength := congrArg List.length hWordR
  have hOriginalWordLength := congrArg List.length hOriginalWord
  simp only [List.length_append,
    PowerRemainder.length_flatten_replicate] at hPhaseWordLength hOriginalWordLength
  have hBlockLengthR : blockR.length = a.toWord.length := hRotationR.perm.length_eq
  have hCountLengthR : countR * blockR.length = countR * a.toWord.length :=
    congrArg (fun k => countR * k) hBlockLengthR
  have hOriginInverse :
      (FreeGroup.invRev (signedOcc ((mask.image Fin.rev).image Fin.rev) j.rev.rev).2.2).length ≤
          inversePre.length := by
    simp only [hMirrorRight, Fin.rev_rev, inversePre, FreeGroup.invRev_length, List.length_append]
    omega
  obtain ⟨inverseOwner, hJOwner, hOwnerI, hWholeInverse, hLastInverse, hLongInverse,
      hStartInverse⟩ :=
    exists_rank_left_prepared_last_whole_owner_with_eligible_folded_start (hRun := hRunRight)
      hm hn hbound hr hprev B⁻¹ hCanonicalRight (mask.image Fin.rev) j.rev i.rev
      (Finset.mem_image.mpr ⟨j, hj, rfl⟩) hChoiceRight hNoInteriorRight hJLongRight
      hFinalBoundRight (FreeGroup.invRev retainedSourceTail) (FreeGroup.invRev retainedOutputTail)
      (FreeGroup.invRev retained) (FreeGroup.invRev retainedSourceHead) (FreeGroup.invRev
          retainedOutputHead)
      (FreeGroup.invRev oldCutRight) (FreeGroup.invRev (inputBeforeRight))
      (FreeGroup.invRev lostRight) (FreeGroup.invRev capRight) (FreeGroup.invRev rightHead)
          (FreeGroup.invRev F)
      hSourceInverse hLeftOnlyInverse hFinalInverse
      (by simpa only [Finset.image_empty, Fin.rev_rev] using hSourceHeadInverse)
      (by simpa only [hMirrorRight, Fin.rev_rev] using hOutputHeadInverse)
      hCutInverse hZInverse hFInverse hInputRight hSourceRightInverse
      inversePeriod markRootR⁻¹ hInversePrimitive hInverseCanonical hInverseAbsent hRootInverse
      inverseGap inversePre inversePost
      (by simpa only [hInversePeriodWord, inverseHalf] using hHalfBlock)
      hAvoidInverse hGuardsInverse (countR - 1) (by rw [hCountR]; omega)
      (by simpa only [hMirrorRight] using hInverseFoldWord) hInverseSmall hOriginInverse
  let owner := inverseOwner.rev
  have hIOwner : i < owner := by
    exact Fin.rev_lt_rev.mp (show inverseOwner.rev.rev < i.rev by
      simpa only [Fin.rev_rev] using hOwnerI)
  have hOwnerJ : owner ≤ j := by
    exact Fin.rev_le_rev.mp (show j.rev ≤ inverseOwner.rev.rev by
      simpa only [Fin.rev_rev] using hJOwner)
  have hWhole : (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤
      oldCutRight.length := by
    simpa only [owner, Finset.image_empty, FreeGroup.invRev_length, Nat.add_comm] using
        hWholeInverse
  have hFirst (k : Fin Ns)
      (hk : (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤ oldCutRight.length) : owner
          ≤ k := by
    have h := hLastInverse k.rev (by
      simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length, Nat.add_comm] using
          hk)
    exact Fin.rev_le_rev.mp (show k.rev ≤ inverseOwner.rev.rev by
      simpa only [Fin.rev_rev] using h)
  have hLong : 78 * (signedRoots mask owner).toWord.length ≤ (signedOcc mask owner).2.1.length :=
      by
    rw [(hRunRight.signed.side (mask.image Fin.rev) inverseOwner).period_length] at hLongInverse
    rw [(hRun.signed.side mask owner).period_length]
    simpa only [owner, hMirrorRight, FreeGroup.invRev_length] using hLongInverse
  have hOwnerRight : (signedOcc mask owner).2.2.length ≤ postR.length + gapR.length := by
    simpa only [owner, hMirrorRight, inversePre, List.length_append, FreeGroup.invRev_length]
        using hStartInverse
  have hHLength : gapR.length ≤ a.toWord.length := by
    have hLength := congrArg List.length hBlockR
    simp only [List.length_append] at hLength
    omega
  have hCountMultiply : N * a.toWord.length = countR * a.toWord.length + a.toWord.length := by
    rw [hCountR]
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have hOwnerWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side mask owner).maximal).2.1
  have hOwnerWordLength := congrArg List.length hOwnerWord
  simp only [List.length_append] at hOwnerWordLength
  have hOwnerEndThree : originalPre.length + 3 * a.toWord.length ≤
      (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length := by
    have hMultiply := Nat.mul_le_mul_right a.toWord.length (show 5 ≤ N by omega)
    omega
  have hOriginalOwner := rank_signed_endpoints_bracket_original_foreign_power (hRun := hRun)
    hm hn hbound hr hprev mask a ha hcyclic hnot N (by omega)
    originalPre originalPost hOriginalWord hinterior i owner
    (by simpa only [(hRun.signed.side mask i).period_length] using hEligibleI)
    hLong (by omega) hOwnerEndThree
  exact ⟨owner, hIOwner, hOwnerJ, hWhole, hFirst, hLong, hOriginalOwner.2⟩

end

end rank_right_selected_phase_owner

open rank_right_selected_phase_owner

include hRun hm hn hbound hr hprev B hB hSourceSmall mask i j hNoInterior hFinalBound hJChoice
    oldCutRight inputBeforeRight retainedSourceHead retainedSourceTail retainedOutputHead
    retainedOutputTail retained lostRight capRight hInputWord hCoherentSource hCoherentOutput
    hCoherentRightOutput hSourceTail hOutputTail hCapRight hSourceWholeRight hj hEligibleI
    hEligibleJ a ha hcyclic hnot N hN originalPre originalPost hOriginalWord hinterior in
theorem rank_right_selected_phase_owner
    (_hi : i ∈ mask)
    (hOriginI : (signedOcc mask i).1.length ≤ originalPre.length)
    (hTerminalJ : originalPre.length + N * a.toWord.length ≤
      (signedOcc mask j).1.length + (signedOcc mask j).2.1.length)
    (rightHead F : List (Fin m × Bool))
    (hSourceCutRight : oldCutRight = rightHead ++ retainedSourceTail)
    (hRetainedCutRight : retained = F ++ rightHead)
    (hFNonempty : F ≠ [])
    (markRootR : FreeGroup (Fin m)) (hRootR : markRootR ^ n ∈ relators n (r + 1))
    (dR : ℕ) (hdR : dR = 15 ∨ dR = 30)
    (blockR gapR preR postR cropBeforeR cropAfterR : List (Fin m × Bool))
    (hRotationR : List.IsRotated blockR a.toWord)
    (hBlockR : blockR = (List.replicate dR markRootR.toWord).flatten ++ gapR)
    (countR : ℕ) (hCountR : countR = N - 1)
    (hWordR : (words mask).toWord = preR ++ (List.replicate countR blockR).flatten ++ postR)
    (hStartR : originalPre.length ≤ preR.length)
    (hEndR : preR.length + countR * blockR.length ≤ originalPre.length + N * a.toWord.length)
    (hCropR : (List.replicate N a.toWord).flatten =
      cropBeforeR ++ (List.replicate countR blockR).flatten ++ cropAfterR)
    (hThreeRight : (List.replicate 2 blockR).flatten ++
      (List.replicate dR markRootR.toWord).flatten <:+: rightHead ++ capRight) :
    ∃ owner : Fin Ns, i < owner ∧ owner ≤ j ∧
      (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤ oldCutRight.length ∧
      (∀ k : Fin Ns,
        (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤ oldCutRight.length → owner ≤ k) ∧
      78 * (signedRoots mask owner).toWord.length ≤ (signedOcc mask owner).2.1.length ∧
      originalPre.length + N * a.toWord.length ≤
        (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length := by
  classical
  have hCore : ∀ k, k ≤ (r + 1) - 1 → RankCoreHypotheses m n k triangles :=
    fun k hk => (hprev k (by omega)).toRankCoreHypotheses
  have hPreviousRight : ∀ k, k ≤ (r + 1) - 1 → RankConstructionHypotheses m n k triangles :=
    fun k hk => hprev k (by omega)
  have hSourceCanonicalRight : C ∈ canonicalWords n r := by
    have hStageCan : words ∅ ∈ canonicalWords n r := (hRun.family.stage ∅).canonical
    simpa only [hRun.family.source] using hStageCan
  have hRunRight := rank_winner_run_inv_of_previous
    (m := m) (n := n) (hm := hm) (hn := hn) (hbound := hbound) (s := r + 1) (hs := by omega)
    (triangles := triangles) (hprev := hPreviousRight) (A := C) (hA := hSourceCanonicalRight)
    (hsmall := hSourceSmall) (hRun := hRun)
  dsimp only at hRunRight
  have hCanonicalRight : B⁻¹ ∈ canonicalWords n (r + 1) :=
    (rank_canonical_set_succ m n hm hn hbound r hr triangles hprev).inv B hB
  have hMirrorRight (T : Finset (Fin Ns)) : (T.image Fin.rev).image Fin.rev = T := by
    simp only [Finset.image_image, Function.comp_def, Fin.rev_rev]
    change Finset.image id T = T
    exact Finset.image_id
  have hMirrorRightFilter :
      (((mask.image Fin.rev).filter (fun k => k ≤ j.rev)).image Fin.rev) =
        mask.filter (fun k => j ≤ k) := by
    ext k
    constructor
    · intro hk
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨old, hold, hOld⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_⟩
      · simpa only [← hOld, Fin.rev_rev] using hold
      · exact Fin.rev_le_rev.mp (show v.rev.rev ≤ j.rev by
          simpa only [Fin.rev_rev] using (Finset.mem_filter.mp hv).2)
    · intro hk
      refine Finset.mem_image.mpr ⟨k.rev, Finset.mem_filter.mpr ⟨?_, ?_⟩, Fin.rev_rev k⟩
      · exact Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, rfl⟩
      · exact Fin.rev_le_rev.mpr (Finset.mem_filter.mp hk).2
  have hNoInteriorRight : ∀ k ∈ mask.image Fin.rev, k ≤ j.rev ∨ i.rev ≤ k := by
    intro k hk
    obtain ⟨old, hold, rfl⟩ := Finset.mem_image.mp hk
    rcases hNoInterior old hold with hLeft | hRight
    · exact Or.inr (Fin.rev_le_rev.mpr hLeft)
    · exact Or.inl (Fin.rev_le_rev.mpr hRight)
  have hFinalBoundRight (k : Fin Ns) :
      ((FreeGroup.invRev (signedOcc ((mask.image Fin.rev).image Fin.rev) k.rev).2.1).length : ℚ) ≤
        ((n : ℚ) / 2 + 46) * (lengths k.rev : ℚ) := by
    simpa only [hMirrorRight, FreeGroup.invRev_length] using hFinalBound k.rev
  have hChoiceRight : (if j.rev.val < Ns then choice (Ns - (j.rev.val + 1)) else false) = true := by
    simpa only [ite_eq_left j.rev.isLt, ← Fin.val_rev, Fin.rev_rev] using hJChoice
  have hJLongRight :
      78 * (((FreeGroup.mk (signedOcc ((mask.image Fin.rev).image Fin.rev) j.rev.rev).2.1)⁻¹ *
        (signedRoots ((mask.image Fin.rev).image Fin.rev) j.rev.rev)⁻¹ *
        FreeGroup.mk (signedOcc ((mask.image Fin.rev).image Fin.rev)
            j.rev.rev).2.1).toWord.length) ≤
          (FreeGroup.invRev (signedOcc ((mask.image Fin.rev).image Fin.rev) j.rev.rev).2.1).length
              := by
    rw [(hRunRight.signed.side (mask.image Fin.rev) j.rev).period_length]
    simpa only [hMirrorRight, Fin.rev_rev, FreeGroup.invRev_length] using hEligibleJ
  have hInputRight : B⁻¹.toWord = FreeGroup.invRev oldCutRight ++
      FreeGroup.invRev (inputBeforeRight) := by
    simp only [FreeGroup.toWord_inv, hInputWord, FreeGroup.invRev_append]
  have hHeldSuffixLength : (signedOcc mask j).2.2.length ≤ originalPost.length := by
    have hWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (hRun.signed.side mask j).maximal).2.1
    have hLength := congrArg List.length (hWord.symm.trans hOriginalWord)
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLength
    omega
  let marker := (List.replicate dR markRootR.toWord).flatten
  let inverseMarker := (List.replicate dR markRootR⁻¹.toWord).flatten
  let inverseHalf := (List.replicate 15 markRootR⁻¹.toWord).flatten
  let inverseGap := if dR = 15 then FreeGroup.invRev gapR else inverseHalf ++ FreeGroup.invRev gapR
  let inverseBlock := inverseMarker ++ FreeGroup.invRev gapR
  let inversePre := FreeGroup.invRev postR ++ FreeGroup.invRev gapR
  let inversePost := inverseMarker ++ FreeGroup.invRev preR
  let inversePeriod := FreeGroup.mk inverseBlock
  have hM : 1 ≤ countR := by rw [hCountR]; omega
  have hInverseMarker : FreeGroup.invRev marker = inverseMarker := by
    simp only [marker, inverseMarker, invRev_flatten_replicate, FreeGroup.toWord_inv]
  have hRotationInverse : List.IsRotated inverseBlock a⁻¹.toWord := by
    have hFirst : List.IsRotated (FreeGroup.invRev blockR) a⁻¹.toWord := by
      apply List.IsRotated.symm
      obtain ⟨k, hk⟩ := hRotationR.symm
      refine ⟨a.toWord.length - k % a.toWord.length, ?_⟩
      rw [← hk, invRev_rotate, FreeGroup.toWord_inv]
    have hSecond : List.IsRotated inverseBlock (FreeGroup.invRev blockR) := by
      rw [hBlockR, FreeGroup.invRev_append, hInverseMarker]
      exact List.isRotated_append
    exact hSecond.trans hFirst
  have hNotInverse : a⁻¹ ^ n ∉ (⋃ q ≤ r + 1, relators n q) := by
    intro hMem
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hMem
    obtain ⟨hqr, hRel⟩ := Set.mem_iUnion.mp hq
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n q := by
      by_cases hCurrent : q = r + 1
      · subst q
        exact relators_inv_of_core n (r + 1) (by omega) (by omega) hCore _ hRel
      · exact (hCore q (by omega)).rel_inv _ hRel
    rw [inv_pow, inv_inv] at hBack
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqr, hBack⟩⟩)
  have hRootInverse : markRootR⁻¹ ^ n ∈ relators n (r + 1) := by
    simpa only [inv_pow] using
      relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (markRootR ^ n) hRootR
  obtain ⟨inverseIndex, hInverseRotate⟩ := hRotationInverse.symm
  have hInverseReduced : FreeGroup.IsCyclicallyReduced inverseBlock := by
    rw [← hInverseRotate]
    exact cyclicallyReduced_rotate a⁻¹.toWord
      (hcyclic.inv_of_core hCore).cyclicallyReduced inverseIndex
  have hInversePeriodWord : inversePeriod.toWord = inverseBlock := by
    rw [FreeGroup.toWord_mk, hInverseReduced.isReduced.reduce_eq]
  have hInversePrimitive : IsPrimitive inversePeriod := by
    change IsPrimitive (FreeGroup.mk inverseBlock)
    rw [← hInverseRotate]
    exact ha.inv.rotate inverseIndex
  have hInverseCanonical : IsCyclicallyCanonical n r inversePeriod := by
    change IsCyclicallyCanonical n r (FreeGroup.mk inverseBlock)
    rw [← hInverseRotate]
    exact IsCyclicallyCanonical.rotate_of_core m n hm hn hbound r hCore
      (hcyclic.inv_of_core hCore) inverseIndex
  have hInverseAbsent : inversePeriod ^ n ∉ (⋃ q ≤ r + 1, relators n q) := by
    change (FreeGroup.mk inverseBlock) ^ n ∉ _
    rw [← hInverseRotate]
    exact rotated_pow_not_mem_relators_upto_of_previous m n hm hn hbound (r + 1)
      (by omega) hCore a⁻¹ (hcyclic.inv_of_core hCore).cyclicallyReduced hNotInverse inverseIndex
  have hInverseFoldWord : (words mask)⁻¹.toWord = inversePre ++
      (List.replicate (countR - 1) inversePeriod.toWord).flatten ++ inversePost := by
    rw [FreeGroup.toWord_inv, hWordR]
    simpa only [inversePre, inversePost, hInversePeriodWord, inverseBlock,
      hInverseMarker, hBlockR] using
      invRev_marked_power_prefix_window preR postR marker gapR countR hM
  have hInverseCrop : (List.replicate N a⁻¹.toWord).flatten =
      (FreeGroup.invRev cropAfterR ++ FreeGroup.invRev gapR) ++
        (List.replicate (countR - 1) inversePeriod.toWord).flatten ++
          (inverseMarker ++ FreeGroup.invRev cropBeforeR) := by
    have hCrop := congrArg FreeGroup.invRev hCropR
    simp only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] at hCrop
    rw [hCrop]
    simpa only [hInversePeriodWord, inverseBlock, hInverseMarker, hBlockR] using
      invRev_marked_power_prefix_window cropBeforeR cropAfterR marker gapR countR hM
  have hInversePowerWord :
      (FreeGroup.mk (List.replicate (countR - 1) inversePeriod.toWord).flatten).toWord =
        (List.replicate (countR - 1) inversePeriod.toWord).flatten := by
    rw [FreeGroup.toWord_mk,
      (hInverseCanonical.cyclicallyReduced.flatten_replicate (countR - 1)).isReduced.reduce_eq]
  exact right_owner_of_reflected_input
    hRun hm hn hbound hr hprev B mask i j oldCutRight inputBeforeRight retainedSourceHead
    retainedSourceTail retainedOutputHead retainedOutputTail retained lostRight capRight
    hCoherentSource hCoherentOutput hCoherentRightOutput hSourceTail hOutputTail hCapRight
    hSourceWholeRight hj hEligibleI a ha hcyclic hnot N hN originalPre originalPost hOriginalWord
    hinterior hOriginI rightHead F hSourceCutRight hRetainedCutRight hFNonempty markRootR hRootR
    dR hdR blockR gapR preR postR cropBeforeR cropAfterR hRotationR hBlockR countR hCountR hWordR
    hStartR hEndR hThreeRight
    hCore hRunRight hCanonicalRight hMirrorRight
    hMirrorRightFilter hNoInteriorRight hFinalBoundRight hChoiceRight hJLongRight hInputRight
    hHeldSuffixLength hInverseMarker hRotationInverse hRootInverse inverseIndex hInverseRotate
    hInverseReduced hInversePeriodWord hInversePrimitive hInverseCanonical hInverseAbsent
    hInverseFoldWord hInverseCrop hInversePowerWord

end
end ActualPrefixStop
end BurnsideX.Proof
