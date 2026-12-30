/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedOwnerInputCyclicMarker
public import LeanPool.BurnsideX.ART.Word.ReflectedPeriodicMarkerBudget

/-! # Reflected cyclic marker bounds for a right owner -/

@[expose] public section
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem reflected_three_to_four_marker_counts
    (total pre post block marker gap M low high centralLow : ℕ)
    (hTotal : total = pre + M * block + post) (hBlock : marker + gap = block)
    (hLow : low ≤ total) (hHigh : high ≤ total)
    (hGlobal : 5 ≤ ((Finset.range M).filter (fun k =>
      centralLow ≤ pre + k * block ∧ pre + k * block + marker ≤ high)).card)
    (hFew : ((Finset.range M).filter (fun k => low ≤ pre + k * block ∧ pre + k * block + marker ≤
        high)).card ≤ 4)
    (hMany : 3 ≤ ((Finset.range M).filter (fun k => low ≤ pre + k * block ∧ pre + k * block +
        marker ≤ high)).card) :
    3 ≤ ((Finset.range (M - 1)).filter (fun k =>
      total - high ≤ post + gap + k * block ∧ post + gap + k * block + marker ≤ total - low)).card ∧
    ((Finset.range (M - 1)).filter (fun k =>
      total - high ≤ post + gap + k * block ∧ post + gap + k * block + marker ≤ total - low)).card
          ≤ 4 := by
  classical
  let slots := (Finset.range M).filter (fun k => low ≤ pre + k * block ∧ pre + k * block + marker
      ≤ high)
  have hZero : 0 ∉ slots := by
    intro hMem
    have hData := (Finset.mem_filter.mp hMem).2
    simp only [Nat.zero_mul, Nat.add_zero] at hData
    have hSubset : ((Finset.range M).filter (fun k =>
        centralLow ≤ pre + k * block ∧ pre + k * block + marker ≤ high)) ⊆ slots := by
      intro k hk
      have hKeep := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hKeep.1, by constructor <;> omega⟩
    have hCard := Finset.card_le_card hSubset
    change slots.card ≤ 4 at hFew
    omega
  have hCard := reflected_periodic_marker_card_eq_erase_zero total pre post block marker gap M low
      high
    hTotal hBlock hLow hHigh
  change (slots.erase 0).card = _ at hCard
  rw [Finset.erase_eq_of_notMem hZero] at hCard
  exact ⟨hCard ▸ hMany, hCard ▸ hFew⟩

section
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

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ r → RankConstructionHypotheses m n q triangles)
    (B : FreeGroup (Fin m)) (hB : B ∈ canonicalWords n (r + 1))
    (hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C)
    (mask : Finset (Fin Ns)) (i owner j : Fin Ns)
    (hIOwner : i < owner) (hOwnerJ : owner ≤ j)
    (hNoInterior : ∀ k ∈ mask, k ≤ i ∨ j ≤ k) (hJChoice : choice j.val = true)
    (hFinalBound : ∀ k, ((signedOcc mask k).2.1.length : ℚ) ≤ ((n : ℚ) / 2 + 46) * (lengths k : ℚ))
    (hLeftLong : 78 * (signedRoots mask i).toWord.length ≤ (signedOcc mask i).2.1.length)
    (oldCutRight sourceBeforeRight inputBeforeRight retainedSourceHead retainedSourceTail
      retainedOutputHead retainedOutputTail retained lostRight capRight capLeft rightHead F : List
          (Fin m × Bool))
    (hSourceWord : C.toWord = sourceBeforeRight ++ oldCutRight)
    (hInputWord : B.toWord = inputBeforeRight ++ oldCutRight)
    (hCoherentSource : C.toWord = retainedSourceHead ++ retained ++ retainedSourceTail)
    (hCoherentRightOutput : (words (mask.filter (fun k => j ≤ k))).toWord =
      retainedSourceHead ++ retained ++ retainedOutputTail)
    (hCoherentOutput : (words mask).toWord = retainedOutputHead ++ retained ++ retainedOutputTail)
    (hSourceTail : retainedSourceTail = lostRight ++ (familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2)
    (hOutputTail : retainedOutputTail = capRight ++ (signedOcc mask j).2.1 ++ (signedOcc mask
        j).2.2)
    (hOutputHead : retainedOutputHead = (signedOcc mask i).1 ++ (signedOcc mask i).2.1 ++ capLeft)
    (hSourceCutRight : oldCutRight = rightHead ++ retainedSourceTail)
    (hRetainedCut : retained = F ++ rightHead)
    (hCapRight : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: capRight)
    (hWhole : (familyOcc ∅ owner).2.1.length + (familyOcc ∅ owner).2.2.length ≤ oldCutRight.length)
    (hFirstWhole : ∀ k : Fin Ns,
      (familyOcc ∅ k).2.1.length + (familyOcc ∅ k).2.2.length ≤ oldCutRight.length → owner ≤ k)
    (a phaseRoot : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyclic : IsCyclicallyCanonical n r a)
    (hnot : a ^ n ∉ (⋃ q ≤ r + 1, relators n q))
    (hPhaseRoot : phaseRoot ^ n ∈ relators n (r + 1))
    (outsideOriginalLeft outsideOriginalRight phaseBlock phaseH phasePre phasePost : List
        (Fin m × Bool))
    (N phaseCount : ℕ) (hN : 15 ≤ N)
    (hOriginalWord : (words mask).toWord = outsideOriginalLeft ++ (List.replicate N
        a.toWord).flatten ++ outsideOriginalRight)
    (hinterior : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (a ^ N) L u R ∧
      ∃ b J, b ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J b.toWord).flatten ∧ 78 *
          b.toWord.length ≤ u.length))
    (hOwnerEnd : outsideOriginalLeft.length + N * a.toWord.length ≤
      (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length)
    (hPhaseRotation : List.IsRotated phaseBlock a.toWord)
    (hPhaseBlock : phaseBlock = (List.replicate 15 phaseRoot.toWord).flatten ++ phaseH)
    (hPhaseCount : phaseCount = N - 1)
    (hPhaseWord : (words mask).toWord = phasePre ++ (List.replicate phaseCount phaseBlock).flatten
        ++ phasePost)
    (hPhaseStart : outsideOriginalLeft.length ≤ phasePre.length)
    (hPhaseEnd : phasePre.length + phaseCount * phaseBlock.length ≤ outsideOriginalLeft.length +
        N * a.toWord.length)
    (centralLow : ℕ)
    (hGlobal : 5 ≤ ((Finset.range phaseCount).filter (fun k =>
      centralLow ≤ phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + (List.replicate 15
          phaseRoot.toWord).flatten.length ≤
        (signedOcc mask owner).1.length)).card)
    (hSideFew : ((Finset.range phaseCount).filter (fun k =>
      (retainedOutputHead ++ F).length ≤ phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + (List.replicate 15
          phaseRoot.toWord).flatten.length ≤
        (signedOcc mask owner).1.length)).card ≤ 4)
    (hSideMany : 3 ≤ ((Finset.range phaseCount).filter (fun k =>
      (retainedOutputHead ++ F).length ≤ phasePre.length + k * phaseBlock.length ∧
      phasePre.length + k * phaseBlock.length + (List.replicate 15
          phaseRoot.toWord).flatten.length ≤
        (signedOcc mask owner).1.length)).card)
    (inputHead inputBody originalRight : List (Fin m × Bool))
    (inputRoot : FreeGroup (Fin m)) (inputCopies : ℕ)
    (hInputMax : IsMaximalRankOccurrence n (r + 1) B inputHead inputBody originalRight)
    (hInputRoot : inputRoot ^ n ∈ relators n (r + 1))
    (hInputPeriod : inputBody <+: (List.replicate inputCopies inputRoot.toWord).flatten)
    (hInputLong : 78 * inputRoot.toWord.length ≤ inputBody.length)
    (inputCap : FreeGroup (Fin m)) (hOriginalRight : originalRight = inputCap.toWord ++ oldCutRight)
    (hInputCap : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: inputCap.toWord)

namespace rank_right_actual_prepared_owner_has_cyclic_thirty_marker

private abbrev ReflectedInputMarkerConstraints : Prop :=
    let newSuffix : List (Fin m × Bool) := rightHead ++ retainedOutputTail
    let cutPrefix : List (Fin m × Bool) := retainedOutputHead ++ F
    let marker : List (Fin m × Bool) := (List.replicate 15 phaseRoot.toWord).flatten
    let inverseMarker : List (Fin m × Bool) := (List.replicate 15 phaseRoot⁻¹.toWord).flatten
    let inverseBlock : List (Fin m × Bool) := inverseMarker ++ FreeGroup.invRev phaseH
    ∀ (_ : phaseRoot⁻¹ ^ n ∈ relators n (r + 1)),
    ∀ (_ : a⁻¹ ^ n ∉ ⋃ q, ⋃ (_ : q ≤ r + 1), relators n q),
    ∀ (_ : FreeGroup.invRev marker = inverseMarker),
    ∀ (_ : inverseBlock ~r a⁻¹.toWord),
    ∀ (_ : (words mask).toWord = cutPrefix ++ newSuffix),
    ∀ (_ : C⁻¹.toWord = FreeGroup.invRev oldCutRight ++ FreeGroup.invRev sourceBeforeRight),
    ∀ (_ : (words (Finset.image Fin.rev ({k ∈ Finset.image Fin.rev mask | k ≤
      j.rev})))⁻¹.toWord =
      FreeGroup.invRev newSuffix ++ FreeGroup.invRev sourceBeforeRight),
    ∀ (_ : (words (Finset.image Fin.rev (Finset.image Fin.rev mask)))⁻¹.toWord =
      FreeGroup.invRev newSuffix ++ FreeGroup.invRev cutPrefix),
    ∀ (_ : FreeGroup.invRev oldCutRight =
      FreeGroup.invRev (familyOcc ∅ j).2.2 ++ FreeGroup.invRev (familyOcc ∅ j).2.1 ++
      FreeGroup.invRev lostRight ++
        FreeGroup.invRev rightHead),
    ∀ (_ : FreeGroup.invRev newSuffix =
      FreeGroup.invRev (signedOcc mask j).2.2 ++ FreeGroup.invRev (signedOcc mask j).2.1 ++
      FreeGroup.invRev capRight ++
        FreeGroup.invRev rightHead),
    ∀ (_ : FreeGroup.invRev (signedOcc mask i).2.2 = FreeGroup.invRev newSuffix ++
      FreeGroup.invRev (capLeft ++ F)),
    ∀ (_ : ∀ (k : Fin Ns),
      (FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) k.rev).2.2).length +
            (FreeGroup.invRev (familyOcc (Finset.image Fin.rev ∅) k.rev).2.1).length ≤
          (FreeGroup.invRev oldCutRight).length →
        k ≤ owner.rev),
    ∀ (_ : (words mask).toWord.length =
      (signedOcc mask owner).1.length + (signedOcc mask owner).2.1.length + (signedOcc mask
      owner).2.2.length),
    ∀ (_ : (words mask).toWord.length = outsideOriginalLeft.length + N * a.toWord.length +
      outsideOriginalRight.length),
    ∀ (_ : (words mask).toWord.length = phasePre.length + phaseCount * phaseBlock.length +
      phasePost.length),
    ∀ (_ : (FreeGroup.invRev (signedOcc mask owner).2.2).length ≤ (FreeGroup.invRev
      outsideOriginalRight).length),
    ∀ (_ : (words mask)⁻¹.toWord =
      FreeGroup.invRev outsideOriginalRight ++ (List.replicate N a⁻¹.toWord).flatten ++
      FreeGroup.invRev outsideOriginalLeft),
    ∃ b, b ^ n ∈ relators n (r + 1) ∧ ∃ phase, (List.replicate 30 b.toWord).flatten <:+:
      a.toWord.rotate phase

section

variable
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
    (hLeftLongRight : 78 *
        ((FreeGroup.mk (signedOcc (Finset.image Fin.rev (Finset.image Fin.rev mask))
      i.rev.rev).2.1)⁻¹ *
                (signedRoots (Finset.image Fin.rev (Finset.image Fin.rev mask)) i.rev.rev)⁻¹ *
              FreeGroup.mk (signedOcc (Finset.image Fin.rev (Finset.image Fin.rev mask))
      i.rev.rev).2.1).toWord.length ≤
      (FreeGroup.invRev (signedOcc (Finset.image Fin.rev (Finset.image Fin.rev mask))
      i.rev.rev).2.1).length)
    (hCore : ∀ q ≤ r + 1 - 1, RankCoreHypotheses m n q triangles)
    (hInputRight : B⁻¹.toWord = FreeGroup.invRev oldCutRight ++ FreeGroup.invRev
      inputBeforeRight)
    (hPhaseBlockLength : phaseBlock.length = a.toWord.length)

include hm hn hbound hr hprev B mask i owner j hIOwner hOwnerJ oldCutRight sourceBeforeRight
    inputBeforeRight retainedOutputHead retainedOutputTail lostRight capRight capLeft rightHead
    F hCapRight hWhole a phaseRoot ha hcyclic hPhaseRoot outsideOriginalLeft
    outsideOriginalRight phaseBlock phaseH phasePre phasePost N phaseCount hN hinterior
    hPhaseBlock hPhaseCount hPhaseWord hPhaseStart hPhaseEnd centralLow hGlobal hSideFew
    hSideMany inputHead inputBody originalRight inputRoot inputCopies hInputMax hInputRoot
    hInputPeriod hInputLong inputCap hOriginalRight hInputCap hRunRight hCanonicalRight
    hMirrorRight hNoInteriorRight hFinalBoundRight hChoiceRight hLeftLongRight hCore hInputRight
    hPhaseBlockLength in
private theorem cyclic_marker_of_reflected_input :
    ReflectedInputMarkerConstraints (m := m) (n := n) (r := r) (Ns := Ns) (C := C) (words :=
      words) (familyOcc := familyOcc) (signedOcc := signedOcc) mask i owner j oldCutRight
      sourceBeforeRight retainedOutputHead retainedOutputTail lostRight capRight capLeft rightHead
      F a phaseRoot outsideOriginalLeft outsideOriginalRight phaseBlock phaseH phasePre phasePost
      N phaseCount := by
  unfold ReflectedInputMarkerConstraints
  classical
  intro newSuffix cutPrefix marker inverseMarker inverseBlock hRootInverse hNotInverse
    hInverseMarker hRotateInverse hFinal hSourceInverse hLeftOnlyInverse hFinalInverse
    hOldHeldCut hNewHeldCut hInverseRightCut hFirstInverse hOwnerWordLength hOriginalLength
    hSelectedLength hOwnerOriginInverse hPowerInverse
  let inversePre : List (Fin m × Bool) := FreeGroup.invRev phasePost ++ FreeGroup.invRev
    phaseH
  let inversePost : List (Fin m × Bool) := inverseMarker ++ FreeGroup.invRev phasePre
  have hSmallInverse : ¬(∃ L' u R' : List (Fin m × Bool), L' ≠ [] ∧ R' ≠ [] ∧
      IsMaximalRankOccurrence n (r + 1) (FreeGroup.mk (List.replicate N a⁻¹.toWord).flatten) L' u
          R' ∧
      ∃ b J, b ^ n ∈ relators n (r + 1) ∧ u <+: (List.replicate J b.toWord).flatten ∧
        78 * b.toWord.length ≤ u.length) := by
    rintro ⟨L', u, R', hL, hR, hMax, b, K, hb, hPeriod, hLong⟩
    obtain ⟨hbInv, hbLength, ⟨J, hPeriodInv⟩, _⟩ := inverse_rank_fractional_period_properties
      m n hm hn hbound (r + 1) (by omega) hCore b hb u K hPeriod
    have hMaxBack := hMax.inv m n hm hn hbound (r + 1) hCore
    have hPowerGroup : (FreeGroup.mk (List.replicate N a⁻¹.toWord).flatten)⁻¹ = a ^ N := by
      rw [FreeGroup.inv_mk, invRev_flatten_replicate, FreeGroup.toWord_inv,
          FreeGroup.invRev_invRev]
      rw [← word_pow_of_cyclicallyReduced a hcyclic.cyclicallyReduced N]
      exact FreeGroup.mk_toWord
    rw [hPowerGroup] at hMaxBack
    apply hinterior
    refine ⟨FreeGroup.invRev R', FreeGroup.invRev u, FreeGroup.invRev L', ?_, ?_, hMaxBack,
      (FreeGroup.mk u)⁻¹ * b⁻¹ * FreeGroup.mk u, J, hbInv, hPeriodInv,
      by simpa only [hbLength, FreeGroup.invRev_length] using hLong⟩
    · intro hEmpty
      have hLength := congrArg List.length hEmpty
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hR (List.length_eq_zero_iff.mp hLength)
    · intro hEmpty
      have hLength := congrArg List.length hEmpty
      simp only [FreeGroup.invRev_length, List.length_nil] at hLength
      exact hL (List.length_eq_zero_iff.mp hLength)
  have hM : 1 ≤ phaseCount := by rw [hPhaseCount]; omega
  have hInverseWord : (words mask)⁻¹.toWord = inversePre ++
      (List.replicate (phaseCount - 1) inverseBlock).flatten ++ inversePost := by
    rw [FreeGroup.toWord_inv, hPhaseWord]
    simpa only [inversePre, inversePost, inverseBlock, hInverseMarker, hPhaseBlock] using
      invRev_marked_power_prefix_window phasePre phasePost marker phaseH phaseCount hM
  have hCountMultiply : N * a.toWord.length = phaseCount * phaseBlock.length + a.toWord.length :=
      by
    rw [hPhaseBlockLength, hPhaseCount]
    conv_lhs => rw [show N = (N - 1) + 1 by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have hGapLength : phaseH.length ≤ a.toWord.length := by
    have hLength := congrArg List.length hPhaseBlock
    simp only [List.length_append] at hLength
    omega
  have hPhaseStartInverse : (FreeGroup.invRev outsideOriginalRight).length ≤ inversePre.length :=
      by
    simp only [inversePre, List.length_append, FreeGroup.invRev_length]
    omega
  have hPhaseUpperInverse : inversePre.length ≤
      (FreeGroup.invRev outsideOriginalRight).length + 2 * a⁻¹.toWord.length := by
    simp only [inversePre, List.length_append, FreeGroup.invRev_length, FreeGroup.toWord_inv]
    omega
  have hSuffixLength : newSuffix.length ≤ (words mask).toWord.length := by
    have hLength := congrArg List.length hFinal
    simp only [newSuffix, cutPrefix, List.length_append] at hLength ⊢
    omega
  have hCutLength : (words mask).toWord.length - newSuffix.length = cutPrefix.length := by
    have hLength := congrArg List.length hFinal
    simp only [newSuffix, cutPrefix, List.length_append] at hLength ⊢
    omega
  have hBlockCut : (List.replicate 15 phaseRoot.toWord).flatten.length + phaseH.length =
      phaseBlock.length := by
    simpa only [List.length_append] using congrArg List.length hPhaseBlock.symm
  obtain ⟨hManyInverse, hFewInverse⟩ := reflected_three_to_four_marker_counts
    (words mask).toWord.length phasePre.length phasePost.length phaseBlock.length
    (List.replicate 15 phaseRoot.toWord).flatten.length phaseH.length phaseCount
    ((words mask).toWord.length - newSuffix.length) (signedOcc mask owner).1.length centralLow
    (by simpa only [Nat.add_assoc] using hSelectedLength) hBlockCut (Nat.sub_le _ _) (by omega)
        hGlobal
    (by rw [hCutLength]; exact hSideFew) (by rw [hCutLength]; exact hSideMany)
  have hOwnerSuffix : (words mask).toWord.length - (signedOcc mask owner).1.length =
      (signedOcc mask owner).2.2.length + (signedOcc mask owner).2.1.length := by omega
  have hCancel : (words mask).toWord.length - ((words mask).toWord.length - newSuffix.length) =
      newSuffix.length := by omega
  rw [hOwnerSuffix, hCancel] at hManyInverse hFewInverse
  obtain ⟨hInputInverseRoot, hInputRootLength, ⟨alignedCopies, hInputInversePeriod⟩, _⟩ :=
    inverse_rank_fractional_period_properties m n hm hn hbound (r + 1) (by omega) hCore
      inputRoot hInputRoot inputBody inputCopies hInputPeriod
  let alignedRoot := (FreeGroup.mk inputBody)⁻¹ * inputRoot⁻¹ * FreeGroup.mk inputBody
  have hInputInverseMax : IsMaximalRankOccurrence n (r + 1) B⁻¹
      (FreeGroup.invRev oldCutRight ++ inputCap⁻¹.toWord) (FreeGroup.invRev inputBody)
          (FreeGroup.invRev inputHead) := by
    simpa only [hOriginalRight, FreeGroup.invRev_append, ← FreeGroup.toWord_inv] using
      hInputMax.inv m n hm hn hbound (r + 1) hCore
  have hInputInverseWord : B⁻¹.toWord = FreeGroup.invRev oldCutRight ++ inputCap⁻¹.toWord ++
      FreeGroup.invRev inputBody ++ FreeGroup.invRev inputHead := by
    simpa only [List.append_assoc] using
      ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp hInputInverseMax).2.1
  have hInputInverseLong : 78 * alignedRoot.toWord.length ≤ (FreeGroup.invRev inputBody).length
      := by
    simpa only [alignedRoot, hInputRootLength, FreeGroup.invRev_length] using hInputLong
  have hInputInverseCap : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 15 b.toWord).flatten <:+: inputCap⁻¹.toWord := by
    intro b hb hSub
    have hbInv : b⁻¹ ^ n ∈ relators n (r + 1) := by
      simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (b ^
          n) hb
    apply hInputCap b⁻¹ hbInv
    simpa only [FreeGroup.toWord_inv, invRev_flatten_replicate, FreeGroup.invRev_invRev] using
        invRev_isInfix hSub
  have hInverseMarkerLength : (List.replicate 15 phaseRoot⁻¹.toWord).flatten.length =
      (List.replicate 15 phaseRoot.toWord).flatten.length := by
    simp only [PowerRemainder.length_flatten_replicate, FreeGroup.toWord_inv,
        FreeGroup.invRev_length]
  have hInverseBlockLength : inverseBlock.length = phaseBlock.length := by
    simpa only [inverseBlock, inverseMarker, List.length_append, hInverseMarkerLength,
        FreeGroup.invRev_length] using
      congrArg List.length hPhaseBlock.symm
  have hInversePreLength : inversePre.length = phasePost.length + phaseH.length := by
    simp only [inversePre, List.length_append, FreeGroup.invRev_length]
  obtain ⟨traceRoot, hTraceRoot, phase, hCyclicMarker⟩ :=
    rank_actual_prepared_owner_has_cyclic_thirty_marker (hRun := hRunRight)
      hm hn hbound hr hprev B⁻¹ hCanonicalRight (mask.image Fin.rev) j.rev owner.rev i.rev
      hChoiceRight (Fin.rev_le_rev.mpr hOwnerJ) (Fin.rev_lt_rev.mpr hIOwner) hNoInteriorRight
      (FreeGroup.invRev oldCutRight) (FreeGroup.invRev newSuffix) (FreeGroup.invRev
          sourceBeforeRight)
      (FreeGroup.invRev inputBeforeRight) (FreeGroup.invRev cutPrefix)
      (FreeGroup.invRev lostRight) (FreeGroup.invRev capRight) (FreeGroup.invRev rightHead)
      (FreeGroup.invRev (capLeft ++ F))
      (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length, Nat.add_comm]
          using hWhole)
      hSourceInverse hInputRight hLeftOnlyInverse hFinalInverse
      (by simpa only [Finset.image_empty, Fin.rev_rev] using hOldHeldCut)
      (by simpa only [hMirrorRight, Fin.rev_rev] using hNewHeldCut)
      (by simpa only [hMirrorRight, Fin.rev_rev] using hInverseRightCut)
      hFirstInverse hFinalBoundRight hLeftLongRight a⁻¹ phaseRoot⁻¹ ha.inv
      (hcyclic.inv_of_core hCore) hNotInverse hRootInverse
      (by intro hSub
          apply hCapRight phaseRoot hPhaseRoot
          simpa only [FreeGroup.toWord_inv, invRev_flatten_replicate, FreeGroup.invRev_invRev]
              using invRev_isInfix hSub)
      (FreeGroup.invRev outsideOriginalRight) (FreeGroup.invRev outsideOriginalLeft) N hN
      (by simpa only [hMirrorRight] using hPowerInverse) hSmallInverse
      (by simpa only [hMirrorRight, Fin.rev_rev] using hOwnerOriginInverse)
      inverseBlock (FreeGroup.invRev phaseH) inversePre inversePost (phaseCount -
          1) hRotateInverse rfl
      (by simpa only [hMirrorRight] using hInverseWord) (by rw [hPhaseCount]; omega)
      hPhaseStartInverse hPhaseUpperInverse
      (by simpa only [hMirrorRight, Fin.rev_rev, inverseBlock, inverseMarker, inversePre,
          List.length_append, FreeGroup.invRev_length, PowerRemainder.length_flatten_replicate,
          FreeGroup.toWord_inv, hPhaseBlock, hPhaseBlockLength, Nat.add_assoc] using hFewInverse)
      (by simpa only [hMirrorRight, Fin.rev_rev, inverseBlock, inverseMarker, inversePre,
          List.length_append, FreeGroup.invRev_length, PowerRemainder.length_flatten_replicate,
          FreeGroup.toWord_inv, hPhaseBlock, hPhaseBlockLength, Nat.add_assoc] using hManyInverse)
      inputCap⁻¹.toWord (FreeGroup.invRev inputBody) (FreeGroup.invRev inputHead)
      alignedRoot alignedCopies (by simpa only [FreeGroup.toWord_inv] using hInputInverseWord)
      hInputInverseCap (by simpa only [FreeGroup.toWord_inv] using hInputInverseMax)
          hInputInverseRoot
      hInputInversePeriod hInputInverseLong
  obtain ⟨hRootBack, phaseBack, hMarkerBack⟩ := cyclic_thirty_current_marker_of_inverse
    (by omega) (by omega) hCore a traceRoot hTraceRoot phase hCyclicMarker
  exact ⟨traceRoot⁻¹, hRootBack, phaseBack, hMarkerBack⟩

end

end rank_right_actual_prepared_owner_has_cyclic_thirty_marker

open rank_right_actual_prepared_owner_has_cyclic_thirty_marker

include hRun hm hn hbound hr hprev B hB hSourceSmall mask i owner j hIOwner hOwnerJ hNoInterior
    hJChoice hFinalBound hLeftLong oldCutRight sourceBeforeRight inputBeforeRight
    retainedSourceHead retainedSourceTail retainedOutputHead retainedOutputTail retained
    lostRight capRight capLeft rightHead F hSourceWord hInputWord hCoherentSource
    hCoherentRightOutput hCoherentOutput hSourceTail hOutputTail hOutputHead hSourceCutRight
    hRetainedCut hCapRight hWhole hFirstWhole a phaseRoot ha hcyclic hnot hPhaseRoot
    outsideOriginalLeft outsideOriginalRight phaseBlock phaseH phasePre phasePost N phaseCount
    hN hOriginalWord hinterior hOwnerEnd hPhaseRotation hPhaseBlock hPhaseCount hPhaseWord
    hPhaseStart hPhaseEnd centralLow hGlobal hSideFew hSideMany inputHead inputBody
    originalRight inputRoot inputCopies hInputMax hInputRoot hInputPeriod hInputLong inputCap
    hOriginalRight hInputCap in
/-- The right-hand actual source-owner/input case, using the same run reflected
at its actual suffix cut. Partial input periods retain their aligned inverse root. -/
theorem rank_right_actual_prepared_owner_has_cyclic_thirty_marker :
    ∃ b : FreeGroup (Fin m), b ^ n ∈ relators n (r + 1) ∧
      ∃ phase : ℕ, (List.replicate 30 b.toWord).flatten <:+: a.toWord.rotate phase := by
  classical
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
  have hLeftLongRight :
      78 * (((FreeGroup.mk (signedOcc ((mask.image Fin.rev).image Fin.rev) i.rev.rev).2.1)⁻¹ *
        (signedRoots ((mask.image Fin.rev).image Fin.rev) i.rev.rev)⁻¹ *
        FreeGroup.mk (signedOcc ((mask.image Fin.rev).image Fin.rev)
            i.rev.rev).2.1).toWord.length) ≤
          (FreeGroup.invRev (signedOcc ((mask.image Fin.rev).image Fin.rev) i.rev.rev).2.1).length
              := by
    have hLength := (hRunRight.signed.side (mask.image Fin.rev) i.rev).period_length
    rw [(hRun.signed.side mask i).period_length] at hLeftLong
    rw [hLength]
    simpa only [hMirrorRight, Fin.rev_rev, FreeGroup.invRev_length] using hLeftLong
  have hCore : ∀ q, q ≤ (r + 1) - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q (by omega)).toRankCoreHypotheses
  have hInputRight : B⁻¹.toWord = FreeGroup.invRev oldCutRight ++ FreeGroup.invRev
      inputBeforeRight := by
    simp only [FreeGroup.toWord_inv, hInputWord, FreeGroup.invRev_append]
  have hPhaseBlockLength : phaseBlock.length = a.toWord.length := hPhaseRotation.perm.length_eq
  let newSuffix := rightHead ++ retainedOutputTail
  let cutPrefix := retainedOutputHead ++ F
  let marker := (List.replicate 15 phaseRoot.toWord).flatten
  let inverseMarker := (List.replicate 15 phaseRoot⁻¹.toWord).flatten
  let inverseBlock := inverseMarker ++ FreeGroup.invRev phaseH
  let inversePre := FreeGroup.invRev phasePost ++ FreeGroup.invRev phaseH
  let inversePost := inverseMarker ++ FreeGroup.invRev phasePre
  have hRootInverse : phaseRoot⁻¹ ^ n ∈ relators n (r + 1) := by
    simpa only [inv_pow] using
      relators_inv_of_core n (r + 1) (by omega) (by omega) hCore (phaseRoot ^ n) hPhaseRoot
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
  have hInverseMarker : FreeGroup.invRev marker = inverseMarker := by
    simp only [marker, inverseMarker, invRev_flatten_replicate, FreeGroup.toWord_inv]
  have hRotateInverse : List.IsRotated inverseBlock a⁻¹.toWord := by
    have hFirst : List.IsRotated (FreeGroup.invRev phaseBlock) a⁻¹.toWord := by
      apply List.IsRotated.symm
      obtain ⟨k, hk⟩ := hPhaseRotation.symm
      refine ⟨a.toWord.length - k % a.toWord.length, ?_⟩
      rw [← hk, invRev_rotate, FreeGroup.toWord_inv]
    have hSecond : List.IsRotated inverseBlock (FreeGroup.invRev phaseBlock) := by
      rw [hPhaseBlock, FreeGroup.invRev_append, hInverseMarker]
      exact List.isRotated_append
    exact hSecond.trans hFirst
  have hFinal : (words mask).toWord = cutPrefix ++ newSuffix := by
    simpa only [cutPrefix, newSuffix, hRetainedCut, List.append_assoc] using hCoherentOutput
  have hSourceBefore : retainedSourceHead ++ F = sourceBeforeRight := by
    apply List.append_cancel_right (bs := oldCutRight)
    simpa only [hSourceCutRight, hRetainedCut, List.append_assoc] using hCoherentSource.symm.trans
        hSourceWord
  have hRightOnly : (words (mask.filter (fun k => j ≤ k))).toWord = sourceBeforeRight ++
      newSuffix := by
    calc
      (words (mask.filter (fun k => j ≤ k))).toWord = (retainedSourceHead ++ F) ++ newSuffix := by
        simpa only [hRetainedCut, newSuffix, List.append_assoc] using hCoherentRightOutput
      _ = sourceBeforeRight ++ newSuffix := by rw [hSourceBefore]
  have hSourceInverse : C⁻¹.toWord = FreeGroup.invRev oldCutRight ++ FreeGroup.invRev
      sourceBeforeRight := by
    simp only [FreeGroup.toWord_inv, hSourceWord, FreeGroup.invRev_append]
  have hLeftOnlyInverse : (words
      (((mask.image Fin.rev).filter (fun k => k ≤ j.rev)).image Fin.rev))⁻¹.toWord =
      FreeGroup.invRev newSuffix ++ FreeGroup.invRev sourceBeforeRight := by
    simp only [hMirrorRightFilter, FreeGroup.toWord_inv, hRightOnly, FreeGroup.invRev_append]
  have hFinalInverse : (words ((mask.image Fin.rev).image Fin.rev))⁻¹.toWord =
      FreeGroup.invRev newSuffix ++ FreeGroup.invRev cutPrefix := by
    simp only [hMirrorRight, FreeGroup.toWord_inv, hFinal, FreeGroup.invRev_append]
  have hOldHeldCut : FreeGroup.invRev oldCutRight =
      FreeGroup.invRev (familyOcc ∅ j).2.2 ++ FreeGroup.invRev (familyOcc ∅ j).2.1 ++
        FreeGroup.invRev lostRight ++ FreeGroup.invRev rightHead := by
    simp only [hSourceCutRight, hSourceTail, FreeGroup.invRev_append, List.append_assoc]
  have hNewHeldCut : FreeGroup.invRev newSuffix =
      FreeGroup.invRev (signedOcc mask j).2.2 ++ FreeGroup.invRev (signedOcc mask j).2.1 ++
        FreeGroup.invRev capRight ++ FreeGroup.invRev rightHead := by
    simp only [newSuffix, hOutputTail, FreeGroup.invRev_append, List.append_assoc]
  have hWordI := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side mask i).maximal).2.1
  have hActualRight : (signedOcc mask i).2.2 = (capLeft ++ F) ++ newSuffix := by
    apply List.append_cancel_left (as := (signedOcc mask i).1 ++ (signedOcc mask i).2.1)
    simpa only [hFinal, cutPrefix, hOutputHead, List.append_assoc] using hWordI.symm
  have hInverseRightCut : FreeGroup.invRev (signedOcc mask i).2.2 =
      FreeGroup.invRev newSuffix ++ FreeGroup.invRev (capLeft ++ F) := by
    rw [hActualRight, FreeGroup.invRev_append]
  have hFirstInverse (k : Fin Ns)
      (hk : (FreeGroup.invRev (familyOcc ((∅ : Finset (Fin Ns)).image Fin.rev) k.rev).2.2).length +
        (FreeGroup.invRev (familyOcc ((∅ : Finset (Fin Ns)).image Fin.rev) k.rev).2.1).length ≤
          (FreeGroup.invRev oldCutRight).length) : k ≤ owner.rev := by
    apply Fin.rev_le_rev.mp
    simpa only [Fin.rev_rev] using hFirstWhole k.rev (by
      simpa only [Finset.image_empty, FreeGroup.invRev_length, Nat.add_comm] using hk)
  have hOwnerWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
    (hRun.signed.side mask owner).maximal).2.1
  have hOwnerWordLength := congrArg List.length hOwnerWord
  have hOriginalLength := congrArg List.length hOriginalWord
  have hSelectedLength := congrArg List.length hPhaseWord
  simp only [List.length_append,
    PowerRemainder.length_flatten_replicate] at hOwnerWordLength hOriginalLength hSelectedLength
  have hOwnerOriginInverse : (FreeGroup.invRev (signedOcc mask owner).2.2).length ≤
      (FreeGroup.invRev outsideOriginalRight).length := by
    simp only [FreeGroup.invRev_length]
    omega
  have hPowerInverse : (words mask)⁻¹.toWord = FreeGroup.invRev outsideOriginalRight ++
      (List.replicate N a⁻¹.toWord).flatten ++ FreeGroup.invRev outsideOriginalLeft := by
    simp only [FreeGroup.toWord_inv, hOriginalWord, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  exact cyclic_marker_of_reflected_input
    hm hn hbound hr hprev B mask i owner j hIOwner hOwnerJ oldCutRight sourceBeforeRight
    inputBeforeRight retainedOutputHead retainedOutputTail lostRight capRight capLeft
    rightHead F hCapRight hWhole a phaseRoot ha hcyclic hPhaseRoot outsideOriginalLeft
    outsideOriginalRight phaseBlock phaseH phasePre phasePost N phaseCount hN hinterior
    hPhaseBlock hPhaseCount hPhaseWord hPhaseStart hPhaseEnd centralLow hGlobal hSideFew
    hSideMany inputHead inputBody originalRight inputRoot inputCopies hInputMax hInputRoot
    hInputPeriod hInputLong inputCap hOriginalRight hInputCap hRunRight hCanonicalRight hMirrorRight
    hNoInteriorRight hFinalBoundRight hChoiceRight hLeftLongRight hCore hInputRight
    hPhaseBlockLength hRootInverse hNotInverse hInverseMarker hRotateInverse hFinal
    hSourceInverse hLeftOnlyInverse hFinalInverse hOldHeldCut hNewHeldCut hInverseRightCut
    hFirstInverse hOwnerWordLength hOriginalLength hSelectedLength hOwnerOriginInverse
    hPowerInverse

end
end
end BurnsideX.Proof
