/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryNoInteriorPeriodicCanonicalEndMarkedRows

/-! # The actual two-run end cube when there are no interior original labels

Both sources are supplied actual runs. Complete prefix matching constructs
one common initial end group, its literal signed cube and actual decisions.
Current-marker geometry handles ranks at least three; the checked rank-two
nonconstant-gap cube handles the exceptional rank without a new marker.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (N M : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N))
    (otherLengths : Fin M → ℕ)
    (otherCores : Fin M → List (Fin m × Bool)) (otherCoreRoots : Fin M → FreeGroup (Fin m))
    (otherWords : Finset (Fin M) → FreeGroup (Fin m))
    (otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m))
    (otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool))
    (otherSideCores : Fin M → Bool → List (Fin m × Bool))
    (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m))
    (otherCost : Fin M → Bool → Bool → Bool → ℚ)
    (otherInteracts : Fin M → Fin M → Prop)
    (otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop)
    (otherMinimum : Fin M → Bool → Bool × Bool)
    (otherCorners : Fin M → Bool → Finset (Fin M))
    (choice otherChoice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n r N A lengths cores coreRoots words familyOcc familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n r M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)
    (hA : A ∈ canonicalWords n (r - 1))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ q ≤ r, relators n q))
    (P Q otherQ : List (Fin m × Bool)) (Npow Mpow : ℕ)
    (hNpow : 15 ≤ Npow) (hMpow : 15 ≤ Mpow)
    (hAword : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (hBword : B.toWord = P ++ (List.replicate Mpow a.toWord).flatten ++ otherQ)
    (hNoInterior : ∀ i : Fin N, ¬(P.length < (familyOcc ∅ i).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + Npow * a.toWord.length))
    (hOtherNoInterior : ∀ i : Fin M, ¬(P.length < (otherFamilyOcc ∅ i).1.length ∧
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + Mpow *
          a.toWord.length))

namespace exists_rank_no_interior_matching_left_end_cube

private abbrev LockedEndIntervalConstraints : Prop :=
    let initial : List (Fin m × Bool) := P ++ (List.replicate 4 a.toWord).flatten
    ∀ (_ : initial.length = P.length + 4 * a.toWord.length),
    ∀ (K : ℕ),
    ∀ (hKN : K ≤ N),
    ∀ (_ : ∀ (i : Fin K), (familyOcc ∅ (Fin.castLE hKN i)).1.length + (familyOcc ∅ (Fin.castLE
      hKN i)).2.1.length ≤ initial.length),
    ∀ (_ : ∀ (i : Fin N), (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
      initial.length ↔ (↑i : ℕ) < K),
    ∀ (_ : ∀ (i : Fin N), (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2
      * a.toWord.length ↔ (↑i : ℕ) < K),
    let common : List (Fin m × Bool) := P ++ (List.replicate 15 a.toWord).flatten
    ∀ (_ : common.length = P.length + 15 * a.toWord.length),
    ∀ (_ : ∀ (i : Fin K),
      ∃ j : Fin M,
        (↑j : ℕ) = (↑i : ℕ) ∧
          (otherFamilyOcc ∅ j).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
            (otherFamilyOcc ∅ j).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 ∧
              otherFamilyRoots ∅ j = familyRoots ∅ (Fin.castLE hKN i)),
    ∀ (hKM : K ≤ M),
    ∀ (_ : ∀ (i : Fin K),
      (otherFamilyOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
        (otherFamilyOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 ∧
          otherFamilyRoots ∅ (Fin.castLE hKM i) = familyRoots ∅ (Fin.castLE hKN i)),
    ∀ (_ : ∀ (i : Fin M),
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
      a.toWord.length ↔ (↑i : ℕ) < K),
    ∀ (_ : ∀ (i k : Fin N),
      (↑i : ℕ) < K →
        K ≤ (↑k : ℕ) →
          (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2 *
      a.toWord.length ∧
            P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ k).1.length),
    ∀ (_ : ∀ (i k : Fin M),
      (↑i : ℕ) < K →
        K ≤ (↑k : ℕ) →
          (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
      a.toWord.length ∧
            P.length + (Mpow - 2) * a.toWord.length < (otherFamilyOcc ∅ k).1.length),
    ∀ (_ : ∀ (i : Fin K),
      (signedOcc ∅ (Fin.castLE hKN i)).1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).1 ∧
        (signedOcc ∅ (Fin.castLE hKN i)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).2.1 ∧
          signedRoots ∅ (Fin.castLE hKN i) = otherSignedRoots ∅ (Fin.castLE hKM i)),
    ∀ (_ : 3 ≤ r → ∃ c, c ^ n ∈ relators n r ∧ IsCyclicPowerSubword c a),
    ∃ K,
      ∃ (hKN : K ≤ N) (hKM : K ≤ M),
        (∀ (i : Fin N),
            (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2 *
      a.toWord.length ↔ (↑i : ℕ) < K) ∧
          (∀ (i : Fin M),
              (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
      a.toWord.length ↔
                (↑i : ℕ) < K) ∧
            (∀ (T : Finset (Fin K)) (i : Fin K),
                (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).1 =
                    (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)).1 ∧
                  (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).2.1 =
                      (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM
      i)).2.1 ∧
                    signedRoots (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i) =
                      otherSignedRoots (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)) ∧
              ∀ (j : Fin K), choice (↑j : ℕ) = otherChoice (↑j : ℕ)

include m n hm hn hbound r hr triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun
    hOtherRun hA a ha hnot P Q otherQ Npow Mpow hNpow hMpow hAword hBword in
private theorem left_end_cube_of_locked_intervals
    (hCore : ∀ q ≤ r - 1, RankCoreHypotheses m n q triangles) (_ : 0 < a.toWord.length)
    (_ : a ^ n ∉ ⋃ q, ⋃ (_ : q ≤ r - 1), relators n q)
    (hCan : IsCyclicallyCanonical n (r - 1) a) :
    LockedEndIntervalConstraints m n r N M familyOcc familyRoots signedOcc signedRoots
      otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots choice otherChoice a P Npow
      Mpow := by
  unfold LockedEndIntervalConstraints
  classical
  intro initial hInitialLength K hKN hAllEnds hCut hLeftIff common hCommonLength hMatch hKM
    hInitial hOtherLeftIff hOldAcross hNewAcross hInitialSigned hCurrentMarker
  have hClosedOld (i k : Fin N) (hik : i ⋖ k) (hi : i.val < K) (hk : K ≤ k.val) : ¬interacts i
      k := by
    obtain ⟨hLeft, hRight⟩ := hOldAcross i k hi hk
    by_cases hTwo : r = 2
    · exact rank_two_no_essential_interaction_across_foreign_periodic_gap hRun.family hRun.signed
        hm hn hbound hTwo hprev a ha hnot P Q Npow hNpow hAword
        rankCertificationSequence interacts allowedLeft allowedRight hRun.policy i k hik.lt hLeft
            hRight
    · obtain ⟨c, hc, hMarker⟩ := hCurrentMarker (by omega)
      exact rank_no_essential_interaction_across_foreign_periodic_gap hRun.family hRun.signed
        hm hn hbound hr hCore a c ha hCan hnot hc hMarker P Q Npow hNpow hAword
        rankCertificationSequence interacts allowedLeft allowedRight hRun.policy i k hik.lt hLeft
            hRight
  have hClosedNew (i k : Fin M) (hik : i ⋖ k) (hi : i.val < K) (hk : K ≤ k.val) : ¬otherInteracts
      i k := by
    obtain ⟨hLeft, hRight⟩ := hNewAcross i k hi hk
    by_cases hTwo : r = 2
    · exact rank_two_no_essential_interaction_across_foreign_periodic_gap hOtherRun.family
        hOtherRun.signed
        hm hn hbound hTwo hprev a ha hnot P otherQ Mpow hMpow hBword
        rankCertificationSequence otherInteracts otherAllowedLeft otherAllowedRight
            hOtherRun.policy i k hik.lt hLeft hRight
    · obtain ⟨c, hc, hMarker⟩ := hCurrentMarker (by omega)
      exact rank_no_essential_interaction_across_foreign_periodic_gap hOtherRun.family
          hOtherRun.signed
        hm hn hbound hr hCore a c ha hCan hnot hc hMarker P otherQ Mpow hMpow hBword
        rankCertificationSequence otherInteracts otherAllowedLeft otherAllowedRight
            hOtherRun.policy i k hik.lt hLeft hRight
  have hCube : ∀ T : Finset (Fin K), ∀ i : Fin K,
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN i)).1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)).1 ∧
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN i)).2.1 =
          (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)).2.1 ∧
      signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN i) =
          otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM i) := by
    by_cases hTwo : r = 2
    · subst r
      by_cases hK : K = 0
      · subst K
        intro T i
        exact Fin.elim0 i
      · obtain ⟨K₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
        let oldTail₄ := (List.replicate (Npow - 4) a.toWord).flatten ++ Q
        let newTail₄ := (List.replicate (Mpow - 4) a.toWord).flatten ++ otherQ
        have hOldCut : A.toWord = initial ++ oldTail₄ := by
          rw [hAword]
          simp only [initial, oldTail₄, List.append_assoc]
          rw [← List.append_assoc (List.replicate 4 a.toWord).flatten,
            ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : 4 ≤ Npow)]
        have hNewCut : B.toWord = initial ++ newTail₄ := by
          rw [hBword]
          simp only [initial, newTail₄, List.append_assoc]
          rw [← List.append_assoc (List.replicate 4 a.toWord).flatten,
            ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : 4 ≤ Mpow)]
        let last := Fin.castLE hKN (Fin.last K₀)
        have hLastLeft := (hLeftIff last).mpr (Fin.last K₀).isLt
        obtain ⟨otherLast, gap, hLastValue, hCommonCut, hSourceTail, hTargetMark, _hRoot,
            _hLength⟩ :=
          rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound
              hCore
            initial oldTail₄ newTail₄ hOldCut hNewCut last (by omega)
        have hOtherLast : otherLast = Fin.castLE hKM (Fin.last K₀) := Fin.ext hLastValue
        rw [hOtherLast] at hTargetMark
        have hGap : ¬∃ letter : Fin m × Bool, gap = List.replicate gap.length letter := by
          rintro ⟨letter, hConstant⟩
          have hInitialFactor : initial = (P ++ (List.replicate 2 a.toWord).flatten) ++ a.toWord
              ++ a.toWord := by
            simp only [initial, List.replicate_succ, List.replicate_zero, List.flatten_cons,
              List.flatten_nil, List.append_nil, List.append_assoc]
          have hGapWord : initial =
              ((familyOcc ∅ last).1 ++ (familyOcc ∅ last).2.1) ++ gap ++ [] := by
            simpa only [List.append_nil, List.append_assoc] using hCommonCut
          have hGapLength := congrArg List.length hCommonCut
          simp only [List.length_append] at hGapLength
          have hPeriodInGap : a.toWord <:+: gap :=
            isInfix_of_literal_interval_containment initial
              (P ++ (List.replicate 2 a.toWord).flatten) a.toWord a.toWord
              ((familyOcc ∅ last).1 ++ (familyOcc ∅ last).2.1) gap [] hInitialFactor hGapWord
              (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
              (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
          have hShort := constant_run_overlap_lt_period a.toWord a.toWord 1 gap.length letter
            (primitive_word_not_constant_of_pow_absent n 2 (by omega) a ha hnot)
            (by
              simpa only [List.replicate_one, List.flatten_singleton] using List.infix_refl
                  a.toWord)
            (by rw [← hConstant]; exact hPeriodInGap)
          omega
        have hRaw := rank_two_signed_complete_prefix_cubes hRun.signed hOtherRun.signed
          (by
            intro T i hi
            exact (hRun.family.stage T).upper_le_n_sub_fortysix
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)) hm hn hbound
          hprev hKN hKM hInitialSigned gap oldTail₄ newTail₄ hGap
          (by simpa only [last, ((hRun.signed.side ∅ last).unprocessed (by simp)).1] using
              hSourceTail)
          (by rw [((hOtherRun.signed.side ∅ (Fin.castLE hKM (Fin.last K₀))).unprocessed
              (by simp)).1, hTargetMark])
        intro T i
        exact (hRaw T).choose_spec.2.2 i
    · obtain ⟨c, hc, hMarker⟩ := hCurrentMarker (by omega)
      let block := a.toWord ++ a.toWord
      let marker := (List.replicate 15 c.toWord).flatten
      obtain ⟨phase, rest, hSplit'⟩ := hMarker.power_isInfix_double
      have hSplit : block = phase ++ marker ++ rest := hSplit'.symm
      let markerInitial := P ++ (List.replicate 1 block).flatten ++ phase
      let between := rest ++ block ++ phase
      let ending := (List.replicate (Npow - 14) a.toWord).flatten ++ Q
      let otherEnding := (List.replicate (Mpow - 14) a.toWord).flatten ++ otherQ
      let markerTail := rest ++ (List.replicate 3 block).flatten ++ ending
      let otherMarkerTail := rest ++ (List.replicate 3 block).flatten ++ otherEnding
      have hBlocks : (List.replicate 7 block).flatten = (List.replicate 14 a.toWord).flatten := by
        simp only [block, List.replicate_succ, List.replicate_zero, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc]
      have hWholeOld : A.toWord = P ++ (List.replicate 7 block).flatten ++ ending := by
        rw [hAword, hBlocks]
        simp only [ending, List.append_assoc]
        rw [← List.append_assoc (List.replicate 14 a.toWord).flatten,
          ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : 14 ≤ Npow)]
      have hWholeNew : B.toWord = P ++ (List.replicate 7 block).flatten ++ otherEnding := by
        rw [hBword, hBlocks]
        simp only [otherEnding, List.append_assoc]
        rw [← List.append_assoc (List.replicate 14 a.toWord).flatten,
          ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : 14 ≤ Mpow)]
      have hOldMarkers : A.toWord = markerInitial ++ marker ++ between ++ marker ++ markerTail :=
        hWholeOld.trans (separated_marker_cuts_at_offset block phase marker rest P ending 1 3
            hSplit).1
      have hNewMarkers : B.toWord = markerInitial ++ marker ++ between ++ marker ++
          otherMarkerTail :=
        hWholeNew.trans (separated_marker_cuts_at_offset block phase marker rest P otherEnding 1 3
            hSplit).1
      have hSpan := separated_marker_span_in_three_copies block phase marker rest hSplit
      have hSpanOriginal : between ++ marker <:+: (List.replicate 6 a.toWord).flatten := by
        simpa only [between, block, List.replicate_succ, List.replicate_zero, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.append_assoc] using hSpan.1
      have hBlockLength : block.length = 2 * a.toWord.length := by
        simp only [block, List.length_append]
        omega
      have hSpanLong : 2 * a.toWord.length ≤ (between ++ marker).length := by
        have hLength : (between ++ marker).length = 2 * block.length := hSpan.2
        omega
      have hMarkerInitial : P.length + 2 * a.toWord.length ≤ markerInitial.length := by
        simp only [markerInitial, List.length_append, PowerRemainder.length_flatten_replicate]
        omega
      obtain ⟨_hKM, hRaw⟩ := rank_signed_prefix_cubes_eq_of_original_separated_marker_geometry
        hRun.family hOtherRun.family hRun.signed hOtherRun.signed hm hn hbound hr hCore
        c c a hc hc ha hCan hnot markerInitial between markerTail otherMarkerTail 6
        hOldMarkers hNewMarkers hSpanOriginal hSpanLong K hKN
        (by intro i; exact ((hLeftIff _).mpr i.isLt).le.trans hMarkerInitial)
      intro T i
      exact (hRaw T).choose_spec.2.2 i
  have hChoices := rank_winner_choices_eq_of_matching_closed_prefix
    m n hm hn hbound r hr triangles hprev A B N M
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
    otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
        otherSideCoreRoots
    otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice
        otherChoice
    hRun hOtherRun hKN hKM hCube hClosedOld hClosedNew
  exact ⟨K, hKN, hKM, hLeftIff, hOtherLeftIff, hCube, hChoices⟩

end exists_rank_no_interior_matching_left_end_cube

open exists_rank_no_interior_matching_left_end_cube

include m n hm hn hbound r hr triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners
    otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
    otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
    otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners choice otherChoice hRun
    hOtherRun hA a ha hnot P Q otherQ Npow Mpow hNpow hMpow hAword hBword hNoInterior
    hOtherNoInterior in
theorem exists_rank_no_interior_matching_left_end_cube :
    ∃ (K : ℕ) (hKN : K ≤ N) (hKM : K ≤ M),
      (∀ i : Fin N, (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
        P.length + 2 * a.toWord.length ↔ i.val < K) ∧
      (∀ i : Fin M, (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length <
        P.length + 2 * a.toWord.length ↔ i.val < K) ∧
      (∀ T : Finset (Fin K), ∀ i : Fin K,
        (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN i)).1 =
            (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)).1 ∧
        (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN i)).2.1 =
            (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)).2.1 ∧
        signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN i) =
            otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM i)) ∧
      ∀ j : Fin K, choice j.val = otherChoice j.val := by
  classical
  have hCore : ∀ q, q ≤ r - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q hq).toRankCoreHypotheses
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hnotOld : a ^ n ∉ (⋃ q ≤ r - 1, relators n q) := by
    rintro hOld
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨hqr, haq⟩ := Set.mem_iUnion.mp hq
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨by omega, haq⟩⟩)
  have hCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans ⟨P, Q, hAword.symm⟩⟩
  have hGroups (i : Fin N) :
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2 * a.toWord.length ∨
        P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ i).1.length := by
    obtain ⟨hMax, hRel, _hPeriod, ⟨Kpow, hFraction⟩, _hLong, _hMeasure⟩ := hRun.original_mark i
    exact rank_fractional_boundary_placement_of_no_strict_interior hm hn hbound hr hCore
      a (familyRoots ∅ i) A ha hCan hnot hRel P Q
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 Npow Kpow hNpow
      hAword hMax hFraction (hNoInterior i)
  have hOtherGroups (i : Fin M) :
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
          a.toWord.length ∨
        P.length + (Mpow - 2) * a.toWord.length < (otherFamilyOcc ∅ i).1.length := by
    obtain ⟨hMax, hRel, _hPeriod, ⟨Kpow, hFraction⟩, _hLong, _hMeasure⟩ := hOtherRun.original_mark i
    exact rank_fractional_boundary_placement_of_no_strict_interior hm hn hbound hr hCore
      a (otherFamilyRoots ∅ i) B ha hCan hnot hRel P otherQ
      (otherFamilyOcc ∅ i).1 (otherFamilyOcc ∅ i).2.1 (otherFamilyOcc ∅ i).2.2 Mpow Kpow hMpow
      hBword hMax hFraction (hOtherNoInterior i)
  let initial := P ++ (List.replicate 4 a.toWord).flatten
  have hInitialLength : initial.length = P.length + 4 * a.toWord.length := by
    simp only [initial, List.length_append, PowerRemainder.length_flatten_replicate]
  obtain ⟨K, hKN, hAllEnds, hCut⟩ : ∃ (K : ℕ) (hKN : K ≤ N),
      (∀ i : Fin K, (familyOcc ∅ (Fin.castLE hKN i)).1.length +
        (familyOcc ∅ (Fin.castLE hKN i)).2.1.length ≤ initial.length) ∧
      ∀ i : Fin N, (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ initial.length ↔ i.val
          < K := by
    by_cases hKnown : ∃ j : Fin N, (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length ≤
        initial.length
    · obtain ⟨j, hj⟩ := hKnown
      obtain ⟨K, hKN, _hjK, hEnds, hCut⟩ :=
        rank_winner_exists_complete_original_prefix_cut hRun.toRankWinnerComparisonDataHypotheses
            initial j hj
      exact ⟨K, hKN, hEnds, hCut⟩
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        constructor
        · intro hi
          exact False.elim (hKnown ⟨i, hi⟩)
        · intro hi
          omega
  have hOldCopies := Nat.mul_le_mul_right a.toWord.length (show 13 ≤ Npow - 2 by omega)
  have hNewCopies := Nat.mul_le_mul_right a.toWord.length (show 13 ≤ Mpow - 2 by omega)
  have hLeftIff (i : Fin N) :
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2 * a.toWord.length ↔
          i.val < K := by
    constructor
    · intro hi
      apply (hCut i).mp
      omega
    · intro hi
      have hEnd := hAllEnds ⟨i.val, hi⟩
      change (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ initial.length at hEnd
      rcases hGroups i with hLeft | hRight
      · exact hLeft
      · omega
  let common := P ++ (List.replicate 15 a.toWord).flatten
  let oldTail := (List.replicate (Npow - 15) a.toWord).flatten ++ Q
  let newTail := (List.replicate (Mpow - 15) a.toWord).flatten ++ otherQ
  have hCommonLength : common.length = P.length + 15 * a.toWord.length := by
    simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
  have hCommonOld : A.toWord = common ++ oldTail := by
    rw [hAword]
    simp only [common, oldTail, List.append_assoc]
    rw [← List.append_assoc (List.replicate 15 a.toWord).flatten,
      ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hNpow]
  have hCommonNew : B.toWord = common ++ newTail := by
    rw [hBword]
    simp only [common, newTail, List.append_assoc]
    rw [← List.append_assoc (List.replicate 15 a.toWord).flatten,
      ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hMpow]
  have hMatch (i : Fin K) : ∃ j : Fin M, j.val = i.val ∧
      (otherFamilyOcc ∅ j).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
      (otherFamilyOcc ∅ j).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 ∧
      otherFamilyRoots ∅ j = familyRoots ∅ (Fin.castLE hKN i) := by
    have hLeft := (hLeftIff (Fin.castLE hKN i)).mpr i.isLt
    obtain ⟨j, _tail, hValue, _hCommon, _hTail, hMark, hRoot, _hLength⟩ :=
      rank_original_label_value_in_common_prefix hRun.family hOtherRun.family hm hn hbound hCore
        common oldTail newTail hCommonOld hCommonNew (Fin.castLE hKN i) (by omega)
    exact ⟨j, hValue, by rw [hMark], by rw [hMark], hRoot⟩
  have hKM : K ≤ M := by
    by_cases hK : K = 0
    · omega
    obtain ⟨j, hj, _hMark⟩ := hMatch ⟨K - 1, by omega⟩
    have hjBound := j.isLt
    change j.val = K - 1 at hj
    omega
  have hInitial (i : Fin K) :
      (otherFamilyOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
      (otherFamilyOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 ∧
      otherFamilyRoots ∅ (Fin.castLE hKM i) = familyRoots ∅ (Fin.castLE hKN i) := by
    obtain ⟨j, hValue, hPrefix, hBody, hRoot⟩ := hMatch i
    have hj : j = Fin.castLE hKM i := Fin.ext hValue
    simpa only [hj] using And.intro hPrefix (And.intro hBody hRoot)
  have hOtherLeftIff (i : Fin M) :
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
          a.toWord.length ↔ i.val < K := by
    constructor
    · intro hi
      obtain ⟨j, _tail, hValue, _hCommon, _hTail, hMark, _hRoot, _hLength⟩ :=
        rank_original_label_value_in_common_prefix hOtherRun.family hRun.family hm hn hbound hCore
          common newTail oldTail hCommonNew hCommonOld i (by omega)
      have hjLeft : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length < P.length + 2 *
          a.toWord.length := by
        simpa only [hMark] using hi
      have hjK := (hLeftIff j).mp hjLeft
      omega
    · intro hi
      have hMark := hInitial ⟨i.val, hi⟩
      change (otherFamilyOcc ∅ i).1 = _ ∧ (otherFamilyOcc ∅ i).2.1 = _ ∧ _ at hMark
      rw [hMark.1, hMark.2.1]
      exact (hLeftIff _).mpr hi
  have hOldAcross (i k : Fin N) (hi : i.val < K) (hk : K ≤ k.val) :
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < P.length + 2 * a.toWord.length ∧
        P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ k).1.length := by
    refine ⟨(hLeftIff i).mpr hi, ?_⟩
    rcases hGroups k with hLeft | hRight
    · have hk' := (hLeftIff k).mp hLeft
      omega
    · exact hRight
  have hNewAcross (i k : Fin M) (hi : i.val < K) (hk : K ≤ k.val) :
      (otherFamilyOcc ∅ i).1.length + (otherFamilyOcc ∅ i).2.1.length < P.length + 2 *
          a.toWord.length ∧
        P.length + (Mpow - 2) * a.toWord.length < (otherFamilyOcc ∅ k).1.length := by
    refine ⟨(hOtherLeftIff i).mpr hi, ?_⟩
    rcases hOtherGroups k with hLeft | hRight
    · have hk' := (hOtherLeftIff k).mp hLeft
      omega
    · exact hRight
  have hInitialSigned (i : Fin K) :
      (signedOcc ∅ (Fin.castLE hKN i)).1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN i)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN i) = otherSignedRoots ∅ (Fin.castLE hKM i) := by
    have hOld := (hRun.signed.side ∅ (Fin.castLE hKN i)).unprocessed (Finset.notMem_empty _)
    have hNew := (hOtherRun.signed.side ∅ (Fin.castLE hKM i)).unprocessed (Finset.notMem_empty _)
    simpa only [hOld.1, hOld.2, hNew.1, hNew.2] using
      And.intro (hInitial i).1.symm (And.intro (hInitial i).2.1.symm (hInitial i).2.2.symm)
  have hCurrentMarker (hThree : 3 ≤ r) : ∃ c : FreeGroup (Fin m),
      c ^ n ∈ relators n r ∧ IsCyclicPowerSubword c a := by
    obtain ⟨c, _hPrimitive, _hCyclic, hc, hMarker⟩ :=
      exists_rank_relator_cyclicPowerSubword m n hm hn hbound r hThree (hCore (r - 1) le_rfl)
        a ha hCan hnot
    exact ⟨c, hc, hMarker⟩
  exact left_end_cube_of_locked_intervals
    m n hm hn hbound r hr triangles hprev A B N M lengths cores coreRoots words familyOcc
    familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft
    signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum
    corners otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc
    otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
    otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
    otherSideCoreRoots otherCost otherInteracts otherAllowedLeft otherAllowedRight
    otherMinimum otherCorners choice otherChoice hRun hOtherRun hA a ha hnot P Q otherQ Npow
    Mpow hNpow hMpow hAword hBword hCore hapos hnotOld hCan hInitialLength K hKN
    hAllEnds hCut hLeftIff hCommonLength hMatch hKM hInitial hOtherLeftIff hOldAcross
    hNewAcross hInitialSigned hCurrentMarker

end
end BurnsideX.Proof
