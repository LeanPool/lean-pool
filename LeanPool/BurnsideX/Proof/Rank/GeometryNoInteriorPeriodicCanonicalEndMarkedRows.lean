/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationIsolatedPairCuts
public import LeanPool.BurnsideX.Proof.Rank.GeometryOutsidePeriodicCanonicalEndMarkedRows
public import LeanPool.BurnsideX.Proof.Rank.RankTwoNonemptyCorrectionPerimeters

/-! # Actual end groups when a power has no interior eligible labels -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_fractional_boundary_placement_of_no_strict_interior
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a b A : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q)) (hb : b ^ n ∈ relators n s)
    (P Q L u R : List (Fin m × Bool)) (N K : ℕ) (hN : 15 ≤ N)
    (hWord : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (hMax : IsMaximalRankOccurrence n s A L u R)
    (hu : u <+: (List.replicate K b.toWord).flatten)
    (hNoInterior : ¬(P.length < L.length ∧ L.length + u.length < P.length + N * a.toWord.length)) :
    L.length + u.length < P.length + 2 * a.toWord.length ∨
      P.length + (N - 2) * a.toWord.length < L.length := by
  have hOccurrence := ((isMaximalRankOccurrence_iff n s A L u R).mp hMax).2.1
  have hSpan : (List.replicate 2 a.toWord).flatten <:+:
      (List.replicate 2 a.toWord).flatten := List.infix_refl _
  have hLong : 2 * a.toWord.length ≤ (List.replicate 2 a.toWord).flatten.length := by
    simp only [PowerRemainder.length_flatten_replicate]
    exact le_rfl
  by_cases hBefore : L.length ≤ P.length
  · left
    have hSplit : (List.replicate N a.toWord).flatten =
        (List.replicate 2 a.toWord).flatten ++ (List.replicate (N - 2) a.toWord).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : 2 ≤ N)]
    have hBound := rank_fractional_occurrence_ends_before_foreign_periodic_span m n hm hn hbound s
        hs
      hprev a b ha hcan hnot hb 2 K A P (List.replicate 2 a.toWord).flatten
      ((List.replicate (N - 2) a.toWord).flatten ++ Q) L u R
      (by rw [hWord, hSplit]; simp only [List.append_assoc]) hOccurrence hSpan hLong hu hBefore
    simpa only [PowerRemainder.length_flatten_replicate] using hBound
  · right
    have hEnd : P.length + N * a.toWord.length ≤ L.length + u.length := by
      by_contra hEnd
      exact hNoInterior ⟨by omega, by omega⟩
    have hSplit : (List.replicate N a.toWord).flatten =
        (List.replicate (N - 2) a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, Nat.sub_add_cancel (by omega : 2 ≤ N)]
    have hLength : (N - 2) * a.toWord.length + 2 * a.toWord.length = N * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ N)]
    have hBound := rank_fractional_occurrence_starts_after_foreign_periodic_span m n hm hn hbound
        s hs
      hprev a b ha hcan hnot hb 2 K A (P ++ (List.replicate (N - 2) a.toWord).flatten)
      (List.replicate 2 a.toWord).flatten Q L u R
      (by rw [hWord, hSplit]; simp only [List.append_assoc]) hOccurrence hSpan hLong hu
      (by simpa only [List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_assoc,
          hLength] using hEnd)
    simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using hBound

section PeriodicGapFaces

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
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

include hFamily hSigned in
/-- The existing cyclic-marker theorem gives a marker in TWO ambient
copies. Three translated copies of that same marker separate the actual
left observer, including after its own turn, from the actual right label. -/
theorem rank_left_faces_isolated_across_foreign_periodic_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hc : c ^ n ∈ relators n s) (hMarker : IsCyclicPowerSubword c a)
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (hWord : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (i j : Fin N) (hij : i < j)
    (hLeftEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
      P.length + 2 * a.toWord.length)
    (hRightStart : P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ j).1.length) :
    IsRankIsolatedToRight n s (words ∅) (signedOcc ∅ i) (familyOcc ∅ j) ∧
      IsRankIsolatedToRight n s (words {i}) (signedOcc {i} i) (familyOcc {i} j) := by
  classical
  let block := a.toWord ++ a.toWord
  let marker := (List.replicate 15 c.toWord).flatten
  obtain ⟨p, q, hSplit'⟩ := hMarker.power_isInfix_double
  have hSplit : block = p ++ marker ++ q := hSplit'.symm
  let ending := (List.replicate (Npow - 14) a.toWord).flatten ++ Q
  have hBlocks : (List.replicate 7 block).flatten = (List.replicate 14 a.toWord).flatten := by
    simp only [block, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  have hWhole : A.toWord = P ++ (List.replicate 7 block).flatten ++ ending := by
    rw [hWord, hBlocks]
    dsimp only [ending]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate 14 a.toWord).flatten,
      ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : 14 ≤ Npow)]
  let initial := P ++ (List.replicate 1 block).flatten ++ p
  let between := q ++ block ++ p
  let basePrefix := P ++ (List.replicate 3 block).flatten ++ p
  let tail := q ++ (List.replicate 3 block).flatten ++ ending
  have hPair := separated_marker_cuts_at_offset block p marker q P ending 1 3 hSplit
  have hPairWord : A.toWord = initial ++ marker ++ between ++ marker ++ tail := by
    exact hWhole.trans hPair.1
  have hBase : A.toWord = basePrefix ++ marker ++ tail := hWhole.trans hPair.2
  have hInitialLength : initial.length = P.length + 2 * a.toWord.length + p.length := by
    simp only [initial, block, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  have hOldI := ((isMaximalRankOccurrence_iff n s (words ∅) _ _ _).mp
    ((hFamily.stage ∅).maximal i (by simp))).2.1
  rw [hFamily.source] at hOldI
  obtain ⟨before, hBefore⟩ := exists_tail_cut_after_prefix_boundary initial
    (marker ++ between ++ marker ++ tail) (familyOcc ∅ i).1 (familyOcc ∅ i).2.1
    (familyOcc ∅ i).2.2
    (by simpa only [List.append_assoc] using hPairWord.symm.trans hOldI)
    (by omega)
  have hMarkers : (familyOcc ∅ i).2.2 = before ++ marker ++ between ++ marker ++ tail := by
    simpa only [List.append_assoc] using hBefore
  let thirdPrefix := P ++ (List.replicate 5 block).flatten ++ p
  let thirdTail := q ++ (List.replicate 1 block).flatten ++ ending
  have hThird : A.toWord = thirdPrefix ++ marker ++ thirdTail :=
    hWhole.trans (separated_marker_cuts_at_offset block p marker q P ending 3 1 hSplit).2
  have hBlockLength : block.length = 2 * a.toWord.length := by
    simp only [block, List.length_append]; omega
  have hPieces := congrArg List.length hSplit
  simp only [List.length_append] at hPieces
  have hThirdEnd : (thirdPrefix ++ marker).length ≤ P.length + 12 * a.toWord.length := by
    simp only [thirdPrefix, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  have hCopies : 13 * a.toWord.length ≤ (Npow - 2) * a.toWord.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hOldJ := ((isMaximalRankOccurrence_iff n s (words ∅) _ _ _).mp
    ((hFamily.stage ∅).maximal j (by simp))).2.1
  rw [hFamily.source] at hOldJ
  have hThirdPrefix : thirdPrefix ++ marker <+: A.toWord := ⟨thirdTail, hThird.symm⟩
  have hJPrefix : (familyOcc ∅ j).1 <+: A.toWord :=
    ⟨(familyOcc ∅ j).2.1 ++ (familyOcc ∅ j).2.2,
      by simpa only [List.append_assoc] using hOldJ.symm⟩
  obtain ⟨afterThird, hJCut⟩ := List.prefix_of_prefix_length_le hThirdPrefix hJPrefix (by omega)
  have hThirdPrefixCut : thirdPrefix = basePrefix ++ marker ++ between := by
    simp only [thirdPrefix, basePrefix, between, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, hSplit, List.append_assoc]
  have hRightCut : (familyOcc ∅ j).1 = basePrefix ++ marker ++ between ++ marker ++ afterThird := by
    simpa only [hThirdPrefixCut, List.append_assoc] using hJCut.symm
  have hTail : tail = between ++ marker ++ afterThird ++ (familyOcc ∅ j).2.1 ++
      (familyOcc ∅ j).2.2 := by
    apply List.append_cancel_left (as := basePrefix ++ marker)
    simpa only [hRightCut, List.append_assoc] using hBase.symm.trans hOldJ
  have hSpan := separated_marker_span_in_three_copies block p marker q hSplit
  have hSpanOriginal : between ++ marker <:+: (List.replicate 6 a.toWord).flatten := by
    simpa only [between, block, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc] using hSpan.1
  have hLong : 2 * a.toWord.length ≤ (between ++ marker).length := by
    have hLen : (between ++ marker).length = 2 * block.length := hSpan.2
    omega
  exact rank_isolation_after_left_turn_of_separated_original_guards
    hFamily hSigned hm hn hbound (by omega) hprev hs i j hij c c c a hc hc hc ha hcan hnot
    basePrefix before between tail between afterThird hBase hMarkers hTail hRightCut 6
        hSpanOriginal hLong

include hFamily hSigned in
/-- Reflect the checked left-face argument on the same actual signed family. -/
theorem rank_right_faces_isolated_across_foreign_periodic_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hc : c ^ n ∈ relators n s) (hMarker : IsCyclicPowerSubword c a)
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (hWord : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (i j : Fin N) (hij : i < j)
    (hLeftEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
      P.length + 2 * a.toWord.length)
    (hRightStart : P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ j).1.length) :
    IsRankIsolatedToRight n s (words ∅) (familyOcc ∅ i) (signedOcc ∅ j) ∧
      IsRankIsolatedToRight n s (words {j}) (familyOcc {j} i) (signedOcc {j} j) := by
  classical
  have hInvFamily := rank_certification_family_inv hm hn hbound (by omega) hprev hFamily
  have hInvSigned := rank_certification_signed_family_inv hm hn hbound (by omega) hprev hFamily
      hSigned
  dsimp only at hInvFamily hInvSigned
  have hcInv : c⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega) hprev (c ^ n) hc
  have hnotInv : a⁻¹ ^ n ∉ (⋃ q ≤ s, relators n q) := by
    intro hmem
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hqs, haq⟩ := Set.mem_iUnion.mp hq
    have hback : (a⁻¹ ^ n)⁻¹ ∈ relators n q := by
      by_cases hcurrent : q = s
      · subst q
        exact relators_inv_of_core n s (by omega) (by omega) hprev _ haq
      · exact (hprev q (by omega)).rel_inv _ haq
    rw [inv_pow, inv_inv] at hback
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqs, hback⟩⟩)
  have hWordInv : A⁻¹.toWord = FreeGroup.invRev Q ++
      (List.replicate Npow (a⁻¹).toWord).flatten ++ FreeGroup.invRev P := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, invRev_flatten_replicate,
      List.append_assoc] using congrArg FreeGroup.invRev hWord
  have hOldI := ((isMaximalRankOccurrence_iff n s (words ∅) _ _ _).mp
    ((hFamily.stage ∅).maximal i (by simp))).2.1
  have hOldJ := ((isMaximalRankOccurrence_iff n s (words ∅) _ _ _).mp
    ((hFamily.stage ∅).maximal j (by simp))).2.1
  rw [hFamily.source] at hOldI hOldJ
  have hILength := congrArg List.length hOldI
  have hJLength := congrArg List.length hOldJ
  have hTotal := congrArg List.length hWord
  simp only [List.length_append,
    PowerRemainder.length_flatten_replicate] at hILength hJLength hTotal
  have hCount : Npow * a.toWord.length = (Npow - 2) * a.toWord.length + 2 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ Npow)]
  have hInv := rank_left_faces_isolated_across_foreign_periodic_gap hInvFamily hInvSigned
    hm hn hbound hs hprev a⁻¹ c⁻¹ ha.inv (hcan.inv_of_core hprev) hnotInv hcInv hMarker.inv
    (FreeGroup.invRev Q) (FreeGroup.invRev P) Npow hNpow hWordInv j.rev i.rev
    (Fin.rev_lt_rev.mpr hij)
    (by
      simp only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length, FreeGroup.toWord_inv]
      omega)
    (by
      simp only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length, FreeGroup.toWord_inv]
      omega)
  have hBack₀ := hInv.1.inv m n hm hn hbound s (by omega) hprev
  have hBack₁ := hInv.2.inv m n hm hn hbound s (by omega) hprev
  constructor
  · simpa only [Finset.image_empty, Fin.rev_rev, inv_inv, FreeGroup.invRev_invRev] using hBack₀
  · simpa only [Finset.image_singleton, Fin.rev_rev, inv_inv, FreeGroup.invRev_invRev] using hBack₁

include hFamily hSigned in
/-- Check both directed effects on the four actual isolated faces. -/
theorem rank_no_essential_interaction_across_foreign_periodic_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hc : c ^ n ∈ relators n s) (hMarker : IsCyclicPowerSubword c a)
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (hWord : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (i j : Fin N) (hij : i < j)
    (hLeftEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
      P.length + 2 * a.toWord.length)
    (hRightStart : P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ j).1.length) :
    ¬interacts i j := by
  classical
  obtain ⟨hLeft₀, hLeft₁⟩ := rank_left_faces_isolated_across_foreign_periodic_gap
    hFamily hSigned hm hn hbound hs hprev a c ha hcan hnot hc hMarker P Q Npow hNpow hWord
    i j hij hLeftEnd hRightStart
  obtain ⟨hRight₀, hRight₁⟩ := rank_right_faces_isolated_across_foreign_periodic_gap
    hFamily hSigned hm hn hbound hs hprev a c ha hcan hnot hc hMarker P Q Npow hNpow hWord
    i j hij hLeftEnd hRightStart
  apply rank_no_essential_interaction_of_actual_isolated_faces hFamily hSigned
    hm hn hbound (by omega) hprev sequence interacts allowedLeft allowedRight hPolicy i j hij
  · intro T hT hj
    have hSingle : T ⊆ {i} := by
      intro k hk
      have hPair := hT hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hPair
      rcases hPair with hki | hkj
      · exact Finset.mem_singleton.mpr hki
      · subst k
        exact False.elim (hj hk)
    rcases Finset.subset_singleton_iff.mp hSingle with rfl | rfl
    · exact hLeft₀
    · exact hLeft₁
  · intro T hT hi
    have hSingle : T ⊆ {j} := by
      intro k hk
      have hPair := hT hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hPair
      rcases hPair with hki | hkj
      · subst k
        exact False.elim (hi hk)
      · exact Finset.mem_singleton.mpr hkj
    rcases Finset.subset_singleton_iff.mp hSingle with rfl | rfl
    · exact hRight₀
    · exact hRight₁

include hFamily hSigned in
/-- At rank two the existing essential-gap theorem excludes the
nonconstant ambient period in the actual gap. No current marker is needed. -/
theorem rank_two_no_essential_interaction_across_foreign_periodic_gap
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hTwo : s = 2)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankConstructionHypotheses m n q triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (P Q : List (Fin m × Bool)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (hWord : A.toWord = P ++ (List.replicate Npow a.toWord).flatten ++ Q)
    (sequence : ℕ → Bool) (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words
      signedOcc signedRoots signedLeft signedRight interacts allowedLeft allowedRight)
    (i j : Fin N) (hij : i < j)
    (hLeftEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
      P.length + 2 * a.toWord.length)
    (hRightStart : P.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ j).1.length) :
    ¬interacts i j := by
  classical
  subst s
  intro hEssential
  have hOldI := ((hSigned.side ∅ i).unprocessed (by simp)).1
  have hOldJ := ((hSigned.side ∅ j).unprocessed (by simp)).1
  have hIWord := ((isMaximalRankOccurrence_iff n 2 (words ∅) _ _ _).mp (hSigned.side ∅
      i).maximal).2.1
  have hJWord := ((isMaximalRankOccurrence_iff n 2 (words ∅) _ _ _).mp (hSigned.side ∅
      j).maximal).2.1
  rw [hFamily.source] at hIWord hJWord
  have hLeftEnd' : (signedOcc ∅ i).1.length + (signedOcc ∅ i).2.1.length < P.length + 2 *
      a.toWord.length := by
    rw [hOldI]; exact hLeftEnd
  have hRightStart' : P.length + (Npow - 2) * a.toWord.length < (signedOcc ∅ j).1.length := by
    rw [hOldJ]; exact hRightStart
  have hThirteen : 13 * a.toWord.length ≤ (Npow - 2) * a.toWord.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hPrefixI : (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 <+: A.toWord :=
    ⟨(signedOcc ∅ i).2.2, hIWord.symm⟩
  have hPrefixJ : (signedOcc ∅ j).1 <+: A.toWord :=
    ⟨(signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2,
      by simpa only [List.append_assoc] using hJWord.symm⟩
  obtain ⟨gap, hGap'⟩ := List.prefix_of_prefix_length_le hPrefixI hPrefixJ (by
    simp only [List.length_append]; omega)
  have hGap : (signedOcc ∅ j).1 = (signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1 ++ gap := hGap'.symm
  obtain ⟨letter, hConstant, _hBalanced⟩ := rank_two_essential_gap_is_balanced_constant
    hm hn hbound hprev hFamily hSigned hPolicy i j hij hEssential gap hGap
  have hGapWord : A.toWord = ((signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1) ++ gap ++
      ((signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2) := by
    simpa only [hGap, List.append_assoc] using hJWord
  have hPowerCut : A.toWord = (P ++ (List.replicate 2 a.toWord).flatten) ++ a.toWord ++
      ((List.replicate (Npow - 3) a.toWord).flatten ++ Q) := by
    rw [hWord]
    conv_lhs => rw [show Npow = 2 + (1 + (Npow - 3)) by omega]
    simp only [List.replicate_add, List.flatten_append, List.replicate_one,
      List.flatten_singleton, List.append_assoc]
  have hPeriodInGap : a.toWord <:+: gap :=
    isInfix_of_literal_interval_containment A.toWord (P ++ (List.replicate 2 a.toWord).flatten)
      a.toWord ((List.replicate (Npow - 3) a.toWord).flatten ++ Q)
      ((signedOcc ∅ i).1 ++ (signedOcc ∅ i).2.1) gap
      ((signedOcc ∅ j).2.1 ++ (signedOcc ∅ j).2.2) hPowerCut hGapWord
      (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
      (by
        have hLength := congrArg List.length hGap
        simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hLength ⊢
        omega)
  have hShort := constant_run_overlap_lt_period a.toWord a.toWord 1 gap.length letter
    (primitive_word_not_constant_of_pow_absent n 2 (by omega) a ha hnot)
    (by simpa only [List.replicate_one, List.flatten_singleton] using List.infix_refl a.toWord)
    (by rw [← hConstant]; exact hPeriodInGap)
  omega

end PeriodicGapFaces

section NoInteriorLeftRows

variable {m n s N : ℕ} {A : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ} {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool} {corners : Fin N → Bool → Finset (Fin N)}
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words
      familyOcc familyRoots familyLeft familyRight sideOcc sideRoots signedOcc signedRoots
      signedLeft signedRight sideCores sideCoreRoots cost interacts allowedLeft allowedRight
          minimum corners)

include hData in
/-- The two complete actual end groups cannot interact across the marker
corridor. Their common prefix cube therefore realizes the original rows. -/
theorem rank_no_interior_left_periodic_canonical_end_marked_rows_of_current_marker_with_baseline
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (s - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n s)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s)
    (hMarker : IsCyclicPowerSubword c a)
    (hNoInterior : ∀ i : Fin N, ¬(L.toWord.length < (familyOcc ∅ i).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + Npow *
          a.toWord.length))
    (j : Fin N) (hJEnd : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + 2 * a.toWord.length) :
    (RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
      (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
      (fun p => allowedLeft j p.1 ∧ allowedRight j p.2)) ∧
    ∃ (M : ℕ) (otherLengths : Fin M → ℕ),
    ∃ otherCores : Fin M → List (Fin m × Bool), ∃ otherCoreRoots : Fin M → FreeGroup (Fin m),
    ∃ otherWords : Finset (Fin M) → FreeGroup (Fin m),
    ∃ otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideCores : Fin M → Bool → List (Fin m × Bool),
    ∃ otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
    ∃ otherCost : Fin M → Bool → Bool → Bool → ℚ,
    ∃ otherInteracts : Fin M → Fin M → Prop,
    ∃ otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop,
    ∃ otherMinimum : Fin M → Bool → Bool × Bool,
    ∃ otherCorners : Fin M → Bool → Finset (Fin M), ∃ otherChoice : ℕ → Bool, ∃ otherJ : Fin M,
      RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR)
        otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight
        otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
        otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
            otherAllowedRight
        otherMinimum otherCorners otherChoice ∧
      lengths j = otherLengths otherJ ∧
      (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 ∧
      familyRoots ∅ j = otherRoots ∅ otherJ ∧
      (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 ∧
      (let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
       (f (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ j).1) =
         (f (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
           f (FreeGroup.mk (otherOcc ∅ otherJ).1)) ∧
      (∀ own, cost j (minimum j own).1 own (minimum j own).2 =
        otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum otherJ own).2) ∧
      ∀ own, otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost otherJ false own
          false =
        cost j (minimum j own).1 own false - cost j false own false := by
  classical
  have hprevCore : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q hq).toRankCoreHypotheses
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hnotOld : a ^ n ∉ (⋃ q ≤ s - 1, relators n q) := by
    rintro hOld
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨hqs, haq⟩ := Set.mem_iUnion.mp hq
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨by omega, haq⟩⟩)
  have hPeriod : (List.replicate Npow a.toWord).flatten <:+: A.toWord :=
    ⟨L.toWord, R.toWord, hAword.symm⟩
  have haCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans hPeriod⟩
  have hOldGroups (i : Fin N) :
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + 2 *
          a.toWord.length ∨
      L.toWord.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ i).1.length := by
    obtain ⟨hMax, hRoot, _hLength, ⟨Kpow, hFraction⟩, _hLong, _hMeasure⟩ := hData.original_mark i
    exact rank_fractional_boundary_placement_of_no_strict_interior hm hn hbound hs hprevCore
      a (familyRoots ∅ i) A ha haCan hnot hRoot L.toWord R.toWord
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 Npow Kpow hNpow hAword hMax
          hFraction (hNoInterior i)
  let block := a.toWord ++ a.toWord
  let marker := (List.replicate 15 c.toWord).flatten
  obtain ⟨phase, q, hSplit'⟩ := hMarker.power_isInfix_double
  have hSplit : block = phase ++ marker ++ q := hSplit'.symm
  let initial := L.toWord ++ (List.replicate 1 block).flatten ++ phase
  let between := q ++ block ++ phase
  let oldEnding := (List.replicate (Npow - 14) a.toWord).flatten ++ R.toWord
  let newEnding := a.toWord ++ endR.toWord
  let oldTail := q ++ (List.replicate 3 block).flatten ++ oldEnding
  let newTail := q ++ (List.replicate 3 block).flatten ++ newEnding
  let common := L.toWord ++ (List.replicate 15 a.toWord).flatten
  have hBlocks : (List.replicate 7 block).flatten = (List.replicate 14 a.toWord).flatten := by
    simp only [block, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  have hWholeOld : A.toWord = L.toWord ++ (List.replicate 7 block).flatten ++ oldEnding := by
    rw [hAword, hBlocks]
    dsimp only [oldEnding]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate 14 a.toWord).flatten,
      ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : 14 ≤ Npow)]
  have hWholeNew : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 7 block).flatten ++ newEnding := by
    rw [hEndWord, hBlocks]
    simp only [newEnding, show 15 = 14 + 1 from rfl, List.replicate_succ',
      List.flatten_append, List.flatten_singleton, List.append_assoc]
  have hAcuts : A.toWord = initial ++ marker ++ between ++ marker ++ oldTail :=
    hWholeOld.trans (separated_marker_cuts_at_offset block phase marker q L.toWord oldEnding 1 3
        hSplit).1
  have hBcuts : (L * a ^ 15 * endR).toWord = initial ++ marker ++ between ++ marker ++ newTail :=
    hWholeNew.trans (separated_marker_cuts_at_offset block phase marker q L.toWord newEnding 1 3
        hSplit).1
  have hBlockLength : block.length = 2 * a.toWord.length := by
    simp only [block, List.length_append]
    omega
  have hPieces := congrArg List.length hSplit
  simp only [List.length_append] at hPieces
  have hInitialBounds : L.toWord.length + 2 * a.toWord.length ≤ initial.length ∧
      initial.length ≤ L.toWord.length + 4 * a.toWord.length := by
    simp only [initial, List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  have hThirteen : 13 * a.toWord.length ≤ (Npow - 2) * a.toWord.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hCommonLength : common.length = L.toWord.length + 15 * a.toWord.length := by
    simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
  have hSplitPower : (List.replicate Npow a.toWord).flatten =
      (List.replicate 15 a.toWord).flatten ++ (List.replicate (Npow - 15) a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hNpow]
  have hAcommon : A.toWord = common ++ ((List.replicate (Npow - 15) a.toWord).flatten ++
      R.toWord) := by
    rw [hAword, hSplitPower]; simp only [common, List.append_assoc]
  have hBcommon : (L * a ^ 15 * endR).toWord = common ++ endR.toWord := hEndWord
  obtain ⟨hMax, hRoot, _hRootLength, ⟨Kpow, hFraction⟩, hLong, _hMeasure⟩ := hData.original_mark j
  obtain ⟨tail, _hCommonCut, _hTailNonempty, _hOldTail, hEndMax⟩ :=
    hMax.in_common_prefix m n hm hn hbound s hprevCore A (L * a ^ 15 * endR)
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 common
      ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord) endR.toWord
      hAcommon hBcommon (by omega)
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, _hOtherJ, _hOtherJRoot, _hOtherJLength, _hOtherJCost⟩ :=
    exists_canonical_source_run_containing_actual_mark m n hm hn hbound s hs triangles hprev
      (L * a ^ 15 * endR) (familyRoots ∅ j) hEndCanonical
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (tail ++ endR.toWord) Kpow hEndMax hRoot hFraction hLong
  have hOtherData := hRun.toRankWinnerComparisonDataHypotheses
  obtain ⟨K, hKN, hjK, hAllEnds, hCutIndexIff⟩ :=
    rank_winner_exists_complete_original_prefix_cut hData initial j (by omega)
  have hSpan := separated_marker_span_in_three_copies block phase marker q hSplit
  have hSpanOriginal : between ++ marker <:+: (List.replicate 6 a.toWord).flatten := by
    simpa only [between, block, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc] using hSpan.1
  have hSpanLong : 2 * a.toWord.length ≤ (between ++ marker).length := by
    have hLen : (between ++ marker).length = 2 * block.length := hSpan.2
    omega
  obtain ⟨hKM, hCubeFull⟩ := rank_signed_prefix_cubes_eq_of_original_separated_marker_geometry
    hData.family hRun.family hData.signed hRun.signed hm hn hbound hs hprevCore
    c c a hc hc ha haCan hnot initial between oldTail newTail 6 hAcuts hBcuts hSpanOriginal
        hSpanLong K hKN hAllEnds
  have hCube (T : Finset (Fin K)) (i : Fin K) := (hCubeFull T).choose_spec.2.2 i
  have hInitial (i : Fin K) :
      (otherOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
      (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 := by
    have hOld := ((hData.signed.side ∅ (Fin.castLE hKN i)).unprocessed (by simp)).1
    have hNew := ((hRun.signed.side ∅ (Fin.castLE hKM i)).unprocessed (by simp)).1
    have hMatch := hCube ∅ i
    simp only [Finset.image_empty, hOld, hNew] at hMatch
    exact ⟨hMatch.1.symm, hMatch.2.1.symm⟩
  have hOtherCutIndex (i : Fin M)
      (hi : (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length ≤ initial.length) : i.val < K := by
    obtain ⟨i', _tail, hValue, _hCommon, _hTail, hMark, _hRoot, _hLength⟩ :=
      rank_original_label_value_in_common_prefix hRun.family hData.family hm hn hbound hprevCore
        common endR.toWord ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord)
        hBcommon hAcommon i (by omega)
    have hi' : i'.val < K := (hCutIndexIff i').mp (by simpa only [hMark] using hi)
    omega
  have hNewGroups (i : Fin M) :
      (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length < L.toWord.length + 2 * a.toWord.length ∨
      L.toWord.length + 13 * a.toWord.length < (otherOcc ∅ i).1.length := by
    obtain ⟨hMax', hRoot', _hLength', ⟨Kpow', hFraction'⟩, _hLong',
        _hMeasure'⟩ := hOtherData.original_mark i
    apply rank_fractional_boundary_placement_of_no_strict_interior hm hn hbound hs hprevCore
      a (otherRoots ∅ i) (L * a ^ 15 * endR) ha haCan hnot hRoot'
      L.toWord endR.toWord (otherOcc ∅ i).1 (otherOcc ∅ i).2.1 (otherOcc ∅ i).2.2
      15 Kpow' le_rfl hEndWord hMax' hFraction'
    intro hInside
    obtain ⟨i', _tail, _hValue, _hCommon, _hTail, hMark, _hRoot, _hLength⟩ :=
      rank_original_label_value_in_common_prefix hRun.family hData.family hm hn hbound hprevCore
        common endR.toWord ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord)
        hBcommon hAcommon i (by omega)
    apply hNoInterior i'
    have hCopies := Nat.mul_le_mul_right a.toWord.length hNpow
    simpa only [hMark] using (show L.toWord.length < (otherOcc ∅ i).1.length ∧
      (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length < L.toWord.length + Npow *
          a.toWord.length from by omega)
  have hClosedOld (i k : Fin N) (hik : i ⋖ k) (hi : i.val < K) (hk : K ≤ k.val) : ¬interacts i
      k := by
    have hLeft : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
        L.toWord.length + 2 * a.toWord.length := by
      have hEnd := hAllEnds ⟨i.val, hi⟩
      change (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ initial.length at hEnd
      rcases hOldGroups i with hLeft | hRight
      · exact hLeft
      · omega
    have hRight : L.toWord.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ k).1.length := by
      rcases hOldGroups k with hLeft | hRight
      · have hIndex := (hCutIndexIff k).mp (by omega)
        omega
      · exact hRight
    exact rank_no_essential_interaction_across_foreign_periodic_gap hData.family hData.signed
      hm hn hbound hs hprevCore a c ha haCan hnot hc hMarker L.toWord R.toWord Npow hNpow hAword
      rankCertificationSequence interacts allowedLeft allowedRight hData.policy i k hik.lt hLeft
          hRight
  exact matched_rows_of_closed_cuts hprevCore haCan phase q hInitialBounds hCommonLength M
    otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight
    otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft
    otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
    otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice otherJ hRun K hKN
    hjK hAllEnds hKM hCube hInitial hOtherCutIndex hNewGroups hClosedOld
where
  matched_rows_of_closed_cuts
      (hprevCore : ∀ q ≤ s - 1, RankCoreHypotheses m n q triangles)
      (haCan : IsCyclicallyCanonical n (s - 1) a) :
      let block : List (Fin m × Bool) := a.toWord ++ a.toWord
      ∀ (phase : List (Fin m × Bool)),
      ∀ (_ : List (Fin m × Bool)),
      let initial : List (Fin m × Bool) := L.toWord ++ (List.replicate 1 block).flatten ++ phase
      let common : List (Fin m × Bool) := L.toWord ++ (List.replicate 15 a.toWord).flatten
      ∀ (_ : L.toWord.length + 2 * a.toWord.length ≤ initial.length ∧ initial.length ≤
        L.toWord.length + 4 * a.toWord.length),
      ∀ (_ : common.length = L.toWord.length + 15 * a.toWord.length),
      ∀ (M : ℕ),
      ∀ (otherLengths : Fin M → ℕ),
      ∀ (otherCores : Fin M → List (Fin m × Bool)),
      ∀ (otherCoreRoots : Fin M → FreeGroup (Fin m)),
      ∀ (otherWords : Finset (Fin M) → FreeGroup (Fin m)),
      ∀ (otherOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List
        (Fin m × Bool)),
      ∀ (otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherLeft : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSideOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool)),
      ∀ (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherSignedOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool)),
      ∀ (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherSignedLeft : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSideCores : Fin M → Bool → List (Fin m × Bool)),
      ∀ (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)),
      ∀ (otherCost : Fin M → Bool → Bool → Bool → ℚ),
      ∀ (otherInteracts : Fin M → Fin M → Prop),
      ∀ (otherAllowedLeft : Fin M → Bool → Prop),
      ∀ (otherAllowedRight : Fin M → Bool → Prop),
      ∀ (otherMinimum : Fin M → Bool → Bool × Bool),
      ∀ (otherCorners : Fin M → Bool → Finset (Fin M)),
      ∀ (otherChoice : ℕ → Bool),
      ∀ (otherJ : Fin M),
      ∀ (_ : RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR) otherLengths otherCores
        otherCoreRoots otherWords otherOcc
        otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft
        otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
        otherAllowedLeft otherAllowedRight
        otherMinimum otherCorners otherChoice),
      ∀ (K : ℕ),
      ∀ (hKN : K ≤ N),
      ∀ (_ : (↑j : ℕ) < K),
      ∀ (_ : ∀ (i : Fin K), (familyOcc ∅ (Fin.castLE hKN i)).1.length + (familyOcc ∅ (Fin.castLE
        hKN i)).2.1.length ≤ initial.length),
      ∀ (hKM : K ≤ M),
      ∀ (_ : ∀ (T : Finset (Fin K)) (i : Fin K),
        (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).1 =
            (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)).1 ∧
          (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).2.1 =
              (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)).2.1 ∧
            signedRoots (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i) =
              otherSignedRoots (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)),
      ∀ (_ : ∀ (i : Fin K),
        (otherOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
          (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1),
      ∀ (_ : ∀ (i : Fin M), (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length ≤ initial.length
        → (↑i : ℕ) < K),
      ∀ (_ : ∀ (i : Fin M),
        (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length < L.toWord.length + 2 *
        a.toWord.length ∨
          L.toWord.length + 13 * a.toWord.length < (otherOcc ∅ i).1.length),
      ∀ (_ : ∀ (i k : Fin N), i ⋖ k → (↑i : ℕ) < K → K ≤ (↑k : ℕ) → ¬interacts i k),
      (RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
          (fun own p =>
            (signedOcc
                  (if own = true then insert j (Finset.univ.filter (fun i : Fin N =>
                    (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
                  else (Finset.univ.filter (fun i : Fin N =>
                    (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))))
                  j).2.1)
          fun p => allowedLeft j p.1 ∧ allowedRight j p.2) ∧
        ∃ M otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft
        otherRight otherSideOcc
          otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
        otherSideCores otherSideCoreRoots
          otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
        otherChoice otherJ,
          RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR) otherLengths otherCores
        otherCoreRoots otherWords otherOcc
              otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft
              otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
        otherAllowedLeft otherAllowedRight
              otherMinimum otherCorners otherChoice ∧
            lengths j = otherLengths otherJ ∧
              (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 ∧
                familyRoots ∅ j = otherRoots ∅ otherJ ∧
                  (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 ∧
                    (let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s - 1),
        relators n i));
                      ((f :
                                FreeGroup (Fin m) →
                                  FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
        - 1), relators n i))
                              (FreeGroup.mk (signedOcc {j} j).1))⁻¹ *
                          (f :
                              FreeGroup (Fin m) →
                                FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s -
        1), relators n i))
                            (FreeGroup.mk (familyOcc ∅ j).1) =
                        ((f :
                                FreeGroup (Fin m) →
                                  FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s
        - 1), relators n i))
                              (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
                          (f :
                              FreeGroup (Fin m) →
                                FreeGroup (Fin m) ⧸ Subgroup.normalClosure (⋃ i, ⋃ (_ : i ≤ s -
        1), relators n i))
                            (FreeGroup.mk (otherOcc ∅ otherJ).1)) ∧
                      (∀ (own : Bool),
                          cost j (minimum j own).1 own (minimum j own).2 =
                            otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum
        otherJ own).2) ∧
                        ∀ (own : Bool),
                          otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost
        otherJ false own false =
                            cost j (minimum j own).1 own false - cost j false own false := by
    classical
    intro block phase q initial common hInitialBounds hCommonLength M otherLengths otherCores
      otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight otherSideOcc
      otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
      otherAllowedRight otherMinimum otherCorners otherChoice otherJ hRun K hKN hjK hAllEnds hKM
      hCube hInitial hOtherCutIndex hNewGroups hClosedOld
    have hClosedNew (i k : Fin M) (hik : i ⋖ k) (hi : i.val < K) (hk : K ≤ k.val) : ¬otherInteracts
        i k := by
      have hLeft : (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length <
          L.toWord.length + 2 * a.toWord.length := by
        have hMatch := hInitial ⟨i.val, hi⟩
        have hEnd := hAllEnds ⟨i.val, hi⟩
        have hNewEnd : (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length ≤ initial.length := by
          change (otherOcc ∅ (Fin.castLE hKM ⟨i.val, hi⟩)).1.length +
            (otherOcc ∅ (Fin.castLE hKM ⟨i.val, hi⟩)).2.1.length ≤ initial.length
          rw [hMatch.1, hMatch.2]
          exact hEnd
        rcases hNewGroups i with hLeft | hRight
        · exact hLeft
        · omega
      have hRight : L.toWord.length + 13 * a.toWord.length < (otherOcc ∅ k).1.length := by
        rcases hNewGroups k with hLeft | hRight
        · have hIndex := hOtherCutIndex k (by omega)
          omega
        · exact hRight
      exact rank_no_essential_interaction_across_foreign_periodic_gap hRun.family hRun.signed
        hm hn hbound hs hprevCore a c ha haCan hnot hc hMarker L.toWord endR.toWord 15 le_rfl
            hEndWord
        rankCertificationSequence otherInteracts otherAllowedLeft otherAllowedRight hRun.policy i k
            hik.lt hLeft hRight
    let jK : Fin K := ⟨j.val, hjK⟩
    have hjCast : Fin.castLE hKN jK = j := Fin.ext rfl
    have hObserved := rank_winner_observed_marked_rows_and_minima_of_matching_closed_prefix hData
      hm hn hbound (by omega) hprevCore otherChoice hRun hKN hKM
      (fun T i => ⟨(hCube T i).2.1, (hCube T i).2.2⟩) jK hClosedOld hClosedNew
    let newJ := Fin.castLE hKM jK
    have hBaseRows := rank_neighbor_rows_eq_of_signed_prefix_cube_with_original_right_bit
      hData.signed hRun.signed hData.tables hRun.tables hKN hKM
      (fun T i => ⟨(hCube T i).2.1, (hCube T i).2.2⟩) jK
    have hPeriodPoint : lengths j = otherLengths newJ := by
      simpa only [hjCast] using hBaseRows.1
    have hEmpty := hCube ∅ jK
    have hOldEmpty := (hData.signed.side ∅ j).unprocessed (by simp)
    have hNewEmpty := (hRun.signed.side ∅ newJ).unprocessed (by simp)
    dsimp only [newJ] at hNewEmpty
    simp only [Finset.image_empty, hjCast, hOldEmpty.1, hOldEmpty.2,
      hNewEmpty.1, hNewEmpty.2] at hEmpty
    have hSingle := hCube {jK} jK
    simp only [Finset.image_singleton, hjCast] at hSingle
    have hRelative :
        let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
        (f (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ j).1) =
          (f (FreeGroup.mk (otherSignedOcc {newJ} newJ).1))⁻¹ *
            f (FreeGroup.mk (otherOcc ∅ newJ).1) := by
      dsimp only
      rw [hSingle.1, hEmpty.1]
    have hProfiles :
        (∀ own, cost j (minimum j own).1 own (minimum j own).2 =
          otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2) ∧
        ∀ own, otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
          cost j (minimum j own).1 own false - cost j false own false := by
      simpa only [hjCast] using hObserved.2
    constructor
    · simpa only [hjCast] using hObserved.1
    · exact
        ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
        otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
        otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
        otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners,
            otherChoice,
        newJ, hRun, hPeriodPoint, hEmpty.2.1, hEmpty.2.2, hSingle.2.1, hRelative,
        hProfiles.1, hProfiles.2⟩

include hData in
/-- Rank two uses the existing nonconstant-gap complete cube and balanced
essential-gap theorem, with the same closed-prefix row certificate. -/
theorem rank_two_no_interior_left_periodic_canonical_end_marked_rows_with_baseline
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s) (hTwo : s = 2)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (s - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n s)
    (hNoInterior : ∀ i : Fin N, ¬(L.toWord.length < (familyOcc ∅ i).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + Npow *
          a.toWord.length))
    (j : Fin N) (hJEnd : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + 2 * a.toWord.length) :
    (RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
      (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
      (fun p => allowedLeft j p.1 ∧ allowedRight j p.2)) ∧
    ∃ (M : ℕ) (otherLengths : Fin M → ℕ),
    ∃ otherCores : Fin M → List (Fin m × Bool), ∃ otherCoreRoots : Fin M → FreeGroup (Fin m),
    ∃ otherWords : Finset (Fin M) → FreeGroup (Fin m),
    ∃ otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideCores : Fin M → Bool → List (Fin m × Bool),
    ∃ otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
    ∃ otherCost : Fin M → Bool → Bool → Bool → ℚ,
    ∃ otherInteracts : Fin M → Fin M → Prop,
    ∃ otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop,
    ∃ otherMinimum : Fin M → Bool → Bool × Bool,
    ∃ otherCorners : Fin M → Bool → Finset (Fin M), ∃ otherChoice : ℕ → Bool, ∃ otherJ : Fin M,
      RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR)
        otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight
        otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
        otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
            otherAllowedRight
        otherMinimum otherCorners otherChoice ∧
      lengths j = otherLengths otherJ ∧
      (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 ∧
      familyRoots ∅ j = otherRoots ∅ otherJ ∧
      (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 ∧
      (let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
       (f (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ j).1) =
         (f (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
           f (FreeGroup.mk (otherOcc ∅ otherJ).1)) ∧
      (∀ own, cost j (minimum j own).1 own (minimum j own).2 =
        otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum otherJ own).2) ∧
      ∀ own, otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost otherJ false own
          false =
        cost j (minimum j own).1 own false - cost j false own false := by
  classical
  subst s
  have hprevCore : ∀ q, q ≤ 2 - 1 → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q hq).toRankCoreHypotheses
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hnotOld : a ^ n ∉ (⋃ q ≤ 2 - 1, relators n q) := by
    rintro hOld
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨hqs, haq⟩ := Set.mem_iUnion.mp hq
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨by omega, haq⟩⟩)
  have hPeriod : (List.replicate Npow a.toWord).flatten <:+: A.toWord :=
    ⟨L.toWord, R.toWord, hAword.symm⟩
  have haCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans hPeriod⟩
  have hOldGroups (i : Fin N) :
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + 2 *
          a.toWord.length ∨
      L.toWord.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ i).1.length := by
    obtain ⟨hMax, hRoot, _hLength, ⟨Kpow, hFraction⟩, _hLong, _hMeasure⟩ := hData.original_mark i
    exact rank_fractional_boundary_placement_of_no_strict_interior hm hn hbound hs hprevCore
      a (familyRoots ∅ i) A ha haCan hnot hRoot L.toWord R.toWord
      (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 Npow Kpow hNpow hAword hMax
          hFraction (hNoInterior i)
  let initial := L.toWord ++ (List.replicate 4 a.toWord).flatten
  let oldTail := (List.replicate (Npow - 4) a.toWord).flatten ++ R.toWord
  let newTail := (List.replicate 11 a.toWord).flatten ++ endR.toWord
  let common := L.toWord ++ (List.replicate 15 a.toWord).flatten
  have hInitialLength : initial.length = L.toWord.length + 4 * a.toWord.length := by
    simp only [initial, List.length_append, PowerRemainder.length_flatten_replicate]
  have hInitialBounds : L.toWord.length + 2 * a.toWord.length ≤ initial.length ∧
      initial.length ≤ L.toWord.length + 4 * a.toWord.length := by omega
  have hThirteen : 13 * a.toWord.length ≤ (Npow - 2) * a.toWord.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hCommonLength : common.length = L.toWord.length + 15 * a.toWord.length := by
    simp only [common, List.length_append, PowerRemainder.length_flatten_replicate]
  have hSplitPower : (List.replicate Npow a.toWord).flatten =
      (List.replicate 15 a.toWord).flatten ++ (List.replicate (Npow - 15) a.toWord).flatten := by
    rw [← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le hNpow]
  have hAcommon : A.toWord = common ++ ((List.replicate (Npow - 15) a.toWord).flatten ++
      R.toWord) := by
    rw [hAword, hSplitPower]; simp only [common, List.append_assoc]
  have hBcommon : (L * a ^ 15 * endR).toWord = common ++ endR.toWord := hEndWord
  obtain ⟨hMax, hRoot, _hRootLength, ⟨Kpow, hFraction⟩, hLong, _hMeasure⟩ := hData.original_mark j
  obtain ⟨tail, _hCommonCut, _hTailNonempty, _hOldTail, hEndMax⟩ :=
    hMax.in_common_prefix m n hm hn hbound 2 hprevCore A (L * a ^ 15 * endR)
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 common
      ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord) endR.toWord
      hAcommon hBcommon (by omega)
  obtain ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
    otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
    otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
    otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners, otherChoice,
    otherJ, hRun, _hOtherJ, _hOtherJRoot, _hOtherJLength, _hOtherJCost⟩ :=
    exists_canonical_source_run_containing_actual_mark m n hm hn hbound 2 hs triangles hprev
      (L * a ^ 15 * endR) (familyRoots ∅ j) hEndCanonical
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (tail ++ endR.toWord) Kpow hEndMax hRoot hFraction hLong
  have hOtherData := hRun.toRankWinnerComparisonDataHypotheses
  obtain ⟨total, hKN, hjK, hAllEnds, hCutIndexIff⟩ :=
    rank_winner_exists_complete_original_prefix_cut hData initial j (by omega)
  obtain ⟨K, rfl⟩ : ∃ K, total = K + 1 := Nat.exists_eq_succ_of_ne_zero (by omega : total ≠ 0)
  have hAllLeft (i : Fin (K + 1)) :
      (familyOcc ∅ (Fin.castLE hKN i)).1.length + (familyOcc ∅ (Fin.castLE hKN i)).2.1.length <
        L.toWord.length + 2 * a.toWord.length := by
    have hEnd := hAllEnds i
    rcases hOldGroups (Fin.castLE hKN i) with hLeft | hRight
    · exact hLeft
    · omega
  have hMatch (i : Fin (K + 1)) := rank_original_label_value_in_common_prefix
    hData.family hRun.family hm hn hbound hprevCore common
    ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord) endR.toWord
    hAcommon hBcommon (Fin.castLE hKN i) (by have := hAllLeft i; omega)
  have hKM : K + 1 ≤ M := by
    obtain ⟨i, _tail, hValue, _hRest⟩ := hMatch (Fin.last K)
    have hi := i.isLt
    change i.val = K at hValue
    omega
  have hInitialRaw (i : Fin (K + 1)) :
      (otherOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
      (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 ∧
      otherRoots ∅ (Fin.castLE hKM i) = familyRoots ∅ (Fin.castLE hKN i) := by
    obtain ⟨i', _tail, hValue, _hCommon, _hTail, hMark, hRoot, _hLength⟩ := hMatch i
    have hi' : i' = Fin.castLE hKM i := Fin.ext hValue
    rw [hi'] at hMark hRoot
    exact ⟨by rw [hMark], by rw [hMark], hRoot⟩
  have hInitial (i : Fin (K + 1)) :
      (otherOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
      (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1 :=
    ⟨(hInitialRaw i).1, (hInitialRaw i).2.1⟩
  have hAcuts : A.toWord = initial ++ oldTail := by
    rw [hAword]
    dsimp only [initial, oldTail]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate 4 a.toWord).flatten,
      ← List.flatten_append, ← List.replicate_add, Nat.add_sub_of_le (by omega : 4 ≤ Npow)]
  have hBcuts : (L * a ^ 15 * endR).toWord = initial ++ newTail := by
    rw [hEndWord]
    dsimp only [initial, newTail]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate 4 a.toWord).flatten,
      ← List.flatten_append, ← List.replicate_add]
  obtain ⟨lastNew, gap, hLastValue, hCommonCut, hSourceTail, hTargetMark, _hRoot, _hLength⟩ :=
    rank_original_label_value_in_common_prefix hData.family hRun.family hm hn hbound hprevCore
      initial oldTail newTail hAcuts hBcuts (Fin.castLE hKN (Fin.last K))
      (by have := hAllLeft (Fin.last K); omega)
  have hLastNew : lastNew = Fin.castLE hKM (Fin.last K) := Fin.ext hLastValue
  rw [hLastNew] at hTargetMark
  have hGap : ¬∃ letter : Fin m × Bool, gap = List.replicate gap.length letter := by
    rintro ⟨letter, hConstant⟩
    have hInitialFactor : initial = (L.toWord ++ (List.replicate 2 a.toWord).flatten) ++
        a.toWord ++ a.toWord := by
      simp only [initial, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.append_assoc]
    have hGapWord : initial =
        ((familyOcc ∅ (Fin.castLE hKN (Fin.last K))).1 ++
          (familyOcc ∅ (Fin.castLE hKN (Fin.last K))).2.1) ++ gap ++ [] := by
      simpa only [List.append_nil, List.append_assoc] using hCommonCut
    have hGapLength := congrArg List.length hCommonCut
    simp only [List.length_append] at hGapLength
    have hPeriodInGap : a.toWord <:+: gap :=
      isInfix_of_literal_interval_containment initial
        (L.toWord ++ (List.replicate 2 a.toWord).flatten) a.toWord a.toWord
        ((familyOcc ∅ (Fin.castLE hKN (Fin.last K))).1 ++
          (familyOcc ∅ (Fin.castLE hKN (Fin.last K))).2.1) gap [] hInitialFactor hGapWord
        (by
          have := hAllLeft (Fin.last K)
          simp only [List.length_append, PowerRemainder.length_flatten_replicate]
          omega)
        (by simp only [List.length_append, PowerRemainder.length_flatten_replicate]; omega)
    have hShort := constant_run_overlap_lt_period a.toWord a.toWord 1 gap.length letter
      (primitive_word_not_constant_of_pow_absent n 2 (by omega) a ha hnot)
      (by simpa only [List.replicate_one, List.flatten_singleton] using List.infix_refl a.toWord)
      (by rw [← hConstant]; exact hPeriodInGap)
    omega
  have hInitialSigned (i : Fin (K + 1)) :
      (signedOcc ∅ (Fin.castLE hKN i)).1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN i)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM i)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN i) = otherSignedRoots ∅ (Fin.castLE hKM i) := by
    have hOld := (hData.signed.side ∅ (Fin.castLE hKN i)).unprocessed (by simp)
    have hNew := (hRun.signed.side ∅ (Fin.castLE hKM i)).unprocessed (by simp)
    simpa only [hOld.1, hOld.2, hNew.1, hNew.2] using
      ⟨(hInitialRaw i).1.symm, (hInitialRaw i).2.1.symm, (hInitialRaw i).2.2.symm⟩
  have hOldLast := ((hData.signed.side ∅ (Fin.castLE hKN (Fin.last K))).unprocessed (by simp)).1
  have hNewLast := ((hRun.signed.side ∅ (Fin.castLE hKM (Fin.last K))).unprocessed (by simp)).1
  have hCubeFull := rank_two_signed_complete_prefix_cubes hData.signed hRun.signed
    (by
      intro T i hi
      exact (hData.family.stage T).upper_le_n_sub_fortysix
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩))
    hm hn hbound hprev hKN hKM hInitialSigned gap oldTail newTail hGap
    (by simpa only [hOldLast] using hSourceTail)
    (by rw [hNewLast, hTargetMark])
  have hCube (T : Finset (Fin (K + 1))) (i : Fin (K + 1)) := (hCubeFull T).choose_spec.2.2 i
  exact matched_rows_of_two_closed_cuts hData hs hprev hnot hprevCore hapos haCan hOldGroups
    hInitialLength hThirteen hCommonLength hAcommon hBcommon M otherLengths otherCores
    otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight otherSideOcc
    otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
    otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
    otherAllowedRight otherMinimum otherCorners otherChoice otherJ hRun hOtherData K hKN hjK
    hAllEnds hCutIndexIff hMatch hKM hInitial lastNew _hRoot _hLength hCube
where
  matched_rows_of_two_closed_cuts
      (hData : RankWinnerComparisonDataHypotheses m n 2 N A lengths cores coreRoots words
        familyOcc familyRoots familyLeft familyRight
        sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
        cost interacts allowedLeft
        allowedRight minimum corners)
      (hs : 2 ≤ 2) (hprev : ∀ i ≤ 2 - 1, RankConstructionHypotheses m n i triangles)
      (hnot : a ^ n ∉ ⋃ i, ⋃ (_ : i ≤ 2), relators n i)
      (hprevCore : ∀ q ≤ 2 - 1, RankCoreHypotheses m n q triangles) (_ : 0 < a.toWord.length)
      (haCan : IsCyclicallyCanonical n (2 - 1) a)
      (hOldGroups : ∀ (i : Fin N),
        (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + 2 *
        a.toWord.length ∨
          L.toWord.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ i).1.length) :
      let initial : List (Fin m × Bool) := L.toWord ++ (List.replicate 4 a.toWord).flatten
      let common : List (Fin m × Bool) := L.toWord ++ (List.replicate 15 a.toWord).flatten
      ∀ (_ : initial.length = L.toWord.length + 4 * a.toWord.length),
      ∀ (_ : 13 * a.toWord.length ≤ (Npow - 2) * a.toWord.length),
      ∀ (_ : common.length = L.toWord.length + 15 * a.toWord.length),
      ∀ (_ : A.toWord = common ++ ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord)),
      ∀ (_ : (L * a ^ 15 * endR).toWord = common ++ endR.toWord),
      ∀ (M : ℕ),
      ∀ (otherLengths : Fin M → ℕ),
      ∀ (otherCores : Fin M → List (Fin m × Bool)),
      ∀ (otherCoreRoots : Fin M → FreeGroup (Fin m)),
      ∀ (otherWords : Finset (Fin M) → FreeGroup (Fin m)),
      ∀ (otherOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) × List
        (Fin m × Bool)),
      ∀ (otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherLeft : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSideOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool)),
      ∀ (otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherSignedOcc : Finset (Fin M) → Fin M → List (Fin m × Bool) × List (Fin m × Bool) ×
        List (Fin m × Bool)),
      ∀ (otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)),
      ∀ (otherSignedLeft : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)),
      ∀ (otherSideCores : Fin M → Bool → List (Fin m × Bool)),
      ∀ (otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)),
      ∀ (otherCost : Fin M → Bool → Bool → Bool → ℚ),
      ∀ (otherInteracts : Fin M → Fin M → Prop),
      ∀ (otherAllowedLeft : Fin M → Bool → Prop),
      ∀ (otherAllowedRight : Fin M → Bool → Prop),
      ∀ (otherMinimum : Fin M → Bool → Bool × Bool),
      ∀ (otherCorners : Fin M → Bool → Finset (Fin M)),
      ∀ (otherChoice : ℕ → Bool),
      ∀ (otherJ : Fin M),
      ∀ (_ : RankWinnerRunHypotheses m n 2 M (L * a ^ 15 * endR) otherLengths otherCores
        otherCoreRoots otherWords otherOcc
        otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft
        otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
        otherAllowedLeft otherAllowedRight
        otherMinimum otherCorners otherChoice),
      ∀ (_ : RankWinnerComparisonDataHypotheses m n 2 M (L * a ^ 15 * endR) otherLengths
        otherCores otherCoreRoots otherWords
        otherOcc otherRoots otherLeft otherRight otherSideOcc otherSideRoots otherSignedOcc
        otherSignedRoots otherSignedLeft
        otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
        otherAllowedLeft otherAllowedRight
        otherMinimum otherCorners),
      ∀ (K : ℕ),
      ∀ (hKN : K + 1 ≤ N),
      ∀ (_ : (↑j : ℕ) < K + 1),
      ∀ (_ : ∀ (i : Fin (K + 1)),
        (familyOcc ∅ (Fin.castLE hKN i)).1.length + (familyOcc ∅ (Fin.castLE hKN i)).2.1.length
        ≤ initial.length),
      ∀ (_ : ∀ (i : Fin N), (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
        initial.length ↔ (↑i : ℕ) < K + 1),
      ∀ (_ : ∀ (i : Fin (K + 1)),
        ∃ (j : Fin M) (tail : List (Fin m × Bool)),
          (↑j : ℕ) = (↑(Fin.castLE hKN i) : ℕ) ∧
            common = (familyOcc ∅ (Fin.castLE hKN i)).1 ++ (familyOcc ∅ (Fin.castLE hKN i)).2.1
        ++ tail ∧
              (familyOcc ∅ (Fin.castLE hKN i)).2.2 = tail ++ ((List.replicate (Npow - 15)
        a.toWord).flatten ++ R.toWord) ∧
                otherOcc ∅ j =
                    ((familyOcc ∅ (Fin.castLE hKN i)).1, (familyOcc ∅ (Fin.castLE hKN i)).2.1,
        tail ++ endR.toWord) ∧
                  otherRoots ∅ j = familyRoots ∅ (Fin.castLE hKN i) ∧ otherLengths j = lengths
        (Fin.castLE hKN i)),
      ∀ (hKM : K + 1 ≤ M),
      ∀ (_ : ∀ (i : Fin (K + 1)),
        (otherOcc ∅ (Fin.castLE hKM i)).1 = (familyOcc ∅ (Fin.castLE hKN i)).1 ∧
          (otherOcc ∅ (Fin.castLE hKM i)).2.1 = (familyOcc ∅ (Fin.castLE hKN i)).2.1),
      ∀ (lastNew : Fin M),
      ∀ (_ : otherRoots ∅ lastNew = familyRoots ∅ (Fin.castLE hKN (Fin.last K))),
      ∀ (_ : otherLengths lastNew = lengths (Fin.castLE hKN (Fin.last K))),
      ∀ (_ : ∀ (T : Finset (Fin (K + 1))) (i : Fin (K + 1)),
        (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).1 =
            (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)).1 ∧
          (signedOcc (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i)).2.1 =
              (otherSignedOcc (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)).2.1 ∧
            signedRoots (Finset.image (Fin.castLE hKN) T) (Fin.castLE hKN i) =
              otherSignedRoots (Finset.image (Fin.castLE hKM) T) (Fin.castLE hKM i)),
      (RankWinnerObservedMarkedRowsHypotheses m n 2 (L * a ^ 15 * endR) (lengths j)
        (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
          else Finset.univ.filter (fun i : Fin N =>
            (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
        (fun p => allowedLeft j p.1 ∧ allowedRight j p.2)) ∧
      ∃ (M : ℕ) (otherLengths : Fin M → ℕ),
      ∃ otherCores : Fin M → List (Fin m × Bool), ∃ otherCoreRoots : Fin M → FreeGroup (Fin m),
      ∃ otherWords : Finset (Fin M) → FreeGroup (Fin m),
      ∃ otherOcc : Finset (Fin M) → Fin M →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
      ∃ otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
      ∃ otherSideOcc : Finset (Fin M) → Fin M →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
      ∃ otherSignedOcc : Finset (Fin M) → Fin M →
        List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
      ∃ otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
      ∃ otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
      ∃ otherSideCores : Fin M → Bool → List (Fin m × Bool),
      ∃ otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
      ∃ otherCost : Fin M → Bool → Bool → Bool → ℚ,
      ∃ otherInteracts : Fin M → Fin M → Prop,
      ∃ otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop,
      ∃ otherMinimum : Fin M → Bool → Bool × Bool,
      ∃ otherCorners : Fin M → Bool → Finset (Fin M), ∃ otherChoice : ℕ → Bool, ∃ otherJ : Fin M,
        RankWinnerRunHypotheses m n 2 M (L * a ^ 15 * endR)
          otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight
          otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft
              otherSignedRight
          otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
              otherAllowedRight
          otherMinimum otherCorners otherChoice ∧
        lengths j = otherLengths otherJ ∧
        (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 ∧
        familyRoots ∅ j = otherRoots ∅ otherJ ∧
        (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 ∧
        (let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 2 - 1, relators (m := m) n i))
         (f (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ j).1) =
           (f (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
             f (FreeGroup.mk (otherOcc ∅ otherJ).1)) ∧
        (∀ own, cost j (minimum j own).1 own (minimum j own).2 =
          otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum otherJ own).2) ∧
        ∀ own, otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost otherJ false own
            false =
          cost j (minimum j own).1 own false - cost j false own false := by
    classical
    intro initial common hInitialLength hThirteen hCommonLength hAcommon hBcommon M otherLengths
      otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight otherSideOcc
      otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
      otherAllowedRight otherMinimum otherCorners otherChoice otherJ hRun hOtherData K hKN hjK
      hAllEnds hCutIndexIff hMatch hKM hInitial lastNew _hRoot _hLength hCube
    have hOtherCutIndex (i : Fin M)
        (hi : (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length ≤ initial.length) : i.val < (K +
            1) := by
      obtain ⟨i', _tail, hValue, _hCommon, _hTail, hMark, _hRoot, _hLength⟩ :=
        rank_original_label_value_in_common_prefix hRun.family hData.family hm hn hbound hprevCore
          common endR.toWord ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord)
          hBcommon hAcommon i (by omega)
      have hi' : i'.val < (K + 1) := (hCutIndexIff i').mp (by simpa only [hMark] using hi)
      omega
    have hNewGroups (i : Fin M) :
        (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length < L.toWord.length + 2 * a.toWord.length
            ∨
        L.toWord.length + 13 * a.toWord.length < (otherOcc ∅ i).1.length := by
      obtain ⟨hMax', hRoot', _hLength', ⟨Kpow', hFraction'⟩, _hLong',
          _hMeasure'⟩ := hOtherData.original_mark i
      apply rank_fractional_boundary_placement_of_no_strict_interior hm hn hbound hs hprevCore
        a (otherRoots ∅ i) (L * a ^ 15 * endR) ha haCan hnot hRoot'
        L.toWord endR.toWord (otherOcc ∅ i).1 (otherOcc ∅ i).2.1 (otherOcc ∅ i).2.2
        15 Kpow' le_rfl hEndWord hMax' hFraction'
      intro hInside
      obtain ⟨i', _tail, _hValue, _hCommon, _hTail, hMark, _hRoot, _hLength⟩ :=
        rank_original_label_value_in_common_prefix hRun.family hData.family hm hn hbound hprevCore
          common endR.toWord ((List.replicate (Npow - 15) a.toWord).flatten ++ R.toWord)
          hBcommon hAcommon i (by omega)
      apply hNoInterior i'
      have hCopies := Nat.mul_le_mul_right a.toWord.length hNpow
      simpa only [hMark] using (show L.toWord.length < (otherOcc ∅ i).1.length ∧
        (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length < L.toWord.length + Npow *
            a.toWord.length from by omega)
    have hClosedOld (i k : Fin N) (hik : i ⋖ k) (hi : i.val < (K + 1)) (hk : (K + 1) ≤ k.val) :
        ¬interacts i k := by
      have hLeft : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
          L.toWord.length + 2 * a.toWord.length := by
        have hEnd := hAllEnds ⟨i.val, hi⟩
        change (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤ initial.length at hEnd
        rcases hOldGroups i with hLeft | hRight
        · exact hLeft
        · omega
      have hRight : L.toWord.length + (Npow - 2) * a.toWord.length < (familyOcc ∅ k).1.length := by
        rcases hOldGroups k with hLeft | hRight
        · have hIndex := (hCutIndexIff k).mp (by omega)
          omega
        · exact hRight
      exact rank_two_no_essential_interaction_across_foreign_periodic_gap hData.family hData.signed
        hm hn hbound rfl hprev a ha hnot L.toWord R.toWord Npow hNpow hAword
        rankCertificationSequence interacts allowedLeft allowedRight hData.policy i k hik.lt hLeft
            hRight
    have hClosedNew (i k : Fin M) (hik : i ⋖ k) (hi : i.val < (K + 1)) (hk : (K + 1) ≤ k.val) :
        ¬otherInteracts i k := by
      have hLeft : (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length <
          L.toWord.length + 2 * a.toWord.length := by
        have hMatch := hInitial ⟨i.val, hi⟩
        have hEnd := hAllEnds ⟨i.val, hi⟩
        have hNewEnd : (otherOcc ∅ i).1.length + (otherOcc ∅ i).2.1.length ≤ initial.length := by
          change (otherOcc ∅ (Fin.castLE hKM ⟨i.val, hi⟩)).1.length +
            (otherOcc ∅ (Fin.castLE hKM ⟨i.val, hi⟩)).2.1.length ≤ initial.length
          rw [hMatch.1, hMatch.2]
          exact hEnd
        rcases hNewGroups i with hLeft | hRight
        · exact hLeft
        · omega
      have hRight : L.toWord.length + 13 * a.toWord.length < (otherOcc ∅ k).1.length := by
        rcases hNewGroups k with hLeft | hRight
        · have hIndex := hOtherCutIndex k (by omega)
          omega
        · exact hRight
      exact rank_two_no_essential_interaction_across_foreign_periodic_gap hRun.family hRun.signed
        hm hn hbound rfl hprev a ha hnot L.toWord endR.toWord 15 le_rfl hEndWord
        rankCertificationSequence otherInteracts otherAllowedLeft otherAllowedRight hRun.policy i k
            hik.lt hLeft hRight
    let jK : Fin (K + 1) := ⟨j.val, hjK⟩
    have hjCast : Fin.castLE hKN jK = j := Fin.ext rfl
    have hObserved := rank_winner_observed_marked_rows_and_minima_of_matching_closed_prefix hData
      hm hn hbound (by omega) hprevCore otherChoice hRun hKN hKM
      (fun T i => ⟨(hCube T i).2.1, (hCube T i).2.2⟩) jK hClosedOld hClosedNew
    let newJ := Fin.castLE hKM jK
    have hBaseRows := rank_neighbor_rows_eq_of_signed_prefix_cube_with_original_right_bit
      hData.signed hRun.signed hData.tables hRun.tables hKN hKM
      (fun T i => ⟨(hCube T i).2.1, (hCube T i).2.2⟩) jK
    have hPeriodPoint : lengths j = otherLengths newJ := by
      simpa only [hjCast] using hBaseRows.1
    have hEmpty := hCube ∅ jK
    have hOldEmpty := (hData.signed.side ∅ j).unprocessed (by simp)
    have hNewEmpty := (hRun.signed.side ∅ newJ).unprocessed (by simp)
    dsimp only [newJ] at hNewEmpty
    simp only [Finset.image_empty, hjCast, hOldEmpty.1, hOldEmpty.2,
      hNewEmpty.1, hNewEmpty.2] at hEmpty
    have hSingle := hCube {jK} jK
    simp only [Finset.image_singleton, hjCast] at hSingle
    have hRelative :
        let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 2 - 1, relators (m := m) n i))
        (f (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ j).1) =
          (f (FreeGroup.mk (otherSignedOcc {newJ} newJ).1))⁻¹ *
            f (FreeGroup.mk (otherOcc ∅ newJ).1) := by
      dsimp only
      rw [hSingle.1, hEmpty.1]
    have hProfiles :
        (∀ own, cost j (minimum j own).1 own (minimum j own).2 =
          otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2) ∧
        ∀ own, otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
          cost j (minimum j own).1 own false - cost j false own false := by
      simpa only [hjCast] using hObserved.2
    constructor
    · simpa only [hjCast] using hObserved.1
    · exact
        ⟨M, otherLengths, otherCores, otherCoreRoots, otherWords, otherOcc, otherRoots,
        otherLeft, otherRight, otherSideOcc, otherSideRoots, otherSignedOcc, otherSignedRoots,
        otherSignedLeft, otherSignedRight, otherSideCores, otherSideCoreRoots, otherCost,
        otherInteracts, otherAllowedLeft, otherAllowedRight, otherMinimum, otherCorners,
            otherChoice,
        newJ, hRun, hPeriodPoint, hEmpty.2.1, hEmpty.2.2, hSingle.2.1, hRelative,
        hProfiles.1, hProfiles.2⟩

include hData in
/-- The complete no-interior branch. Rank two reuses its nonconstant-gap
geometry; higher ranks reuse the existing current-marker nesting theorem. -/
theorem rank_no_interior_left_periodic_canonical_end_marked_rows_with_baseline
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (s - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n s)
    (hNoInterior : ∀ i : Fin N, ¬(L.toWord.length < (familyOcc ∅ i).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + Npow *
          a.toWord.length))
    (j : Fin N) (hJEnd : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + 2 * a.toWord.length) :
    (RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
      (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
      (fun p => allowedLeft j p.1 ∧ allowedRight j p.2)) ∧
    ∃ (M : ℕ) (otherLengths : Fin M → ℕ),
    ∃ otherCores : Fin M → List (Fin m × Bool), ∃ otherCoreRoots : Fin M → FreeGroup (Fin m),
    ∃ otherWords : Finset (Fin M) → FreeGroup (Fin m),
    ∃ otherOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherLeft otherRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m),
    ∃ otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool),
    ∃ otherSideCores : Fin M → Bool → List (Fin m × Bool),
    ∃ otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m),
    ∃ otherCost : Fin M → Bool → Bool → Bool → ℚ,
    ∃ otherInteracts : Fin M → Fin M → Prop,
    ∃ otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop,
    ∃ otherMinimum : Fin M → Bool → Bool × Bool,
    ∃ otherCorners : Fin M → Bool → Finset (Fin M), ∃ otherChoice : ℕ → Bool, ∃ otherJ : Fin M,
      RankWinnerRunHypotheses m n s M (L * a ^ 15 * endR)
        otherLengths otherCores otherCoreRoots otherWords otherOcc otherRoots otherLeft otherRight
        otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight
        otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
            otherAllowedRight
        otherMinimum otherCorners otherChoice ∧
      lengths j = otherLengths otherJ ∧
      (familyOcc ∅ j).2.1 = (otherOcc ∅ otherJ).2.1 ∧
      familyRoots ∅ j = otherRoots ∅ otherJ ∧
      (signedOcc {j} j).2.1 = (otherSignedOcc {otherJ} otherJ).2.1 ∧
      (let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s - 1, relators (m := m) n i))
       (f (FreeGroup.mk (signedOcc {j} j).1))⁻¹ * f (FreeGroup.mk (familyOcc ∅ j).1) =
         (f (FreeGroup.mk (otherSignedOcc {otherJ} otherJ).1))⁻¹ *
           f (FreeGroup.mk (otherOcc ∅ otherJ).1)) ∧
      (∀ own, cost j (minimum j own).1 own (minimum j own).2 =
        otherCost otherJ (otherMinimum otherJ own).1 own (otherMinimum otherJ own).2) ∧
      ∀ own, otherCost otherJ (otherMinimum otherJ own).1 own false - otherCost otherJ false own
          false =
        cost j (minimum j own).1 own false - cost j false own false := by
  classical
  by_cases hTwo : s = 2
  · exact rank_two_no_interior_left_periodic_canonical_end_marked_rows_with_baseline hData
      hm hn hbound hs hTwo hprev hA a L R endR Npow hNpow ha hnot hAword hEndWord
      hEndCanonical hNoInterior j hJEnd
  have hsThree : 3 ≤ s := by omega
  have hnotOld : a ^ n ∉ (⋃ q ≤ s - 1, relators n q) := by
    rintro hOld
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨hqs, haq⟩ := Set.mem_iUnion.mp hq
    exact hnot (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨by omega, haq⟩⟩)
  have hPeriod : (List.replicate Npow a.toWord).flatten <:+: A.toWord :=
    ⟨L.toWord, R.toWord, hAword.symm⟩
  have haCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans hPeriod⟩
  obtain ⟨c, _hcPrimitive, _hcReduced, hc, hMarker⟩ :=
    exists_rank_relator_cyclicPowerSubword m n hm hn hbound s hsThree
      (hprev (s - 1) le_rfl).toRankCoreHypotheses a ha haCan hnot
  exact rank_no_interior_left_periodic_canonical_end_marked_rows_of_current_marker_with_baseline
      hData
    hm hn hbound hs hprev hA a L R endR Npow hNpow ha hnot hAword hEndWord
    hEndCanonical c hc hMarker hNoInterior j hJEnd

include hData in
/-- Preserve the original marked-row statement. -/
theorem rank_no_interior_left_periodic_canonical_end_marked_rows
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hA : A ∈ canonicalWords n (s - 1))
    (a L R endR : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hAword : A.toWord = L.toWord ++ (List.replicate Npow a.toWord).flatten ++ R.toWord)
    (hEndWord : (L * a ^ 15 * endR).toWord =
      L.toWord ++ (List.replicate 15 a.toWord).flatten ++ endR.toWord)
    (hEndCanonical : L * a ^ 15 * endR ∈ canonicalWords n s)
    (hNoInterior : ∀ i : Fin N, ¬(L.toWord.length < (familyOcc ∅ i).1.length ∧
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < L.toWord.length + Npow *
          a.toWord.length))
    (j : Fin N) (hJEnd : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + 2 * a.toWord.length) :
    RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
      (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
      (fun p => allowedLeft j p.1 ∧ allowedRight j p.2) := by
  exact (rank_no_interior_left_periodic_canonical_end_marked_rows_with_baseline hData hm hn hbound
      hs hprev hA
    a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical hNoInterior j hJEnd).1

end NoInteriorLeftRows

end BurnsideX.Proof
