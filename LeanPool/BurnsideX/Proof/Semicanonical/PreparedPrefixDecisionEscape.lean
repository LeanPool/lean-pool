/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPrefixBoundaryRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationPrefixScanConsequences
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationScanWordUnique
public import LeanPool.BurnsideX.Proof.Semicanonical.ProcessedMeasureRows
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationLocalizedPolicyChains
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerLocalTiedFrameBoundaryCongruence
public import LeanPool.BurnsideX.Proof.Rank.GeometryLeftPeriodicCanonicalEndMarkedRows

/-! # Actual earlier-prefix rows and escaping essential scans at every successor rank

This is the existing checked moving-last proof from the rank-two perimeter,
parameterized by the old rank. The last actual side may extend; only its
START and aligned root agree. No rank-one shape or nonconstant-gap premise
is used by this proof chain. The original rank-two file is unchanged.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem prepared_scan_image_prefix_mask_split_last {ι : Type*} [DecidableEq ι] {K : ℕ}
    (f : Fin (K + 1) → ι) (T : Finset (Fin (K + 1))) :
    T.image f = if Fin.last K ∈ T then
      insert (f (Fin.last K)) ((Finset.univ.filter (fun k : Fin K => k.castSucc ∈ T)).image
        (fun k => f k.castSucc))
      else (Finset.univ.filter (fun k : Fin K => k.castSucc ∈ T)).image (fun k => f k.castSucc)
          := by
  classical
  have hMem (i : ι) : i ∈ T.image f ↔
      (Fin.last K ∈ T ∧ i = f (Fin.last K)) ∨
        i ∈ (Finset.univ.filter (fun k : Fin K => k.castSucc ∈ T)).image (fun k => f k.castSucc)
            := by
    constructor
    · intro hi
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
      by_cases hLast : q = Fin.last K
      · exact Or.inl ⟨by simpa only [hLast] using hq, by rw [hLast]⟩
      · have hqVal : q.val < K := by
          have hqBound := q.isLt
          by_contra hnot
          exact hLast (Fin.ext (by change q.val = K; omega))
        let k : Fin K := ⟨q.val, hqVal⟩
        have hCast : k.castSucc = q := Fin.ext rfl
        exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa only [hCast] using hq⟩, congrArg f hCast⟩)
    · rintro (⟨hLast, rfl⟩ | hImage)
      · exact Finset.mem_image.mpr ⟨Fin.last K, hLast, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hImage
        exact Finset.mem_image.mpr ⟨k.castSucc, (Finset.mem_filter.mp hk).2, rfl⟩
  ext i
  rw [hMem]
  split_ifs with hLast
  · simp only [hLast, true_and, Finset.mem_insert]
  · simp only [hLast, false_and, false_or]

section PreparedPrefixDecisionEscape

variable {m n r N M : ℕ} {A B : FreeGroup (Fin m)}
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
    (hRun : RankWinnerRunHypotheses m n (r + 1) N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (hOtherRun : RankWinnerRunHypotheses m n (r + 1) M B otherLengths otherCores otherCoreRoots
        otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
          otherSignedLeft otherSignedRight
      otherSideCores otherSideCoreRoots otherCost otherInteracts otherAllowedLeft
          otherAllowedRight otherMinimum otherCorners otherChoice)

include hRun in
private theorem rank_prepared_right_context_at_left_mask_from_base
    (base S : Finset (Fin N)) (j : Fin N) (hLeft : ∀ i ∈ S, i < j) :
    (signedOcc (base ∪ S) j).2.2 = (signedOcc base j).2.2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.union_empty]
  | @insert i S hi ih =>
    have hij := hLeft i (Finset.mem_insert_self i S)
    have hRest := ih (fun k hk => hLeft k (Finset.mem_insert_of_mem hk))
    rw [Finset.union_insert]
    by_cases hiBase : i ∈ base ∪ S
    · simpa only [Finset.insert_eq_of_mem hiBase] using hRest
    · exact ((hRun.signed.face (base ∪ S) i hiBase j (ne_of_gt hij)).after_context hij).1.trans
        hRest

include hRun in
private theorem rank_prepared_body_lower_at_left_mask_from_base
    (base S : Finset (Fin N)) (j : Fin N) (hLeft : ∀ i ∈ S, i < j) :
    (signedOcc base j).2.1.length <
      (signedOcc (base ∪ S) j).2.1.length + 31 * lengths j := by
  classical
  let body := fun U : Finset (Fin N) => (signedOcc (base ∪ U) j).2.1
  have hd : 0 < lengths j := hRun.tables.period_pos j
  have hLocal (U : Finset (Fin N)) (_hU : U ⊆ S) (i : Fin N)
      (hi : i ∈ S \ U) (hNot : ¬i ⋖ j) : body (insert i U) = body U := by
    have hij := hLeft i (Finset.mem_sdiff.mp hi).1
    have hNotE : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
      intro hEdge
      rcases (hRun.family.graph i j).mp hEdge with hCover | hCover
      · exact hNot hCover
      · exact lt_asymm hij hCover.lt
    dsimp only [body]
    rw [Finset.union_insert]
    by_cases hiBase : i ∈ base ∪ U
    · rw [Finset.insert_eq_of_mem hiBase]
    · exact ((hRun.signed.face (base ∪ U) i hiBase j (ne_of_gt hij)).noninteracting hNotE).1
  have hStep (i : Fin N) (hi : i ∈ S) (_hCover : i ⋖ j) :
      (body ∅).length < (body {i}).length + 31 * lengths j ∧
        (body {i}).length < (body ∅).length + 31 * lengths j := by
    dsimp only [body]
    rw [Finset.union_empty, Finset.union_singleton]
    by_cases hiBase : i ∈ base
    · rw [Finset.insert_eq_of_mem hiBase]
      constructor <;> omega
    · have hFace := hRun.signed.face base i hiBase j (ne_of_gt (hLeft i hi))
      exact ⟨hFace.length_lower_change, hFace.length_upper_change⟩
  have hBound := finite_single_neighbour_word_diameter (fun i : Fin N => i ⋖ j) S body
    (lengths j) hd (fun i _ k _ hi hk => hi.unique_left hk) hLocal hStep
    ∅ S (Finset.empty_subset _) (Finset.Subset.refl _)
  simpa only [body, Finset.union_empty] using hBound.1

include hRun in
private theorem rank_prepared_earlier_ends_before_moving_guard
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (base selected : Finset (Fin N)) (hDisjoint : Disjoint selected base)
    (j : Fin N) (hBefore : ∀ i ∈ selected, i < j)
    (a c : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n (r + 1))
    (hPeriod : c.toWord.length = lengths j)
    (basePrefix tail ownerLeft ownerRight : List (Fin m × Bool))
    (hBase : (words base).toWord = basePrefix ++ (List.replicate 15 c.toWord).flatten ++ tail)
    (hOwner : (signedOcc base j).2.1 =
      ownerLeft ++ (List.replicate 15 c.toWord).flatten ++ ownerRight)
    (hTail : tail = ownerRight ++ (signedOcc base j).2.2)
    (hReserve : 32 * lengths j ≤ ownerLeft.length)
    (hMarkers : ∀ i ∈ selected, ∃ P between : List (Fin m × Bool),
      (familyOcc base i).2.2 = P ++ (List.replicate 15 a.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail) :
    ∀ S : Finset (Fin N), S ⊆ selected → ∃ outputHead : List (Fin m × Bool),
      (words (base ∪ S)).toWord = outputHead ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      ∀ i ∈ selected, (signedOcc (base ∪ S) i).1.length +
        (signedOcc (base ∪ S) i).2.1.length <
          (outputHead ++ (List.replicate 15 c.toWord).flatten).length := by
  classical
  intro S hS
  obtain ⟨outputHead, hWord⟩ := rank_certification_suffix_guard_at_every_mask_of_markers_from_base
    hm hn hbound (by omega : 0 < r + 1) hprev hRun.family hRun.signed
    base selected hDisjoint a c ha basePrefix tail hBase hMarkers S hS
  have hLeft : ∀ i ∈ S, i < j := fun i hi => hBefore i (hS hi)
  have hRight := rank_prepared_right_context_at_left_mask_from_base
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun base S j hLeft
  have hBody := rank_prepared_body_lower_at_left_mask_from_base
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun base S j hLeft
  have hOwnerLen := congrArg List.length hOwner
  have hOutput := ((isMaximalRankOccurrence_iff n (r + 1) (words (base ∪ S)) _ _ _).mp
    (hRun.signed.side (base ∪ S) j).maximal).2.1
  have hOutputLen := congrArg List.length (hOutput.symm.trans hWord)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate,
    hPeriod, hTail, hRight] at hOwnerLen hOutputLen
  refine ⟨outputHead, hWord, ?_⟩
  intro i hi
  obtain ⟨I, hI⟩ := (hRun.signed.side (base ∪ S) i).fractional
  obtain ⟨J, hJ⟩ := (hRun.signed.side (base ∪ S) j).fractional
  have hEnd := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side (base ∪ S)
      i).maximal).end_le_start_add_sixteen
    m n hm hn hbound (r + 1) (by omega) hprev (words (base ∪ S))
    (signedOcc (base ∪ S) i).1 (signedOcc (base ∪ S) i).2.1 (signedOcc (base ∪ S) i).2.2
    (signedOcc (base ∪ S) j).1 (signedOcc (base ∪ S) j).2.1 (signedOcc (base ∪ S) j).2.2
    (hRun.signed.side (base ∪ S) j).maximal
    (signedRoots (base ∪ S) i) (signedRoots (base ∪ S) j)
    (hRun.signed.side (base ∪ S) i).relator (hRun.signed.side (base ∪ S) j).relator
    I J hI hJ (hRun.signed.ordered (base ∪ S) (hBefore i hi))
  rw [(hRun.signed.side (base ∪ S) j).period_length] at hEnd
  have hEnd' := hEnd.2
  simp only [List.length_append, PowerRemainder.length_flatten_replicate, hPeriod]
  omega

include hRun in
private theorem exists_rank_prepared_initial_unturned_guard
    (j : Fin N) :
    ∃ P tail ownerLeft ownerRight firstPrefix between : List (Fin m × Bool),
      (words ∅).toWord = P ++ (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ tail ∧
      (signedOcc ∅ j).2.1 = ownerLeft ++
        (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ ownerRight ∧
      tail = ownerRight ++ (signedOcc ∅ j).2.2 ∧
      32 * lengths j ≤ ownerLeft.length ∧
      (words ∅).toWord = firstPrefix ++
        (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ between ++
        (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ tail ∧
      (signedOcc ∅ j).1.length + 16 * lengths j ≤ firstPrefix.length ∧
      P = (signedOcc ∅ j).1 ++ (List.replicate 32 (signedRoots ∅ j).toWord).flatten := by
  obtain ⟨K, hPeriod⟩ := (hRun.signed.side ∅ j).fractional
  have hOriginal := ((hRun.signed.side ∅ j).unprocessed (by simp)).1
  have hLong : 78 * (signedRoots ∅ j).toWord.length ≤ (signedOcc ∅ j).2.1.length := by
    simpa only [(hRun.signed.side ∅ j).period_length, hOriginal] using
      (hRun.family.original_bounds j).1
  obtain ⟨right, hBody, _hRightLong⟩ := exists_original_periodic_guard_at_offset
    (signedRoots ∅ j).toWord (signedOcc ∅ j).2.1 K 32 15 31 hPeriod (by simpa using hLong)
  have hSplit : (List.replicate 32 (signedRoots ∅ j).toWord).flatten =
      (List.replicate 16 (signedRoots ∅ j).toWord).flatten ++
        (List.replicate 15 (signedRoots ∅ j).toWord).flatten ++ (signedRoots ∅ j).toWord := by
    conv_lhs => rw [show 32 = (16 + 15) + 1 by omega]
    rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  have hWord := ((isMaximalRankOccurrence_iff n (r + 1) (words ∅) _ _ _).mp
    (hRun.signed.side ∅ j).maximal).2.1
  refine ⟨(signedOcc ∅ j).1 ++ (List.replicate 32 (signedRoots ∅ j).toWord).flatten,
    right ++ (signedOcc ∅ j).2.2,
    (List.replicate 32 (signedRoots ∅ j).toWord).flatten, right,
    (signedOcc ∅ j).1 ++ (List.replicate 16 (signedRoots ∅ j).toWord).flatten,
    (signedRoots ∅ j).toWord, ?_, hBody, rfl, ?_, ?_, ?_, rfl⟩
  · simpa only [hBody, List.append_assoc] using hWord
  · simp only [PowerRemainder.length_flatten_replicate,
      (hRun.signed.side ∅ j).period_length, le_refl]
  · simpa only [hBody, hSplit, List.append_assoc] using hWord
  · simp only [List.length_append, PowerRemainder.length_flatten_replicate,
      (hRun.signed.side ∅ j).period_length, le_refl]

include hRun in
private theorem exists_rank_prepared_initial_processed_guard
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (j : Fin N) :
    ∃ P tail ownerLeft ownerRight firstPrefix between : List (Fin m × Bool),
      (words {j}).toWord = P ++ (List.replicate 15 (signedRoots ∅ j)⁻¹.toWord).flatten ++ tail ∧
      (signedOcc {j} j).2.1 = ownerLeft ++
        (List.replicate 15 (signedRoots ∅ j)⁻¹.toWord).flatten ++ ownerRight ∧
      tail = ownerRight ++ (signedOcc {j} j).2.2 ∧
      32 * lengths j ≤ ownerLeft.length ∧
      (words {j}).toWord = firstPrefix ++
        (List.replicate 15 (signedRoots ∅ j)⁻¹.toWord).flatten ++ between ++
        (List.replicate 15 (signedRoots ∅ j)⁻¹.toWord).flatten ++ tail ∧
      (signedOcc {j} j).1.length + 16 * lengths j ≤ firstPrefix.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk P) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))
          (FreeGroup.mk (signedOcc ∅ j).1 * (signedRoots ∅ j)⁻¹ ^ 47) := by
  classical
  let a := signedRoots ∅ j
  let c := a⁻¹
  let V := (a ^ n)⁻¹ * FreeGroup.mk (signedOcc ∅ j).2.1
  have ha : a ^ n ∈ relators n (r + 1) := (hRun.signed.side ∅ j).relator
  have hc : c ^ n ∈ relators n (r + 1) := by
    simpa only [c, inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hprev (a ^
        n) ha
  have haLen : a.toWord.length = lengths j := (hRun.signed.side ∅ j).period_length
  have hcLen : c.toWord.length = lengths j := by
    simpa only [c, FreeGroup.toWord_inv, FreeGroup.invRev_length] using haLen
  have hOriginal := (hRun.signed.side ∅ j).unprocessed (by simp)
  obtain ⟨K, hPeriod⟩ := (hRun.signed.side ∅ j).fractional
  have hUpper : (signedOcc ∅ j).2.1.length ≤ (n - 123) * a.toWord.length := by
    simpa only [haLen, hOriginal.1] using hRun.original_upper j
  have hLength : (signedOcc ∅ j).2.1.length ≤ n * a.toWord.length :=
    hUpper.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 123))
  obtain ⟨hV, hVsum⟩ := complement_prefix_and_length a
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) a ha).2 n
    (signedOcc ∅ j).2.1 K hPeriod hLength V rfl
  have hV' : V.toWord <+: (List.replicate n c.toWord).flatten := by
    simpa only [c, FreeGroup.toWord_inv] using hV
  have hn123 : n * a.toWord.length =
      (n - 123) * a.toWord.length + 123 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 123 ≤ n)]
  have hVlong : 123 * c.toWord.length ≤ V.toWord.length := by
    simp only [c, FreeGroup.toWord_inv, FreeGroup.invRev_length]
    omega
  obtain ⟨p, d₁, d₂, d₃, e, middle, rawTail, hOld⟩ :=
    hRun.signed.processed_diagram {j} j (by simp)
  have hDiagram : RankComplementDiagramHypotheses m n (r + 1) (signedOcc ∅ j).1 V.toWord
      (words {j}) p d₁ d₂ d₃ e (signedRoots {j} j) middle rawTail (signedOcc {j} j)
        c.toWord.length := by
    simpa only [Finset.erase_singleton, V, a, hOriginal.1, hOriginal.2, hcLen] using hOld
  obtain ⟨x, y, Q, ownerLeft, ownerRight, hRaw, _hMiddle, hx, _hy, hWord,
      hOwner, hLeft, hTail, hReserve, _hReserveRight, hClass, _hEndClass⟩ :=
    rank_complement_diagram_offset_guard m n hm hn hbound (r + 1) (by omega) hprev c hc
      (signedOcc ∅ j).1 V.toWord n 47 15 32 46 hV' (by simpa using hVlong) (by omega)
      (words {j}) p d₁ d₂ d₃ e (signedRoots {j} j) middle rawTail (signedOcc {j} j) hDiagram
  have hD : d₂.toWord <+: V.toWord :=
    ⟨middle ++ e.toWord, by simpa only [List.append_assoc] using hDiagram.raw.symm⟩
  have hDshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound (r + 1) (by omega) hprev c d₂ hc 15 n (IsCanonicalTriangle.free
        hDiagram.triangle).2.1
      d₂.toWord (List.infix_refl _) (hD.isInfix.trans hV'.isInfix)
  have h31 : (List.replicate 31 c.toWord).flatten <+: V.toWord :=
    (flatten_replicate_prefix c.toWord (by omega : 31 ≤ 47)).trans
      ⟨(List.replicate 15 c.toWord).flatten ++ Q, by simpa only [List.append_assoc] using hRaw.symm⟩
  obtain ⟨xBefore, hxBefore⟩ := List.prefix_of_prefix_length_le hD h31 (by
    rw [PowerRemainder.length_flatten_replicate]
    omega)
  have h47 : (List.replicate 47 c.toWord).flatten = (List.replicate 31 c.toWord).flatten ++
      (List.replicate 15 c.toWord).flatten ++ c.toWord := by
    conv_lhs => rw [show 47 = (31 + 15) + 1 by omega]
    rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  have hxSplit : x = xBefore ++ (List.replicate 15 c.toWord).flatten ++ c.toWord := by
    apply List.append_cancel_left (as := d₂.toWord)
    simpa only [← hxBefore, List.append_assoc] using hx.symm.trans h47
  have hxBeforeLen := congrArg List.length hxBefore
  have hStart := hDiagram.contains_start
  simp only [List.length_append, PowerRemainder.length_flatten_replicate, hcLen] at hxBeforeLen
  refine ⟨p.toWord ++ d₃.toWord ++ x, y ++ rawTail, ownerLeft, ownerRight,
    p.toWord ++ d₃.toWord ++ xBefore, c.toWord, hWord, hOwner, hTail,
    (by simpa only [hcLen] using hReserve.le), ?_, ?_, hClass⟩
  · simpa only [hxSplit, List.append_assoc] using hWord
  · simp only [List.length_append]
    rw [hcLen] at hDshort
    omega

include hRun in
private theorem exists_rank_prepared_guard_profiles_inside_last_side
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (j : Fin N) (own : Bool) (selected : Finset (Fin N))
    (hBefore : ∀ i ∈ selected, i < j) :
    let c := if own then (signedRoots ∅ j)⁻¹ else signedRoots ∅ j
    let base : Finset (Fin N) := if own then {j} else ∅
    ∃ P tail : List (Fin m × Bool),
      (words base).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk P) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))
          (FreeGroup.mk (signedOcc ∅ j).1 * c ^ (if own then 47 else 32)) ∧
      ∀ S : Finset (Fin N), S ⊆ selected → ∃ Q : List (Fin m × Bool),
        (words (base ∪ S)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
        ∀ i ∈ selected, (signedOcc (base ∪ S) i).1.length + (signedOcc (base ∪ S) i).2.1.length <
          (Q ++ (List.replicate 15 c.toWord).flatten).length := by
  classical
  let c := if own then (signedRoots ∅ j)⁻¹ else signedRoots ∅ j
  let base : Finset (Fin N) := if own then {j} else ∅
  have hPeriod : c.toWord.length = lengths j := by
    cases own <;> simpa only [c, Bool.false_eq_true, ite_false, ite_true,
      FreeGroup.toWord_inv, FreeGroup.invRev_length] using (hRun.signed.side ∅ j).period_length
  have hc : c ^ n ∈ relators n (r + 1) := by
    cases own
    · exact (hRun.signed.side ∅ j).relator
    · simpa only [c, ite_true, inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega)
        hprev ((signedRoots ∅ j) ^ n) (hRun.signed.side ∅ j).relator
  have hDisjoint : Disjoint selected base := by
    apply Finset.disjoint_left.mpr
    intro i hi hiBase
    cases own
    · simp only [base, Bool.false_eq_true, ite_false, Finset.notMem_empty] at hiBase
    · have hij : i = j := by simpa only [base, ite_true, Finset.mem_singleton] using hiBase
      exact (ne_of_lt (hBefore i hi)) hij
  have hData : ∃ P tail ownerLeft ownerRight firstPrefix between : List (Fin m × Bool),
      (words base).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      (signedOcc base j).2.1 = ownerLeft ++ (List.replicate 15 c.toWord).flatten ++ ownerRight ∧
      tail = ownerRight ++ (signedOcc base j).2.2 ∧
      32 * lengths j ≤ ownerLeft.length ∧
      (words base).toWord = firstPrefix ++ (List.replicate 15 c.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail ∧
      (signedOcc base j).1.length + 16 * lengths j ≤ firstPrefix.length ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (FreeGroup.mk P) =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))
          (FreeGroup.mk (signedOcc ∅ j).1 * c ^ (if own then 47 else 32)) := by
    cases own
    · obtain ⟨P, tail, ownerLeft, ownerRight, firstPrefix, between, hWord, hOwner, hTail,
        hReserve, hFirstWord, hFirstStart, hP⟩ := exists_rank_prepared_initial_unturned_guard
          lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc
              sideRoots
          signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
          allowedLeft allowedRight minimum corners choice hRun j
      refine ⟨P, tail, ownerLeft, ownerRight, firstPrefix, between,
        hWord, hOwner, hTail, hReserve, hFirstWord, hFirstStart, ?_⟩
      simp only [hP, c, Bool.false_eq_true, ite_false,
        ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
    · simpa only [c, base, ite_true] using exists_rank_prepared_initial_processed_guard
        lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
        signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
        allowedLeft allowedRight minimum corners choice hRun hm hn hbound hprev j
  obtain ⟨P, tail, ownerLeft, ownerRight, firstPrefix, between, hWord, hOwner, hTail,
      hReserve, hFirstWord, hFirstStart, hClass⟩ := hData
  have hMarkers : ∀ i ∈ selected, ∃ before between : List (Fin m × Bool),
      (familyOcc base i).2.2 = before ++ (List.replicate 15 c.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail := by
    intro i hi
    have hiBase : i ∉ base := fun hiBase => Finset.disjoint_left.mp hDisjoint hi hiBase
    have hOriginal := ((hRun.signed.side base i).unprocessed hiBase).1
    obtain ⟨I, hI⟩ := (hRun.signed.side base i).fractional
    obtain ⟨J, hJ⟩ := (hRun.signed.side base j).fractional
    have hEnd := (show IsMaximalRankOccurrence _ _ _ _ _ _ from (hRun.signed.side base
        i).maximal).end_le_start_add_sixteen
      m n hm hn hbound (r + 1) (by omega) hprev (words base)
      (signedOcc base i).1 (signedOcc base i).2.1 (signedOcc base i).2.2
      (signedOcc base j).1 (signedOcc base j).2.1 (signedOcc base j).2.2
      (hRun.signed.side base j).maximal
      (signedRoots base i) (signedRoots base j)
      (hRun.signed.side base i).relator (hRun.signed.side base j).relator
      I J hI hJ (hRun.signed.ordered base (hBefore i hi))
    rw [(hRun.signed.side base j).period_length] at hEnd
    have hCurrentWord := ((isMaximalRankOccurrence_iff n (r + 1) (words base) _ _ _).mp
      (hRun.signed.side base i).maximal).2.1
    have hFirstCut : firstPrefix ++ ((List.replicate 15 c.toWord).flatten ++ between ++
        (List.replicate 15 c.toWord).flatten ++ tail) =
        (signedOcc base i).1 ++ (signedOcc base i).2.1 ++ (signedOcc base i).2.2 := by
      simpa only [List.append_assoc] using hFirstWord.symm.trans hCurrentWord
    obtain ⟨before, hBeforeWord⟩ := exists_tail_cut_after_prefix_boundary firstPrefix
      ((List.replicate 15 c.toWord).flatten ++ between ++ (List.replicate 15 c.toWord).flatten ++
          tail)
      (signedOcc base i).1 (signedOcc base i).2.1 (signedOcc base i).2.2
      hFirstCut (hEnd.2.trans hFirstStart)
    exact ⟨before, between, by simpa only [hOriginal, List.append_assoc] using hBeforeWord⟩
  exact ⟨P, tail, hWord, hClass, rank_prepared_earlier_ends_before_moving_guard
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun hm hn hbound hprev base selected hDisjoint
    j hBefore c c hc hPeriod P tail ownerLeft ownerRight hWord hOwner hTail hReserve hMarkers⟩

include hRun hOtherRun in
theorem rank_prepared_signed_earlier_prefix_cubes_at_last_bit
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    {K : ℕ} (f : Fin K → Fin N) (g : Fin K → Fin M)
    (hf : StrictMono f) (hg : StrictMono g) (j : Fin N) (otherJ : Fin M)
    (hBefore : ∀ k, f k < j) (hOtherBefore : ∀ k, g k < otherJ)
    (hOwner : (signedOcc ∅ j).1 = (otherSignedOcc ∅ otherJ).1 ∧
      signedRoots ∅ j = otherSignedRoots ∅ otherJ)
    (hInitial : ∀ k, (signedOcc ∅ (f k)).1 = (otherSignedOcc ∅ (g k)).1 ∧
      (signedOcc ∅ (f k)).2.1 = (otherSignedOcc ∅ (g k)).2.1 ∧
      signedRoots ∅ (f k) = otherSignedRoots ∅ (g k)) :
    ∀ own : Bool, ∃ tail otherTail : List (Fin m × Bool),
      let c := if own then (signedRoots ∅ j)⁻¹ else signedRoots ∅ j
      let base : Finset (Fin N) := if own then {j} else ∅
      let otherBase : Finset (Fin M) := if own then {otherJ} else ∅
      ∀ T : Finset (Fin K), ∃ Q : List (Fin m × Bool),
        (words (T.image f ∪ base)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
        (otherWords (T.image g ∪ otherBase)).toWord = Q ++
          (List.replicate 15 c.toWord).flatten ++ otherTail ∧
        (∀ k, (signedOcc (T.image f ∪ base) (f k)).1.length +
          (signedOcc (T.image f ∪ base) (f k)).2.1.length <
            (Q ++ (List.replicate 15 c.toWord).flatten).length) ∧
        ∀ k, (signedOcc (T.image f ∪ base) (f k)).1 =
            (otherSignedOcc (T.image g ∪ otherBase) (g k)).1 ∧
          (signedOcc (T.image f ∪ base) (f k)).2.1 =
            (otherSignedOcc (T.image g ∪ otherBase) (g k)).2.1 ∧
          signedRoots (T.image f ∪ base) (f k) = otherSignedRoots (T.image g ∪ otherBase)
              (g k) := by
  classical
  intro own
  let base : Finset (Fin N) := if own then {j} else ∅
  let otherBase : Finset (Fin M) := if own then {otherJ} else ∅
  let c := if own then (signedRoots ∅ j)⁻¹ else signedRoots ∅ j
  let selected := Finset.univ.image f
  let otherSelected := Finset.univ.image g
  have hSelectedBefore : ∀ i ∈ selected, i < j := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hBefore k
  have hOtherSelectedBefore : ∀ i ∈ otherSelected, i < otherJ := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hOtherBefore k
  obtain ⟨P, tail, hWord, hClass, hProfiles⟩ := exists_rank_prepared_guard_profiles_inside_last_side
    lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
    allowedLeft allowedRight minimum corners choice hRun hm hn hbound hprev j own selected
        hSelectedBefore
  obtain ⟨otherP, otherTail, hOtherWord, hOtherClass, hOtherProfiles⟩ :=
    exists_rank_prepared_guard_profiles_inside_last_side
      otherLengths otherCores otherCoreRoots otherWords otherFamilyOcc otherFamilyRoots
      otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots otherCost otherInteracts
      otherAllowedLeft otherAllowedRight otherMinimum otherCorners otherChoice hOtherRun
      hm hn hbound hprev otherJ own otherSelected hOtherSelectedBefore
  rw [← hOwner.2] at hOtherWord hOtherProfiles
  rw [← hOwner.1, ← hOwner.2] at hOtherClass
  change (words base).toWord = P ++ (List.replicate 15 c.toWord).flatten ++ tail at hWord
  change (otherWords otherBase).toWord = otherP ++ (List.replicate 15 c.toWord).flatten ++
      otherTail at hOtherWord
  change ∀ S : Finset (Fin N), S ⊆ selected → ∃ Q : List (Fin m × Bool),
    (words (base ∪ S)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ tail ∧
      ∀ i ∈ selected, (signedOcc (base ∪ S) i).1.length + (signedOcc (base ∪ S) i).2.1.length <
        (Q ++ (List.replicate 15 c.toWord).flatten).length at hProfiles
  change ∀ S : Finset (Fin M), S ⊆ otherSelected → ∃ Q : List (Fin m × Bool),
    (otherWords (otherBase ∪ S)).toWord = Q ++ (List.replicate 15 c.toWord).flatten ++ otherTail ∧
      ∀ i ∈ otherSelected, (otherSignedOcc (otherBase ∪ S) i).1.length +
        (otherSignedOcc (otherBase ∪ S) i).2.1.length <
          (Q ++ (List.replicate 15 c.toWord).flatten).length at hOtherProfiles
  have hc : c ^ n ∈ relators n (r + 1) := by
    cases own
    · exact (hRun.signed.side ∅ j).relator
    · simpa only [c, ite_true, inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega)
        hprev ((signedRoots ∅ j) ^ n) (hRun.signed.side ∅ j).relator
  have hPrim := (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) c hc).1
  have hNot := relator_not_mem_earlier_of_definition n (r + 1) (by omega) (by omega) (c ^ n) hc
  have hP : P = otherP := literal_prefix_eq_at_one_canonical_guard_of_class_eq (hprev r le_rfl)
    c hPrim hNot (words base) (otherWords otherBase)
    (hRun.signed.side base j).canonical (hOtherRun.signed.side otherBase otherJ).canonical
    P tail otherP otherTail hWord hOtherWord (hClass.trans hOtherClass.symm)
  subst otherP
  have hSelected (T : Finset (Fin K)) : T.image f ⊆ selected := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hOtherSelected (T : Finset (Fin K)) : T.image g ⊆ otherSelected := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hInside (T : Finset (Fin K)) (Q : List (Fin m × Bool))
      (hQ : (words (T.image f ∪ base)).toWord = Q ++
        (List.replicate 15 c.toWord).flatten ++ tail) (k : Fin K) :
      (signedOcc (T.image f ∪ base) (f k)).1.length +
        (signedOcc (T.image f ∪ base) (f k)).2.1.length <
          (Q ++ (List.replicate 15 c.toWord).flatten).length := by
    obtain ⟨Q₀, hQ₀, hEnds⟩ := hProfiles (T.image f) (hSelected T)
    have hQ₀' : (words (T.image f ∪ base)).toWord =
        Q₀ ++ (List.replicate 15 c.toWord).flatten ++ tail := by
      simpa only [Finset.union_comm base (T.image f)] using hQ₀
    have hQeq : Q₀ = Q := by
      apply List.append_cancel_right (bs := (List.replicate 15 c.toWord).flatten)
      apply List.append_cancel_right (bs := tail)
      simpa only [List.append_assoc] using hQ₀'.symm.trans hQ
    have hEnd := hEnds (f k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    simpa only [hQeq, Finset.union_comm base (T.image f)] using hEnd
  have hInitialBase : ∀ k, (signedOcc base (f k)).1 = (otherSignedOcc otherBase (g k)).1 ∧
      (signedOcc base (f k)).2.1 = (otherSignedOcc otherBase (g k)).2.1 ∧
      signedRoots base (f k) = otherSignedRoots otherBase (g k) := by
    by_cases hOwn : own = true
    · intro k
      have hFace := hRun.signed.face ∅ j (by simp) (f k) (ne_of_lt (hBefore k))
      have hOtherFace := hOtherRun.signed.face ∅ otherJ (by simp) (g k) (ne_of_lt (hOtherBefore k))
      have hLeft : (signedOcc base (f k)).1 = (otherSignedOcc otherBase (g k)).1 := by
        simpa only [base, otherBase, hOwn, ite_true, Finset.insert_empty] using
            (hFace.before_context (hBefore k)).1.trans
          ((hInitial k).1.trans (hOtherFace.before_context (hOtherBefore k)).1.symm)
      have hEnd : (signedOcc base (f k)).1.length + (signedOcc base (f k)).2.1.length <
          (P ++ (List.replicate 15 c.toWord).flatten).length := by
        have hEmptyWord : (words ((∅ : Finset (Fin K)).image f ∪ base)).toWord =
            P ++ (List.replicate 15 c.toWord).flatten ++ tail := by
          simpa only [Finset.image_empty, Finset.empty_union] using hWord
        simpa only [Finset.image_empty, Finset.empty_union] using hInside ∅ P hEmptyWord k
      obtain ⟨nextTail, _, _, _, hTransferred⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
          (hRun.signed.side base (f k)).maximal).in_common_prefix
        m n hm hn hbound (r + 1) hprev (words base) (otherWords otherBase)
        (signedOcc base (f k)).1 (signedOcc base (f k)).2.1 (signedOcc base (f k)).2.2
        (P ++ (List.replicate 15 c.toWord).flatten) tail otherTail
        (by simpa only [List.append_assoc] using hWord)
        (by simpa only [List.append_assoc] using hOtherWord) hEnd
      obtain ⟨I, hI⟩ := (hRun.signed.side base (f k)).fractional
      obtain ⟨J, hJ⟩ := (hOtherRun.signed.side otherBase (g k)).fractional
      have hData := maximal_rank_occurrence_data_eq_of_common_context n (r + 1) (by omega)
          (by omega)
        (otherWords otherBase)
        ((signedOcc base (f k)).1, (signedOcc base (f k)).2.1, nextTail ++ otherTail)
        (otherSignedOcc otherBase (g k)) (signedRoots base (f k)) (otherSignedRoots otherBase (g k))
        I J hTransferred (hOtherRun.signed.side otherBase (g k)).maximal
        (hRun.signed.side base (f k)).relator (hOtherRun.signed.side otherBase (g k)).relator
        hI hJ (by simpa only [(hRun.signed.side base (f k)).period_length] using
          (hRun.signed.side base (f k)).lower) (Or.inl hLeft)
      exact ⟨congrArg (fun o => o.1) hData.1, congrArg (fun o => o.2.1) hData.1, hData.2⟩
    · simpa only [base, otherBase, hOwn, Bool.false_eq_true, ite_false] using hInitial
  have hUpper (T : Finset (Fin N)) (i : Fin N) (hi : i ∉ T) :
      (familyOcc T i).2.1.length ≤ (n - 46) * (familyRoots T i).toWord.length := by
    have hActive : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    simpa only [(hRun.family.stage T).period_length i hActive] using
      (hRun.family.stage T).upper_le_n_sub_fortysix hActive
  have hBaseDisjoint (k : Fin K) : f k ∉ base := by
    cases own
    · exact Finset.notMem_empty _
    · simpa only [base, ite_true, Finset.mem_singleton] using ne_of_lt (hBefore k)
  have hOtherBaseDisjoint (k : Fin K) : g k ∉ otherBase := by
    cases own
    · exact Finset.notMem_empty _
    · simpa only [otherBase, ite_true, Finset.mem_singleton] using ne_of_lt (hOtherBefore k)
  refine ⟨tail, otherTail, ?_⟩
  dsimp only
  intro T
  obtain ⟨Q, hQ, hOtherQ, hData⟩ := rank_signed_prefix_cubes_eq_of_guarded_suffixes_at_bases
    hRun.signed hOtherRun.signed hUpper hm hn hbound (by omega : 0 < r + 1) hprev
    f g hf hg base otherBase hBaseDisjoint hOtherBaseDisjoint c hPrim hNot tail otherTail
    (fun U => by obtain ⟨Q, hQ, _⟩ := hProfiles (U.image f) (hSelected U)
                 exact ⟨Q, by simpa only [Finset.union_comm base (U.image f)] using hQ⟩)
    (fun U => by obtain ⟨Q, hQ, _⟩ := hOtherProfiles (U.image g) (hOtherSelected U)
                 exact ⟨Q, by simpa only [Finset.union_comm otherBase (U.image g)] using hQ⟩)
    hInside P hWord hOtherWord hInitialBase T
  exact ⟨Q, hQ, hOtherQ, hInside T Q hQ, hData⟩

include hRun hOtherRun in
theorem rank_prepared_all_neighbor_cost_rows_before_last_of_initial_matching
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    {K : ℕ} (hKN : K + 1 ≤ N) (hKM : K + 1 ≤ M)
    (hOwner : (signedOcc ∅ (Fin.castLE hKN (Fin.last K))).1 =
        (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).1 ∧
      signedRoots ∅ (Fin.castLE hKN (Fin.last K)) = otherSignedRoots ∅ (Fin.castLE hKM (Fin.last
          K)))
    (hInitial : ∀ q : Fin K,
      (signedOcc ∅ (Fin.castLE hKN q.castSucc)).1 = (otherSignedOcc ∅ (Fin.castLE hKM
          q.castSucc)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN q.castSucc)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM
          q.castSucc)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN q.castSucc) = otherSignedRoots ∅ (Fin.castLE hKM q.castSucc)) :
    ∀ q : Fin K, ∀ l own right : Bool,
      otherCost (Fin.castLE hKM q.castSucc) l own right =
        cost (Fin.castLE hKN q.castSucc) l own right := by
  classical
  let f : Fin K → Fin N := fun q => Fin.castLE hKN q.castSucc
  let g : Fin K → Fin M := fun q => Fin.castLE hKM q.castSucc
  have hf : StrictMono f := by intro i j hij; exact hij
  have hg : StrictMono g := by intro i j hij; exact hij
  have hBefore (q : Fin K) : f q < Fin.castLE hKN (Fin.last K) := q.isLt
  have hOtherBefore (q : Fin K) : g q < Fin.castLE hKM (Fin.last K) := q.isLt
  have hMoving := rank_prepared_signed_earlier_prefix_cubes_at_last_bit
    (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
    (hprev := hprev) (f := f) (g := g) (hf := hf) (hg := hg)
    (j := Fin.castLE hKN (Fin.last K)) (otherJ := Fin.castLE hKM (Fin.last K))
    (hBefore := hBefore) (hOtherBefore := hOtherBefore) (hOwner := hOwner) (hInitial := hInitial)
  intro q l own right
  have hCube (T : Finset (Fin (K + 1))) :
      (signedOcc (T.image (Fin.castLE hKN)) (Fin.castLE hKN q.castSucc)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hKM)) (Fin.castLE hKM q.castSucc)).2.1 ∧
      signedRoots (T.image (Fin.castLE hKN)) (Fin.castLE hKN q.castSucc) =
        otherSignedRoots (T.image (Fin.castLE hKM)) (Fin.castLE hKM q.castSucc) := by
    let U := Finset.univ.filter (fun k : Fin K => k.castSucc ∈ T)
    let turnLast := if Fin.last K ∈ T then true else false
    obtain ⟨tail, otherTail, hAtMask⟩ := hMoving turnLast
    obtain ⟨Q, _hWord, _hOtherWord, _hEnds, hData⟩ := hAtMask U
    have hMaskOld : U.image f ∪ (if turnLast then {Fin.castLE hKN (Fin.last K)} else ∅) =
        T.image (Fin.castLE hKN) := by
      rw [prepared_scan_image_prefix_mask_split_last]
      by_cases hLast : Fin.last K ∈ T <;>
        simp only [turnLast, U, f, hLast, ite_true, ite_false, Bool.false_eq_true,
          Finset.union_empty, Finset.union_singleton]
    have hMaskNew : U.image g ∪ (if turnLast then {Fin.castLE hKM (Fin.last K)} else ∅) =
        T.image (Fin.castLE hKM) := by
      rw [prepared_scan_image_prefix_mask_split_last]
      by_cases hLast : Fin.last K ∈ T <;>
        simp only [turnLast, U, g, hLast, ite_true, ite_false, Bool.false_eq_true,
          Finset.union_empty, Finset.union_singleton]
    have hCentral := hData q
    simpa only [hMaskOld, hMaskNew, f, g] using hCentral.2
  have hRows := rank_neighbor_rows_eq_of_signed_prefix_cube_at_label
    hRun.signed hOtherRun.signed hRun.tables hOtherRun.tables hKN hKM
    q.castSucc (by have := q.isLt; change q.val + 1 < K + 1; omega) hCube
  exact (hRows.2 own (l, right)).2

include hRun hOtherRun in
theorem exists_prepared_matching_right_admissible_value_or_essential_scan_escape
    {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hRows : ∀ k : Fin K, k.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM k) l own q = cost (Fin.castLE hKN k) l own q)
    (j : Fin K) (hNext : j.val + 1 < K) (l own bit : Bool)
    (hAllowed : allowedRight (Fin.castLE hKN j) bit) :
    (∃ bit', otherAllowedRight (Fin.castLE hKM j) bit' ∧
      otherCost (Fin.castLE hKM j) l own bit' = cost (Fin.castLE hKN j) l own bit) ∨
    (∃ (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n (r + 1) N lengths words signedOcc
          signedRoots
        j.val t ha bit (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
            else 0)
        g mask W,
      (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
      ((signedOcc mask ⟨j.val + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨j.val + t, hScan.end_bound⟩ : ℚ) ≤
          (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence t then 31 else 0) ∧
      K ≤ j.val + t + 1 ∧
      ∀ next : Fin M, Fin.castLE hKM j ⋖ next → otherInteracts (Fin.castLE hKM j) next) := by
  classical
  let oldJ := Fin.castLE hKN j
  let newJ := Fin.castLE hKM j
  have ha : j.val + 1 < N := lt_of_lt_of_le hNext hKN
  have hb : j.val + 1 < M := lt_of_lt_of_le hNext hKM
  let oldNext : Fin N := ⟨j.val + 1, ha⟩
  let newNext : Fin M := ⟨j.val + 1, hb⟩
  have hOldCover : oldJ ⋖ oldNext := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hNewCover : newJ ⋖ newNext := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hOldRows := rank_winner_certified_irrelevant_rows hRun.signed hRun.tables hRun.policy
  have hNewRows := rank_winner_certified_irrelevant_rows hOtherRun.signed hOtherRun.tables
      hOtherRun.policy
  let pick := (otherMinimum newJ own).2
  have hPick : otherAllowedRight newJ pick := (hOtherRun.minimum_allowed newJ own).2
  have hRow (left side next : Bool) : otherCost newJ left side next = cost oldJ left side next :=
    hRows j hNext left side next
  by_cases hNewEssential : otherInteracts newJ newNext
  · rcases (hRun.policy.right oldJ bit).mp hAllowed with
        hNone | ⟨_hFalse, hNo⟩ | ⟨ha', t, g, mask, W, hScan, hEssential, hLow⟩
    · exact False.elim (hNone oldNext hOldCover)
    · have hFlat : ∀ left side next, cost oldJ left side next = cost oldJ left side false := by
        apply hOldRows.2 oldJ
        intro k hk
        exact hNo k hk
      refine Or.inl ⟨pick, hPick, ?_⟩
      exact (hRow l own pick).trans ((hFlat l own pick).trans (hFlat l own bit).symm)
    · by_cases hInside : j.val + t + 1 < K
      · obtain ⟨g', mask', W', hTargetScan, _hChoices, hTerminal⟩ :=
          exists_rank_certification_scan_on_matching_row_window_of_rows
            hRun.tables hOtherRun.signed hOtherRun.tables j.val j.val t ha' hb bit
            (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
            g mask W hScan (by omega)
            (fun q hq hqt left side next => by
              let k : Fin K := ⟨j.val + q, by omega⟩
              exact hRows k (by change j.val + q + 1 < K; omega) left side next)
        have hTargetEdges := rank_certification_scan_essential_edges_of_initial_edge
          hOtherRun.tables otherInteracts
          (fun i k hik hNot => hNewRows.2 i (fun next hNext => by
            have hEq : next = k := hNext.unique_right hik
            simpa only [hEq] using hNot)) newJ hTargetScan
          (fun next hCover => by
            have hEq : next = newNext := hCover.unique_right hNewCover
            simpa only [hEq] using hNewEssential)
        have hTargetAllowed : otherAllowedRight newJ bit := by
          apply (hOtherRun.policy.right newJ bit).mpr
          exact Or.inr (Or.inr ⟨hb, t, g', mask', W', hTargetScan, hTargetEdges,
              hTerminal.trans_le hLow⟩)
        exact Or.inl ⟨bit, hTargetAllowed, hRow l own bit⟩
      · refine Or.inr ⟨ha', t, g, mask, W, hScan, hEssential, hLow, by omega, ?_⟩
        intro next hCover
        have hEq : next = newNext := hCover.unique_right hNewCover
        simpa only [hEq] using hNewEssential
  · have hFlat : ∀ left side next, otherCost newJ left side next = otherCost newJ left side
      false := by
      apply hNewRows.2 newJ
      intro k hk
      have hEq : k = newNext := hk.unique_right hNewCover
      simpa only [hEq] using hNewEssential
    exact Or.inl ⟨pick, hPick, (hFlat l own pick).trans ((hFlat l own bit).symm.trans (hRow l own
        bit))⟩

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    {K : ℕ} (hKN : K ≤ N) (hKM : K ≤ M)
    (hRows : ∀ k : Fin K, k.val + 1 < K → ∀ l own q,
      otherCost (Fin.castLE hKM k) l own q = cost (Fin.castLE hKN k) l own q)
    (j : Fin K) (hNext : j.val + 1 < K)
    (hLeft : ∀ bit, allowedLeft (Fin.castLE hKN j) bit ↔
      otherAllowedLeft (Fin.castLE hKM j) bit)
    (hBase : (familyOcc ∅ (Fin.castLE hKN j)).1 =
        (otherFamilyOcc ∅ (Fin.castLE hKM j)).1 ∧
      (familyOcc ∅ (Fin.castLE hKN j)).2.1 =
        (otherFamilyOcc ∅ (Fin.castLE hKM j)).2.1 ∧
      familyRoots ∅ (Fin.castLE hKN j) = otherFamilyRoots ∅ (Fin.castLE hKM j))
    (common tailOld tailNew : List (Fin m × Bool))
    (hOldWord : (words {Fin.castLE hKN j}).toWord = common ++ tailOld)
    (hNewWord : (otherWords {Fin.castLE hKM j}).toWord = common ++ tailNew)
    (hInside : (signedOcc {Fin.castLE hKN j} (Fin.castLE hKN j)).1.length +
      (signedOcc {Fin.castLE hKN j} (Fin.castLE hKN j)).2.1.length < common.length)
    (hDistinct : choice j.val ≠ otherChoice j.val)

include hRun hOtherRun hm hn hbound hr hprev hKN hKM hRows j hNext hLeft hBase common tailOld
    tailNew hOldWord hNewWord hInside hDistinct in
theorem exists_rank_prepared_essential_scan_escape_of_distinct_prefix_winner_values :
    (∃ (own : Bool) (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n (r + 1) N lengths words signedOcc
          signedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
            else 0)
        g mask W,
      (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
      ((signedOcc mask ⟨j.val + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨j.val + t, hScan.end_bound⟩ : ℚ) ≤
          (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence t then 31 else 0) ∧
      K ≤ j.val + t + 1 ∧
      (∀ next : Fin M, Fin.castLE hKM j ⋖ next → otherInteracts (Fin.castLE hKM j) next) ∧
      ∀ (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) (T : Finset (Fin N)),
        78 * (signedRoots T ⟨j.val + q, by have := hScan.end_bound; omega⟩).toWord.length ≤
          (signedOcc T ⟨j.val + q, by have := hScan.end_bound; omega⟩).2.1.length) ∨
    (∃ (own : Bool) (ha : j.val + 1 < M) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin M)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n (r + 1) M otherLengths otherWords
        otherSignedOcc otherSignedRoots j.val t ha own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
        g mask W,
      (∀ i k : Fin M, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → otherInteracts i k) ∧
      ((otherSignedOcc mask ⟨j.val + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (otherLengths ⟨j.val + t, hScan.end_bound⟩ : ℚ) ≤
          (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence t then 31 else 0) ∧
      K ≤ j.val + t + 1 ∧
      (∀ next : Fin N, Fin.castLE hKN j ⋖ next → interacts (Fin.castLE hKN j) next) ∧
      ∀ (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) (T : Finset (Fin M)),
        78 * (otherSignedRoots T ⟨j.val + q, by have := hScan.end_bound; omega⟩).toWord.length ≤
          (otherSignedOcc T ⟨j.val + q, by have := hScan.end_bound; omega⟩).2.1.length) := by
  classical
  let oldJ := Fin.castLE hKN j
  let newJ := Fin.castLE hKM j
  have hcores : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hRow (left own next : Bool) : otherCost newJ left own next = cost oldJ left own next :=
    hRows j hNext left own next
  by_contra hNot
  have hForward (left own bit : Bool) (hAllowed : allowedRight oldJ bit) :
      ∃ bit', otherAllowedRight newJ bit' ∧ otherCost newJ left own bit' = cost oldJ left own
          bit := by
    rcases exists_prepared_matching_right_admissible_value_or_essential_scan_escape
      (hRun := hRun) (hOtherRun := hOtherRun) (hKN := hKN) (hKM := hKM) (hRows := hRows)
      (j := j) (hNext := hNext) (l := left) (own := own) (bit := bit) (hAllowed := hAllowed) with
        hValue | ⟨ha, t, g, mask, W, hScan, hEssential, hLow, hEscape, hOtherFirst⟩
    · exact hValue
    · apply False.elim
      apply hNot
      refine Or.inl ⟨bit, ha, t, g, mask, W, hScan, hEssential, hLow, hEscape, hOtherFirst, ?_⟩
      intro q hq hqt T
      let k : Fin N := ⟨j.val + q, by have := hScan.end_bound; omega⟩
      obtain ⟨l, right, hRow⟩ := hRun.tables.exists_row_at_corner T k
      have hHigh := rank_certification_scan_interior_not_marginal hRun.tables hScan q hq hqt
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).1
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).2
        l (if k ∈ T then true else false) right
      change 78 ≤ cost k l (if k ∈ T then true else false) right at hHigh
      rw [← hRow] at hHigh
      have hMul := (le_div_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos k) :
        (0 : ℚ) < lengths k)).mp hHigh
      have hNat : 78 * lengths k ≤ (signedOcc T k).2.1.length := by exact_mod_cast hMul
      change 78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length
      rw [(hRun.signed.side T k).period_length]
      exact hNat
  have hBackward (left own bit : Bool) (hAllowed : otherAllowedRight newJ bit) :
      ∃ bit', allowedRight oldJ bit' ∧ cost oldJ left own bit' = otherCost newJ left own bit := by
    rcases exists_prepared_matching_right_admissible_value_or_essential_scan_escape
      (hRun := hOtherRun) (hOtherRun := hRun) (hKN := hKM) (hKM := hKN)
      (hRows := fun k hk left side next => (hRows k hk left side next).symm)
      (j := j) (hNext := hNext) (l := left) (own := own) (bit := bit) (hAllowed := hAllowed) with
        hValue | ⟨ha, t, g, mask, W, hScan, hEssential, hLow, hEscape, hOldFirst⟩
    · exact hValue
    · apply False.elim
      apply hNot
      refine Or.inr ⟨bit, ha, t, g, mask, W, hScan, hEssential, hLow, hEscape, hOldFirst, ?_⟩
      intro q hq hqt T
      let k : Fin M := ⟨j.val + q, by have := hScan.end_bound; omega⟩
      obtain ⟨l, right, hRow⟩ := hOtherRun.tables.exists_row_at_corner T k
      have hHigh := rank_certification_scan_interior_not_marginal hOtherRun.tables hScan q hq hqt
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).1
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).2
        l (if k ∈ T then true else false) right
      change 78 ≤ otherCost k l (if k ∈ T then true else false) right at hHigh
      rw [← hRow] at hHigh
      have hMul := (le_div_iff₀ (Nat.cast_pos.mpr (hOtherRun.tables.period_pos k) :
        (0 : ℚ) < otherLengths k)).mp hHigh
      have hNat : 78 * otherLengths k ≤ (otherSignedOcc T k).2.1.length := by exact_mod_cast hMul
      change 78 * (otherSignedRoots T k).toWord.length ≤ (otherSignedOcc T k).2.1.length
      rw [(hOtherRun.signed.side T k).period_length]
      exact hNat
  have hValue (own : Bool) : cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2 =
      otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2 := by
    obtain ⟨oldBit, hOldBit, hOldCost⟩ := hBackward (otherMinimum newJ own).1 own
      (otherMinimum newJ own).2 (hOtherRun.minimum_allowed newJ own).2
    obtain ⟨newBit, hNewBit, hNewCost⟩ := hForward (minimum oldJ own).1 own
      (minimum oldJ own).2 (hRun.minimum_allowed oldJ own).2
    have hOldLe := hRun.minimum_le oldJ own ((otherMinimum newJ own).1, oldBit)
      ⟨(hLeft _).mpr (hOtherRun.minimum_allowed newJ own).1, hOldBit⟩
    have hNewLe := hOtherRun.minimum_le newJ own ((minimum oldJ own).1, newBit)
      ⟨(hLeft _).mp (hRun.minimum_allowed oldJ own).1, hNewBit⟩
    dsimp only at hOldLe hNewLe
    rw [hOldCost] at hOldLe
    rw [hNewCost] at hNewLe
    exact le_antisymm hOldLe hNewLe
  have hDirectional (own : Bool) :
      otherCost newJ (otherMinimum newJ own).1 own false - otherCost newJ false own false =
        cost oldJ (minimum oldJ own).1 own false - cost oldJ false own false := by
    obtain ⟨right, hRight, hRightValue⟩ := hForward false own (minimum oldJ own).2
      (hRun.minimum_allowed oldJ own).2
    exact (directional_minimum_differences_eq_of_attained_full_value
      (fun l q => cost oldJ l own q) (fun l q => otherCost newJ l own q)
      (hRun.tables.rectangle oldJ own) (hOtherRun.tables.rectangle newJ own)
      (otherAllowedLeft newJ) (otherAllowedRight newJ) (minimum oldJ own) (otherMinimum newJ own)
      (false, false) (hOtherRun.minimum_allowed newJ own) (hOtherRun.minimum_le newJ own)
      (hRow false own false) (hValue own).symm
      ⟨(minimum oldJ own).1, (hLeft _).mp (hRun.minimum_allowed oldJ own).1,
        by simp only [hRow]⟩
      ⟨right, hRight, by rw [hRightValue, hRow]⟩).1
  have hTie (htie : cost oldJ (minimum oldJ false).1 false (minimum oldJ false).2 =
      cost oldJ (minimum oldJ true).1 true (minimum oldJ true).2) :
      choice j.val = otherChoice j.val := by
    have hPeriod : lengths oldJ = otherLengths newJ := by
      rw [← (hRun.family.stage ∅).period_length oldJ (by simp),
        ← (hOtherRun.family.stage ∅).period_length newJ (by simp), hBase.2.2]
    obtain ⟨removedF, removedRightF, capF, rightF, midF, pF, d₁F, d₂F, d₃F, eF, tailF,
      hF, hremF, _hremRightF, hcapF, _hrawF, hbodyF, hlongF,
      _hremShortF, _hremRightShortF, _hcapShortF, _hcapRightShortF, _hcircleF,
      _hsourceLengthF, hRawPeriod, hRawLong⟩ :=
      exists_rank_winner_profile_corner_caps hRun.family hRun.signed hm hn hbound (by omega)
        hcores ∅ oldJ (Finset.notMem_empty oldJ)
    obtain ⟨removedG, removedRightG, capG, rightG, midG, pG, d₁G, d₂G, d₃G, eG, tailG,
      hG, hremG, _hremRightG, hcapG, _hrawG, hbodyG, hlongG,
      _hremShortG, _hremRightShortG, _hcapShortG, _hcapRightShortG, _hcircleG,
      _hsourceLengthG, _hRawPeriodG, _hRawLongG⟩ :=
      exists_rank_winner_profile_corner_caps hOtherRun.family hOtherRun.signed hm hn hbound
          (by omega)
        hcores ∅ newJ (Finset.notMem_empty newJ)
    simp only [Finset.insert_empty] at hF hcapF hbodyF hG hcapG hbodyG
    have hRootLength := (hRun.family.stage ∅).period_length oldJ (by simp)
    have hSourceLeft : (familyOcc ∅ oldJ).1 = (otherFamilyOcc ∅ newJ).1 := hBase.1
    have hSourceBody : (familyOcc ∅ oldJ).2.1 = (otherFamilyOcc ∅ newJ).2.1 := hBase.2.1
    have hSourceRoot : familyRoots ∅ oldJ = otherFamilyRoots ∅ newJ := hBase.2.2
    have hG' : RankComplementDiagramHypotheses m n (r + 1) (familyOcc ∅ oldJ).1
        ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
        (otherWords {newJ}) pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ)
        midG tailG (otherSignedOcc {newJ} newJ) (lengths oldJ) := by
      simpa only [← hSourceLeft, ← hSourceBody, ← hSourceRoot, ← hPeriod] using hG
    have hInverseRel : (familyRoots ∅ oldJ)⁻¹ ^ n ∈ relators n (r + 1) := by
      simpa only [inv_pow] using relators_inv_of_core n (r + 1) (by omega) (by omega) hcores
        (familyRoots ∅ oldJ ^ n) ((hRun.family.stage ∅).relator oldJ (by simp))
    have hDisplacement : capF.length + removedG.length = capG.length + removedF.length := by
      rw [hremF, hremG]
      apply rank_complement_diagram_prefix_cut_displacement_eq m n hm hn hbound (r + 1) (by omega)
        hcores (familyRoots ∅ oldJ)⁻¹ hInverseRel
        (familyOcc ∅ oldJ).1
        ((familyRoots ∅ oldJ ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ oldJ).2.1).toWord
        n hRawPeriod
        (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hRootLength] using hRawLong)
        (words {oldJ}) (otherWords {newJ})
        (hOtherRun.signed.side {newJ} newJ).canonical common tailOld tailNew hOldWord hNewWord
        pF d₁F d₂F d₃F eF (signedRoots {oldJ} oldJ)
        pG d₁G d₂G d₃G eG (otherSignedRoots {newJ} newJ)
        midF tailF midG tailG (signedOcc {oldJ} oldJ) (otherSignedOcc {newJ} newJ)
        (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hRootLength] using hF)
        (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hRootLength] using hG')
        hInside capF capG hcapF hcapG
    exact rank_winner_local_tied_label_decision_of_minimum_values
      m n hm hn hbound (r + 1) (by omega) triangles hprev A B N M
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost interacts
      allowedLeft allowedRight minimum corners otherLengths otherCores otherCoreRoots otherWords
      otherFamilyOcc otherFamilyRoots otherFamilyLeft otherFamilyRight otherSideOcc otherSideRoots
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherSideCores
          otherSideCoreRoots
      otherCost otherInteracts otherAllowedLeft otherAllowedRight otherMinimum otherCorners
      choice otherChoice hRun hOtherRun oldJ newJ hPeriod hBase.2.2 hValue hDirectional
      removedF capF rightF midF pF d₁F d₂F d₃F eF tailF hF hremF hcapF hbodyF hlongF
      removedG capG rightG midG pG d₁G d₂G d₃G eG tailG hG hremG hcapG hbodyG hlongG
      hDisplacement htie
  exact hDistinct (bool_winner_agreement_of_matching_profiles
    (fun own => cost oldJ (minimum oldJ own).1 own (minimum oldJ own).2)
    (fun own => otherCost newJ (otherMinimum newJ own).1 own (otherMinimum newJ own).2)
    (choice j.val) (otherChoice j.val) hValue (hRun.winner oldJ) (hOtherRun.winner newJ) hTie)

end

include hRun hOtherRun in
/-- The actual initial matches construct the earlier cube, both left-policy
transports and the singleton baseline; a differing earlier winner therefore
has an actual essential scan reaching the last prefix label in one run.
The last body's equality is not assumed.
-/
theorem exists_rank_prepared_prefix_scan_escape_of_initial_matching
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    {K : ℕ} (hKN : K + 1 ≤ N) (hKM : K + 1 ≤ M)
    (hOwner : (signedOcc ∅ (Fin.castLE hKN (Fin.last K))).1 =
        (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).1 ∧
      signedRoots ∅ (Fin.castLE hKN (Fin.last K)) = otherSignedRoots ∅ (Fin.castLE hKM (Fin.last
          K)))
    (hInitial : ∀ q : Fin K,
      (signedOcc ∅ (Fin.castLE hKN q.castSucc)).1 = (otherSignedOcc ∅ (Fin.castLE hKM
          q.castSucc)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN q.castSucc)).2.1 = (otherSignedOcc ∅ (Fin.castLE hKM
          q.castSucc)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN q.castSucc) = otherSignedRoots ∅ (Fin.castLE hKM q.castSucc))
    (j : Fin K) (hDistinct : choice j.val ≠ otherChoice j.val) :
    (∃ (own : Bool) (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n (r + 1) N lengths words signedOcc
          signedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
            else 0)
        g mask W,
      (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
      ((signedOcc mask ⟨j.val + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (lengths ⟨j.val + t, hScan.end_bound⟩ : ℚ) ≤
          (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence t then 31 else 0) ∧
      K + 1 ≤ j.val + t + 1 ∧
      (∀ next : Fin M, Fin.castLE hKM j.castSucc ⋖ next → otherInteracts (Fin.castLE hKM
          j.castSucc) next) ∧
      ∀ (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) (T : Finset (Fin N)),
        78 * (signedRoots T ⟨j.val + q, by have := hScan.end_bound; omega⟩).toWord.length ≤
          (signedOcc T ⟨j.val + q, by have := hScan.end_bound; omega⟩).2.1.length) ∨
    (∃ (own : Bool) (ha : j.val + 1 < M) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin M)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n (r + 1) M otherLengths otherWords
        otherSignedOcc otherSignedRoots j.val t ha own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
        g mask W,
      (∀ i k : Fin M, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → otherInteracts i k) ∧
      ((otherSignedOcc mask ⟨j.val + t, hScan.end_bound⟩).2.1.length : ℚ) /
        (otherLengths ⟨j.val + t, hScan.end_bound⟩ : ℚ) ≤
          (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence t then 31 else 0) ∧
      K + 1 ≤ j.val + t + 1 ∧
      (∀ next : Fin N, Fin.castLE hKN j.castSucc ⋖ next → interacts (Fin.castLE hKN j.castSucc)
          next) ∧
      ∀ (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) (T : Finset (Fin M)),
        78 * (otherSignedRoots T ⟨j.val + q, by have := hScan.end_bound; omega⟩).toWord.length ≤
          (otherSignedOcc T ⟨j.val + q, by have := hScan.end_bound; omega⟩).2.1.length) := by
  classical
  have hcores : ∀ q, q ≤ r → RankCoreHypotheses m n q triangles :=
    fun q hq => (hprev q hq).toRankCoreHypotheses
  let f : Fin K → Fin N := fun q => Fin.castLE hKN q.castSucc
  let g : Fin K → Fin M := fun q => Fin.castLE hKM q.castSucc
  have hf : StrictMono f := by intro i k hik; exact hik
  have hg : StrictMono g := by intro i k hik; exact hik
  have hMoving := rank_prepared_signed_earlier_prefix_cubes_at_last_bit
    (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
    (hprev := hcores) (f := f) (g := g) (hf := hf) (hg := hg)
    (j := Fin.castLE hKN (Fin.last K)) (otherJ := Fin.castLE hKM (Fin.last K))
    (hBefore := fun q => q.isLt) (hOtherBefore := fun q => q.isLt)
    (hOwner := hOwner) (hInitial := hInitial)
  obtain ⟨tailOld, tailNew, hAtMask⟩ := hMoving false
  simp only [Bool.false_eq_true, ite_false, Finset.union_empty] at hAtMask
  have hSmallKN : K ≤ N := (Nat.le_succ K).trans hKN
  have hSmallKM : K ≤ M := (Nat.le_succ K).trans hKM
  have hfCast : f = Fin.castLE hSmallKN := by
    funext q
    exact Fin.ext rfl
  have hgCast : g = Fin.castLE hSmallKM := by
    funext q
    exact Fin.ext rfl
  have hCube (T : Finset (Fin K)) (q : Fin K) :
      (signedOcc (T.image (Fin.castLE hSmallKN)) (Fin.castLE hSmallKN q)).2.1 =
        (otherSignedOcc (T.image (Fin.castLE hSmallKM)) (Fin.castLE hSmallKM q)).2.1 := by
    obtain ⟨Q, _, _, _, hData⟩ := hAtMask T
    simpa only [hfCast, hgCast] using (hData q).2.1
  have hCost := rank_prepared_all_neighbor_cost_rows_before_last_of_initial_matching
    (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
    (hprev := hcores) (hKN := hKN) (hKM := hKM) (hOwner := hOwner) (hInitial := hInitial)
  have hRowsSmall (q : Fin K) (_hq : q.val + 1 < K) (l own next : Bool) :
      otherCost (Fin.castLE hSmallKM q) l own next = cost (Fin.castLE hSmallKN q) l own next := by
    have h := hCost q l own next
    change otherCost (g q) l own next = cost (f q) l own next at h
    simpa only [hfCast, hgCast] using h
  have hEdges := rank_interactions_eq_of_signed_prefix_cube hRun.signed hOtherRun.signed
    rankCertificationSequence interacts otherInteracts allowedLeft allowedRight
    otherAllowedLeft otherAllowedRight hRun.policy hOtherRun.policy hSmallKN hSmallKM hCube
  have hLeft (bit : Bool) : allowedLeft (Fin.castLE hKN j.castSucc) bit ↔
      otherAllowedLeft (Fin.castLE hKM j.castSucc) bit := by
    constructor
    · exact rank_left_allowed_of_matching_complete_prefix_at_any_label
        hOtherRun.signed hRun.tables hOtherRun.tables hm hn hbound (by omega) hcores
        hOtherRun.family rankCertificationSequence interacts otherInteracts allowedLeft allowedRight
        otherAllowedLeft otherAllowedRight hRun.policy hOtherRun.policy hSmallKN hSmallKM
        hRowsSmall hEdges j bit
    · exact rank_left_allowed_of_matching_complete_prefix_at_any_label
        hRun.signed hOtherRun.tables hRun.tables hm hn hbound (by omega) hcores
        hRun.family rankCertificationSequence otherInteracts interacts otherAllowedLeft
            otherAllowedRight
        allowedLeft allowedRight hOtherRun.policy hRun.policy hSmallKM hSmallKN
        (fun q hq l own next => (hRowsSmall q hq l own next).symm)
        (fun q k => (hEdges q k).symm) j bit
  have hRows (q : Fin (K + 1)) (hq : q.val + 1 < K + 1) (l own next : Bool) :
      otherCost (Fin.castLE hKM q) l own next = cost (Fin.castLE hKN q) l own next := by
    let k : Fin K := ⟨q.val, by omega⟩
    have hqk : q = k.castSucc := Fin.ext rfl
    rw [hqk]
    exact hCost k l own next
  obtain ⟨Q, hOld, hNew, hEnd, _⟩ := hAtMask {j}
  let common := Q ++ (List.replicate 15 (signedRoots ∅ (Fin.castLE hKN (Fin.last
      K))).toWord).flatten
  have hOldWord : (words {Fin.castLE hKN j.castSucc}).toWord = common ++ tailOld := by
    simpa only [Finset.image_singleton, f, common, List.append_assoc] using hOld
  have hNewWord : (otherWords {Fin.castLE hKM j.castSucc}).toWord = common ++ tailNew := by
    simpa only [Finset.image_singleton, g, common, List.append_assoc] using hNew
  have hInside : (signedOcc {Fin.castLE hKN j.castSucc} (Fin.castLE hKN j.castSucc)).1.length +
      (signedOcc {Fin.castLE hKN j.castSucc} (Fin.castLE hKN j.castSucc)).2.1.length <
          common.length := by
    simpa only [Finset.image_singleton, f, common] using hEnd j
  have hOldZero := (hRun.signed.side ∅ (Fin.castLE hKN j.castSucc)).unprocessed (by simp)
  have hNewZero := (hOtherRun.signed.side ∅ (Fin.castLE hKM j.castSucc)).unprocessed (by simp)
  have hBase : (familyOcc ∅ (Fin.castLE hKN j.castSucc)).1 =
      (otherFamilyOcc ∅ (Fin.castLE hKM j.castSucc)).1 ∧
      (familyOcc ∅ (Fin.castLE hKN j.castSucc)).2.1 =
        (otherFamilyOcc ∅ (Fin.castLE hKM j.castSucc)).2.1 ∧
      familyRoots ∅ (Fin.castLE hKN j.castSucc) = otherFamilyRoots ∅ (Fin.castLE hKM j.castSucc)
          := by
    simpa only [hOldZero.1, hNewZero.1, hOldZero.2, hNewZero.2] using hInitial j
  exact exists_rank_prepared_essential_scan_escape_of_distinct_prefix_winner_values
    (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
    (hr := hr) (hprev := hprev) (hKN := hKN) (hKM := hKM) (hRows := hRows)
    (j := j.castSucc) (hNext := by change j.val + 1 < K + 1; have := j.isLt; omega)
    (hLeft := hLeft) (hBase := hBase) (common := common) (tailOld := tailOld) (tailNew := tailNew)
    (hOldWord := hOldWord) (hNewWord := hNewWord) (hInside := hInside) (hDistinct := hDistinct)

include hRun hOtherRun in
/-- The escaping scan can be taken in the designated source run. If the
successful scan escapes only in the other run, the unconditional source
scan cannot stop sooner inside the matching rows: transporting such a
shorter scan back would contradict actual scan-word uniqueness. Its terminal
outcome may be high, as permitted for an un-certification segment. -/
theorem exists_rank_prepared_source_scan_escape_of_initial_matching
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    {K : ℕ} (hKN : K + 1 ≤ N) (hKM : K + 1 ≤ M)
    (hOwner : (signedOcc ∅ (Fin.castLE hKN (Fin.last K))).1 =
        (otherSignedOcc ∅ (Fin.castLE hKM (Fin.last K))).1 ∧
      signedRoots ∅ (Fin.castLE hKN (Fin.last K)) =
        otherSignedRoots ∅ (Fin.castLE hKM (Fin.last K)))
    (hInitial : ∀ q : Fin K,
      (signedOcc ∅ (Fin.castLE hKN q.castSucc)).1 =
        (otherSignedOcc ∅ (Fin.castLE hKM q.castSucc)).1 ∧
      (signedOcc ∅ (Fin.castLE hKN q.castSucc)).2.1 =
        (otherSignedOcc ∅ (Fin.castLE hKM q.castSucc)).2.1 ∧
      signedRoots ∅ (Fin.castLE hKN q.castSucc) =
        otherSignedRoots ∅ (Fin.castLE hKM q.castSucc))
    (j : Fin K) (hDistinct : choice j.val ≠ otherChoice j.val) :
    ∃ (own : Bool) (ha : j.val + 1 < N) (t : ℕ) (g : ℕ → Bool)
      (mask : Finset (Fin N)) (W : FreeGroup (Fin m)),
      ∃ hScan : RankCertificationScanWordHypotheses m n (r + 1) N lengths words signedOcc
          signedRoots
        j.val t ha own (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31
            else 0)
        g mask W,
      (∀ i k : Fin N, i ⋖ k → j.val ≤ i.val → k.val ≤ j.val + t → interacts i k) ∧
      K + 1 ≤ j.val + t + 1 ∧
      ∀ (q : ℕ) (_hq : 1 ≤ q) (hqt : q < t) (T : Finset (Fin N)),
        78 * (signedRoots T ⟨j.val + q, by have := hScan.end_bound; omega⟩).toWord.length ≤
          (signedOcc T ⟨j.val + q, by have := hScan.end_bound; omega⟩).2.1.length := by
  classical
  have hcores : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain hEscape := exists_rank_prepared_prefix_scan_escape_of_initial_matching
    (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
    (hr := hr) (hprev := hprev) (hKN := hKN) (hKM := hKM)
    (hOwner := hOwner) (hInitial := hInitial) (j := j) (hDistinct := hDistinct)
  rcases hEscape with
      ⟨own, ha, t, g, mask, W, hScan, hEssential, _hLow, hCut, _hFirst, hLarge⟩ |
      ⟨own, haOther, tOther, gOther, maskOther, WOther, hOtherScan,
        _hOtherEssential, _hOtherLow, hOtherCut, hFirst, _hOtherLarge⟩
  · exact ⟨own, ha, t, g, mask, W, hScan, hEssential, hCut, hLarge⟩
  · have ha : j.val + 1 < N := by have := j.isLt; omega
    obtain ⟨t, g, mask, W, hScan⟩ := exists_rank_certification_scan_word
      hRun.signed hRun.tables j.val ha own
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
    have hCost := rank_prepared_all_neighbor_cost_rows_before_last_of_initial_matching
      (hRun := hRun) (hOtherRun := hOtherRun) (hm := hm) (hn := hn) (hbound := hbound)
      (hprev := hcores) (hKN := hKN) (hKM := hKM) (hOwner := hOwner) (hInitial := hInitial)
    have hCut : K + 1 ≤ j.val + t + 1 := by
      by_contra hnot
      have hInside : j.val + t < K := by omega
      obtain ⟨g', mask', W', hCopy, _hChoices, _hTerminal⟩ :=
        exists_rank_certification_scan_on_matching_row_window_of_rows
          hRun.tables hOtherRun.signed hOtherRun.tables j.val j.val t ha haOther own
          (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
          g mask W hScan (by omega)
          (fun q hq hqt l side right => by
            let k : Fin K := ⟨j.val + q, by omega⟩
            exact hCost k l side right)
      have hEqual := rank_certification_scan_word_unique hOtherRun.tables hCopy hOtherScan
      omega
    have hFlat := (rank_winner_certified_irrelevant_rows
      hRun.signed hRun.tables hRun.policy).2
    have hEssential := rank_certification_scan_essential_edges_of_initial_edge
      hRun.tables interacts
      (fun i k hik hNot => hFlat i (fun next hNext => by
        have hEq : next = k := hNext.unique_right hik
        simpa only [hEq] using hNot)) (Fin.castLE hKN j.castSucc) hScan hFirst
    refine ⟨own, ha, t, g, mask, W, hScan, hEssential, hCut, ?_⟩
    intro q hq hqt T
    let k : Fin N := ⟨j.val + q, by have := hScan.end_bound; omega⟩
    obtain ⟨l, right, hRow⟩ := hRun.tables.exists_row_at_corner T k
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    have hHigh := rank_certification_scan_interior_not_marginal hRun.tables hScan q hq hqt
      (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).1
      (rank_certification_marginal_threshold_band hbound (rankCertificationSequence q)).2
      l (if k ∈ T then true else false) right
    change 78 ≤ cost k l (if k ∈ T then true else false) right at hHigh
    rw [← hRow] at hHigh
    have hMul := (le_div_iff₀ (Nat.cast_pos.mpr (hRun.tables.period_pos k) :
      (0 : ℚ) < lengths k)).mp hHigh
    have hNat : 78 * lengths k ≤ (signedOcc T k).2.1.length := by exact_mod_cast hMul
    change 78 * (signedRoots T k).toWord.length ≤ (signedOcc T k).2.1.length
    rw [(hRun.signed.side T k).period_length]
    exact hNat

end PreparedPrefixDecisionEscape

end BurnsideX.Proof
