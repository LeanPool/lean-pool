/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryInteriorPeriodicCanonicalEndMarkedRows
public import LeanPool.BurnsideX.Proof.Rank.GeometryNoInteriorPeriodicCanonicalEndMarkedRows
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerObservedMarkedRowsInversion
public import LeanPool.BurnsideX.Proof.Rank.GeometryPeriodicWindows

/-! # Admissible row transport to an actual canonical end-window label -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section NearLeftAssembly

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
/-- Assemble the already proved left cases. The foreign-span bound supplies
the actual endpoint when the source mark is not strictly inside the power. -/
private theorem strict_rows_near_left_end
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
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false)
    (hNear : (familyOcc ∅ j).1.length ≤ L.toWord.length + 6 * a.toWord.length) :
    RankWinnerObservedMarkedRowsHypotheses m n s (L * a ^ 15 * endR) (lengths j)
      (fun own p => (signedOcc (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1)
      (fun p => allowedLeft j p.1 ∧ allowedRight j p.2) := by
  classical
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨hMax, hb, _hPeriod, ⟨Kpow, hFraction⟩, _hLong, _hMeasure⟩ := hData.original_mark j
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hnotOld : a ^ n ∉ (⋃ i ≤ s - 1, relators n i) := by
    rintro hOld
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hOld
    obtain ⟨his, hai⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hai⟩⟩)
  have hPeriodIn : (List.replicate Npow a.toWord).flatten <:+: A.toWord :=
    ⟨L.toWord, R.toWord, hAword.symm⟩
  have haCan := isCyclicallyCanonical_of_power_occurrence a ha hnotOld
    ⟨A, hA, (flatten_replicate_prefix a.toWord hNpow).isInfix.trans hPeriodIn⟩
  have hOccurrence := ((isMaximalRankOccurrence_iff n s A _ _ _).mp hMax).2.1
  have hEndBefore (q : ℕ) (hq : q + 2 ≤ Npow)
      (hStart : (familyOcc ∅ j).1.length ≤ L.toWord.length + q * a.toWord.length) :
      (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
        L.toWord.length + (q + 2) * a.toWord.length := by
    have hPowerSplit : (List.replicate Npow a.toWord).flatten =
        (List.replicate q a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten ++
          (List.replicate (Npow - (q + 2)) a.toWord).flatten := by
      conv_lhs => rw [show Npow = (q + 2) + (Npow - (q + 2)) by omega]
      rw [List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append]
    have hEnd := rank_fractional_occurrence_ends_before_foreign_periodic_span m n hm hn hbound s hs
      hprevCore a (familyRoots ∅ j) ha haCan hnot hb 2 Kpow A
      (L.toWord ++ (List.replicate q a.toWord).flatten) (List.replicate 2 a.toWord).flatten
      ((List.replicate (Npow - (q + 2)) a.toWord).flatten ++ R.toWord)
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
      (by rw [hAword, hPowerSplit]; simp only [List.append_assoc]) hOccurrence (List.infix_refl _)
      (by simp only [PowerRemainder.length_flatten_replicate]; exact le_rfl)
      hFraction (by simpa only [List.length_append, PowerRemainder.length_flatten_replicate] using
          hStart)
    simpa only [List.length_append, PowerRemainder.length_flatten_replicate, Nat.add_mul,
      Nat.add_assoc] using hEnd
  by_cases hOutside : (familyOcc ∅ j).1.length ≤ L.toWord.length
  · by_cases hReference : ∃ i : Fin N, L.toWord.length < (familyOcc ∅ i).1.length ∧
        (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
          L.toWord.length + Npow * a.toWord.length
    · obtain ⟨reference, hRefLeft, hRefRight⟩ := hReference
      exact rank_outside_left_periodic_canonical_end_marked_rows hData hm hn hbound hs hprev hA
        a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical j hOutside
        reference hRefLeft hRefRight
    · have hNoInterior : ∀ i : Fin N, ¬(L.toWord.length < (familyOcc ∅ i).1.length ∧
          (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
            L.toWord.length + Npow * a.toWord.length) := fun i hi => hReference ⟨i, hi⟩
      exact rank_no_interior_left_periodic_canonical_end_marked_rows hData hm hn hbound hs hprev hA
        a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical hNoInterior j
        (by
          have hEnd := hEndBefore 0 (by omega)
            (by simpa only [Nat.zero_mul, Nat.add_zero] using hOutside)
          simpa only [Nat.zero_mul, Nat.add_zero] using hEnd)
  have hRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L.toWord.length + Npow * a.toWord.length := by
    have hEnd := hEndBefore 6 (by omega) hNear
    have hCopies : 8 * a.toWord.length < Npow * a.toWord.length :=
      (Nat.mul_lt_mul_right hapos).mpr (by omega)
    omega
  exact rank_left_periodic_canonical_end_marked_rows hData hm hn hbound hs hprev hA
    a L R endR Npow hNpow ha hnot hAword hEndWord hEndCanonical j htall
    (by omega) hRight hNear

end NearLeftAssembly

/-- Choose one actual canonical-end run whose admissible
marked side words match both directions of the supplied tall comparison.
Period lengths and the physical words are retained before taking ratios. -/
theorem exists_rank_strict_mixed_period_tall_canonical_end_marked_rows (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) - 154) A)
    (hnormal : RankNormalizationHypotheses m n s)
    (a L₁ R₁ L₂ R₂ : FreeGroup (Fin m)) (Npow : ℕ) (hNpow : 15 ≤ Npow)
    (ha : IsPrimitive a) (hnot : a ^ n ∉ (⋃ i ≤ s, relators n i))
    (hred₁ : FreeGroup.IsReduced (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord))
    (hred₂ : FreeGroup.IsReduced (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord))
    (hcan₁ : L₁ * a ^ 15 * R₁ ∈ canonicalWords n s)
    (hcan₂ : L₂ * a ^ 15 * R₂ ∈ canonicalWords n s)
    (hAword : A = L₁ * a ^ Npow * R₂)
    (hred : FreeGroup.IsReduced (L₁.toWord ++ (List.replicate Npow a.toWord).flatten ++ R₂.toWord))
    (N : ℕ)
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
    (hData : RankWinnerComparisonDataHypotheses m n s N A lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners)
    (hne₁ : A ≠ L₁ * a ^ 15 * R₁) (hne₂ : A ≠ L₂ * a ^ 15 * R₂)
    (j : Fin N) (htall : (n : ℚ) / 2 - 77 < cost j false false false)
    (rowWord : Bool → Bool × Bool → List (Fin m × Bool))
    (hrowWord : ∀ own p, rowWord own p = (signedOcc (if own then insert j (Finset.univ.filter
        (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
        else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1) :
    ∃ endWord : FreeGroup (Fin m),
      (endWord = L₁ * a ^ 15 * R₁ ∨ endWord = L₂ * a ^ 15 * R₂) ∧
      RankWinnerObservedMarkedRowsHypotheses m n s endWord (lengths j) rowWord
        (fun p => allowedLeft j p.1 ∧ allowedRight j p.2) := by
  classical
  by_cases hSame₁ : A = L₁ * a ^ 15 * R₁
  · exact (hne₁ hSame₁).elim
  by_cases hSame₂ : A = L₂ * a ^ 15 * R₂
  · exact (hne₂ hSame₂).elim
  have hRows : rowWord = fun own p => (signedOcc
      (if own then insert j (Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true)))
       else Finset.univ.filter (fun i : Fin N =>
          (i ⋖ j ∧ p.1 = true) ∨ (j ⋖ i ∧ p.2 = true))) j).2.1 := by
    funext own p
    exact hrowWord own p
  rw [hRows]
  have hprevCore : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hAactual : A.toWord =
      L₁.toWord ++ (List.replicate Npow a.toWord).flatten ++ R₂.toWord := by
    rw [hAword]
    exact toWord_mul_pow_mul_of_reduced L₁ a R₂ Npow hred
  have hEnd₁ := toWord_mul_pow_mul_of_reduced L₁ a R₁ 15 hred₁
  have hEnd₂ := toWord_mul_pow_mul_of_reduced L₂ a R₂ 15 hred₂
  by_cases hNear : (familyOcc ∅ j).1.length ≤ L₁.toWord.length + 6 * a.toWord.length
  · exact ⟨L₁ * a ^ 15 * R₁, Or.inl rfl,
      strict_rows_near_left_end hData hm hn hbound hs hprev hA
        a L₁ R₂ R₁ Npow hNpow ha hnot hAactual hEnd₁ hcan₁ j htall hNear⟩
  by_cases hDeepRight : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
      L₁.toWord.length + (Npow - 6) * a.toWord.length
  · exact ⟨L₁ * a ^ 15 * R₁, Or.inl rfl,
      rank_interior_periodic_canonical_end_marked_rows hData hm hn hbound hs hprev hA
        a L₁ R₂ R₁ Npow hNpow ha hnot hAactual hEnd₁ hcan₁ j (by omega) hDeepRight⟩
  have hMu : ¬HasLargeRankPower n s ((n : ℚ) - 123) A := by
    intro hLarge
    exact hsmall (hLarge.mono_threshold (by linarith))
  have hDataInv := rank_winner_comparison_data_inv m n hm hn hbound s hs triangles hprev
    A hA hMu N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
    sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
    cost interacts allowedLeft allowedRight minimum corners hData
  dsimp only at hDataInv
  have hAInv : A⁻¹ ∈ canonicalWords n (s - 1) :=
    canonicalWords_inv (hprevCore (s - 1) le_rfl) A hA
  have hNotInv : a⁻¹ ^ n ∉ (⋃ i ≤ s, relators n i) := by
    intro hInv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hInv
    obtain ⟨his, hmem⟩ := Set.mem_iUnion.mp hi
    have hBack : (a⁻¹ ^ n)⁻¹ ∈ relators n i := by
      by_cases hiZero : i = 0
      · subst i
        rw [relators_zero, Set.mem_singleton_iff] at hmem ⊢
        rw [hmem, inv_one]
      · exact relators_inv_of_core n i (by omega) (by omega)
          (fun k hk => hprevCore k (by omega)) _ hmem
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨his,
      by simpa only [inv_pow, inv_inv] using hBack⟩⟩)
  have hInvWord : A⁻¹.toWord =
      R₂⁻¹.toWord ++ (List.replicate Npow a⁻¹.toWord).flatten ++ L₁⁻¹.toWord := by
    simp only [FreeGroup.toWord_inv, hAactual, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hInvEndEq : R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹ = (L₂ * a ^ 15 * R₂)⁻¹ := by
    simp only [mul_inv_rev, inv_pow, mul_assoc]
  have hInvEndWord : (R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹).toWord =
      R₂⁻¹.toWord ++ (List.replicate 15 a⁻¹.toWord).flatten ++ L₂⁻¹.toWord := by
    rw [hInvEndEq, FreeGroup.toWord_inv, hEnd₂]
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  have hInvEndCan : R₂⁻¹ * a⁻¹ ^ 15 * L₂⁻¹ ∈ canonicalWords n s := by
    rw [hInvEndEq, hnormal.image]
    refine ⟨(L₂ * a ^ 15 * R₂)⁻¹, ?_⟩
    rw [hnormal.inv, hnormal.fixed _ hcan₂]
  have hSource := ((isMaximalRankOccurrence_iff n s A _ _ _).mp (hData.original_mark j).1).2.1
  have hSourceLength := congrArg List.length hSource
  have hTotalLength := congrArg List.length hAactual
  simp only [List.length_append,
    PowerRemainder.length_flatten_replicate] at hSourceLength hTotalLength
  have hPowerLength : (Npow - 6) * a.toWord.length + 6 * a.toWord.length =
      Npow * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 6 ≤ Npow)]
  have hMirrorNear : (familyOcc ∅ j).2.2.length ≤ R₂.toWord.length + 6 * a.toWord.length := by
    omega
  have hMirrorRows := strict_rows_near_left_end hDataInv hm hn hbound hs hprev hAInv
    a⁻¹ R₂⁻¹ L₁⁻¹ L₂⁻¹ Npow hNpow ha.inv hNotInv hInvWord hInvEndWord hInvEndCan
    j.rev (by simpa only [Fin.rev_rev] using htall)
    (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.toWord_inv,
      FreeGroup.invRev_length] using hMirrorNear)
  have hReflected := hMirrorRows.inv hm hn hbound hs hprev hInvEndCan
  refine ⟨L₂ * a ^ 15 * R₂, Or.inr rfl, ?_⟩
  simp only [hInvEndEq, inv_inv, Fin.rev_rev, FreeGroup.invRev_invRev] at hReflected
  convert hReflected using 1
  · funext own p
    exact congrArg (fun T : Finset (Fin N) => (signedOcc T j).2.1)
      (neighbor_full_mask_image_rev j own (p.2, p.1)).symm
  · funext p
    exact propext and_comm

end BurnsideX.Proof
