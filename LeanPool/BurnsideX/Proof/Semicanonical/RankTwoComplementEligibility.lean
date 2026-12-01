/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.SelectedTypeTwoFromCore
public import LeanPool.BurnsideX.Proof.Rank.PeriodicRunWindows
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedComplementPair
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationWordMasks

/-! # Rank-two complementary length without a period-length restriction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The two incoming rank-one corrections remove less than one rank-two
period apiece. Fresh selected rank-one triangles recover this bound for
the designated complementary occurrence in the original Type-2 output. -/
theorem RankMarkedComplementPairHypotheses.rank_two_length_gt_sub_two
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    {A B a b : FreeGroup (Fin m)}
    {original observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    (hPair : RankMarkedComplementPairHypotheses m n 2 A B original observer a b) :
    (n - 2) * a.toWord.length < original.2.1.length + observer.2.1.length := by
  let L := original.1
  let u := original.2.1
  let R := original.2.2
  let V := (a ^ n)⁻¹ * FreeGroup.mk u
  have h46n : 46 ≤ n := (Nat.le_add_right 46 445).trans hbound
  have h2n : 2 ≤ n := (Nat.le_add_right 2 44).trans h46n
  have hn₀ : 0 < n := (Nat.succ_pos 1).trans_le h2n
  have hr : 0 < 2 := Nat.succ_pos 1
  have ha := hPair.original_relator
  have hprop := root_properties_of_pow_mem_relators n 2 hn₀ hr a ha
  have hane : a.toWord ≠ [] := fun h => hprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have hainv : a⁻¹ ^ n ∈ relators n 2 := by
    simpa only [inv_pow] using relators_inv_of_core n 2 hn₀ hr hprev (a ^ n) ha
  have hInvProp := root_properties_of_pow_mem_relators n 2 hn₀ hr a⁻¹ hainv
  have hInvAbsent := relator_not_mem_earlier_of_definition n 2 hn₀ hr (a⁻¹ ^ n) hainv
  have hnonconstant := primitive_word_not_constant_of_pow_absent n 1 le_rfl a⁻¹ hInvProp.1
      hInvAbsent
  obtain ⟨K, hu⟩ := hPair.original_fractional
  obtain ⟨k, rest, hRest, hRestShort, hDecomp⟩ :=
    PowerRemainder.exists_of_prefix_power a.toWord u hane K hu
  have hlo : 15 * a.toWord.length ≤ u.length :=
    (Nat.mul_le_mul_right _ (Nat.le_succ 15)).trans hPair.original_lower
  have hhi : u.length ≤ (n - 30) * a.toWord.length :=
    hPair.original_upper.trans (Nat.mul_le_mul_right _
      (Nat.sub_le_sub_left (Nat.le_add_right 30 16) n))
  obtain ⟨B', p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, _, hForward, hD, hE,
    hShapes, _, hL, hR, hRaw, hWord, _⟩ :=
    exists_type_two_rank_turn_with_rank_two_shapes m n hm hn hbound 2 hr hprev a A V ha
      hPair.source_canonical L u R rest hPair.original_maximal k hRest hRestShort hDecomp hlo hhi
          rfl
  have hB' : B' = B := by
    refine hForward.trans ?_
    simpa only [L, u, R, V, mul_assoc] using hPair.forward.symm
  rw [hB'] at hWord
  have huN : u.length ≤ n * a.toWord.length :=
    hPair.original_upper.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
  have huPrefix := prefix_replicate_of_prefix_length_le a.toWord u K n hu huN
  obtain ⟨hVprefix, hTotal⟩ :=
    complement_prefix_and_length a hprop.2 n u K hu huN V rfl
  have hLongRaw : 46 * a.toWord.length ≤ V.toWord.length := by
    have h := Nat.add_le_add_right hPair.original_upper (46 * a.toWord.length)
    rw [← Nat.add_mul, Nat.sub_add_cancel h46n, ← hTotal] at h
    exact Nat.le_of_add_le_add_left h
  obtain ⟨c, C, hc⟩ := (hShapes rfl).1.right
  obtain ⟨d, D, hd⟩ := (hShapes rfl).2.left
  have hIncomingLeft : d₂.toWord <:+: (List.replicate n a⁻¹.toWord).flatten :=
    (show d₂.toWord <:+: V.toWord from
      ⟨[], middle ++ e₁.toWord, by simpa only [List.nil_append, List.append_assoc] using
          hRaw.symm⟩).trans
        hVprefix.isInfix
  have hIncomingRight : e₁.toWord <:+: (List.replicate n a⁻¹.toWord).flatten :=
    (show e₁.toWord <:+: V.toWord from ⟨d₂.toWord ++ middle, [], by
      simpa only [List.append_nil, List.append_assoc] using hRaw.symm⟩).trans hVprefix.isInfix
  have hRemoveLeft : d₂.toWord.length < a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
      constant_run_overlap_lt_period a⁻¹.toWord d₂.toWord n C c hnonconstant hIncomingLeft
        (hc ▸ List.infix_refl _)
  have hRemoveRight : e₁.toWord.length < a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
      constant_run_overlap_lt_period a⁻¹.toWord e₁.toWord n D d hnonconstant hIncomingRight
        (hd ▸ List.infix_refl _)
  have hRawCut : V.toWord.length < middle.length + 2 * a.toWord.length := by
    rw [hRaw, List.length_append, List.length_append, two_mul,
      Nat.add_right_comm d₂.toWord.length middle.length e₁.toWord.length,
      Nat.add_comm _ middle.length]
    exact Nat.add_lt_add_left (Nat.add_lt_add hRemoveLeft hRemoveRight) _
  have hLongMiddle : 16 * a.toWord.length ≤ middle.length := by
    have h := (Nat.mul_le_mul_right a.toWord.length (Nat.le_add_right 18 28)).trans_lt
      (hLongRaw.trans_lt hRawCut)
    rw [show (18 : ℕ) = 16 + 2 from rfl, Nat.add_mul] at h
    exact (Nat.lt_of_add_lt_add_right h).le
  have hWordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord := by
    simpa only [L, u, R, hL, hR, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n 2 A L u R).mp hPair.original_maximal).2.1
  obtain ⟨M, v₁, v₂, T, root, J, hMax, hRelator, hPeriod, hLen, hCapL, _, _, _, _, _⟩ :=
    exists_bounded_maximal_complement_prolongation m n hm hn hbound 2 hr hprev A B a V
      p q d₁ d₂ d₃ e₁ e₂ e₃ hPair.source_canonical ha hD hE u middle hWordA hWord huPrefix rfl hRaw
      hlo hLongMiddle
  have hCap := congrArg List.length hCapL
  simp only [List.length_append] at hCap
  have hFresh : RankComplementDiagramHypotheses m n 2 L V.toWord B p d₁ d₂ d₃ e₁ root
      middle (e₃.toWord ++ q.toWord) (M, v₁ ++ middle ++ v₂, T) a.toWord.length := {
    triangle := hD
    free_right := hE.free.1
    left := hL
    raw := hRaw
    word := by simpa only [List.append_assoc] using hWord
    maximal := hMax
    relator := hRelator
    fractional := ⟨J, hPeriod⟩
    period_length := hLen
    contains_start := by
      change M.length ≤ p.toWord.length + d₃.toWord.length
      rw [hCap]
      exact Nat.le_add_right _ _
    contains_end := by
      change p.toWord.length + d₃.toWord.length + middle.length ≤ M.length + (v₁ ++ middle ++
          v₂).length
      rw [hCap, List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]
      exact Nat.le_add_right _ _ }
  obtain ⟨p₀, d₀₁, d₀₂, d₀₃, e₀, middle₀, tail₀, hDiagram⟩ := hPair.diagram
  have hPeriodLength : a⁻¹.toWord.length = a.toWord.length := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
  have hEqual := (rank_complement_witness_data_eq m n hm hn hbound 2 hr hprev a⁻¹ hainv L V.toWord
    n hVprefix (by simpa only [hPeriodLength] using hLongRaw) B hPair.target_canonical
    p₀ d₀₁ d₀₂ d₀₃ e₀ b p d₁ d₂ d₃ e₁ root middle₀ tail₀ middle (e₃.toWord ++ q.toWord)
    observer (M, v₁ ++ middle ++ v₂, T)
    (by simpa only [hPeriodLength, L, V, u] using hDiagram)
    (by simpa only [hPeriodLength] using hFresh)).1
  have hMiddleLe : middle.length ≤ observer.2.1.length := by
    rw [hEqual]
    exact (show middle <:+: v₁ ++ middle ++ v₂ from ⟨v₁, v₂, rfl⟩).length_le
  have h := Nat.add_lt_add_left hRawCut u.length
  rw [hTotal, ← Nat.add_assoc] at h
  have hSub : (n - 2) * a.toWord.length + 2 * a.toWord.length = n * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2n]
  rw [← hSub] at h
  exact (Nat.lt_of_add_lt_add_right h).trans_le (Nat.add_le_add_left hMiddleLe _)

section MeasureTables

variable {m n N : ℕ} {E : Fin N → Fin N → Prop} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n 2 N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (hupper : ∀ T i, i ∉ T → (familyOcc T i).2.1.length ≤
      (n - 46) * (familyRoots T i).toWord.length)

include hSigned hTables hm hn hbound hprev hupper

/-- Actual rank-two table pairs retain all but two periods. The given
two-neighbour face is realized before applying the strengthened length bound. -/
theorem rank_two_certification_complement_measure_gt_sub_two (j : Fin N) (l q : Bool) :
    (n : ℚ) - 2 < cost j l false q + cost j l true q := by
  classical
  obtain ⟨T, hT, hLeft, hRight⟩ := exists_cover_neighbour_mask j l q
  have hj : j ∉ T := fun h => Finset.notMem_erase j Finset.univ (hT h)
  have hSource := (hSigned.side T j).unprocessed hj
  have hLen : (familyRoots T j).toWord.length = lengths j := by
    simpa only [hSource.2] using (hSigned.side T j).period_length
  have hPair := hSigned.marked_complement_pair hupper (insert j T) j (Finset.mem_insert_self j T)
  have hRaw := hPair.rank_two_length_gt_sub_two hm hn hbound hprev
  rw [Finset.erase_insert hj, hLen, ← hSource.1] at hRaw
  have hRat := (Nat.cast_lt (α := ℚ)).mpr hRaw
  have h2n : 2 ≤ n := (Nat.le_add_right 2 489).trans hbound
  rw [Nat.cast_mul, Nat.cast_sub h2n, Nat.cast_ofNat, Nat.cast_add] at hRat
  have hPos : (0 : ℚ) < lengths j := Nat.cast_pos.mpr (hTables.period_pos j)
  have hMeasure := (lt_div_iff₀ hPos).mpr hRat
  rw [add_div] at hMeasure
  have hFalse := hTables.represents j false T l q hT hLeft hRight
  have hTrue := hTables.represents j true T l q hT hLeft hRight
  simp only [Bool.false_eq_true, ite_false] at hFalse
  simp only [ite_true] at hTrue
  rw [hFalse, hTrue] at hMeasure
  exact hMeasure

/-- The stronger rank-two complement budget gives processed-side
eligibility from any stated allowance for the two neighbour changes.
The proof uses no bound on the period or its denominator. -/
theorem rank_two_processed_sides_eligible_of_prepared_baseline
    (baseline variation floor : ℚ)
    (hBudget : (baseline + variation) + floor ≤ (n : ℚ) - 2)
    (hOriginal : ∀ j, cost j false false false ≤ baseline)
    (hVariation : ∀ j l q, cost j l false q ≤ cost j false false false + variation)
    (base : Finset (Fin N)) : ∀ j ∈ base,
      floor * (lengths j : ℚ) ≤ ((signedOcc base j).2.1.length : ℚ) := by
  classical
  let choice := fun k : ℕ => if hk : k < N then if (⟨k, hk⟩ : Fin N) ∈ base then true else false
      else false
  have hMask : (Finset.univ.filter (fun i : Fin N => choice i.val = true)) = base := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, choice, dite_eq_left i.isLt, Fin.eta]
    by_cases hi : i ∈ base
    · simp only [hi, ite_true]
    · simp only [hi, ite_false, Bool.false_eq_true]
  intro j hj
  have hOwn : choice j.val = true := by
    simp only [choice, dite_eq_left j.isLt, Fin.eta, hj, ite_true]
  let l := choice (j.val - 1)
  let q := choice (j.val + 1)
  have hMeasure := rank_certification_measure_of_choice hTables choice j
  rw [hMask, hOwn] at hMeasure
  have hSum := rank_two_certification_complement_measure_gt_sub_two hSigned hTables
    hm hn hbound hprev hupper j l q
  have hFirst : cost j l false q ≤ baseline + variation :=
    (hVariation j l q).trans (add_le_add (hOriginal j) le_rfl)
  have hSecond : (baseline + variation) + floor < (baseline + variation) + cost j l true q :=
    (hBudget.trans_lt hSum).trans_le (add_le_add hFirst le_rfl)
  have hFloor := (lt_of_add_lt_add_left hSecond).le
  change ((signedOcc base j).2.1.length : ℚ) / lengths j = cost j l true q at hMeasure
  rw [← hMeasure] at hFloor
  exact (le_div_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j) : (0 : ℚ) < lengths j)).mp hFloor

end MeasureTables

end BurnsideX.Proof
