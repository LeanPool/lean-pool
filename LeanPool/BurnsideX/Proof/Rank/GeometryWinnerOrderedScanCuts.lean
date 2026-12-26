/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorNormalizationIngredients
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedMiddleOutsideTurns
public import LeanPool.BurnsideX.ART.Semicanonical.ClosedLabelWindow
public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerCommonAnyScanTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedCanonicalPrefixChains
public import LeanPool.BurnsideX.Proof.Rank.ChosenBoundaryObserver
public import LeanPool.BurnsideX.Proof.Rank.PeriodicCertificationCoveredCount
public import LeanPool.BurnsideX.ART.Word.AffinePositionCount
public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkTranslation
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparedSeamUniqueness
public import LeanPool.BurnsideX.Proof.Semicanonical.RephasedWinnerScan
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # How an ordered scan changes the cuts of a winner -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A winner which selects the complementary orientation cannot have a
marginal original row. The strict separation holds for any two choices of
neighbour bits, including the two admissible minima of the winner run. -/
private theorem rank_certification_original_rows_ge_seventyeight_of_true_winner
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hn : 491 ≤ n) (j : Fin N) (l₁ q₁ l₀ q₀ : Bool)
    (hWinner : cost j l₁ true q₁ ≤ cost j l₀ false q₀) :
    ∀ l q, 78 ≤ cost j l false q := by
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hn
  have hNumeral : (140 : ℚ) + 169 ≤ 491 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (Nat.cast_le.mpr (Nat.le_add_right 309 182) : ((140 + 169 : ℕ) : ℚ) ≤ (491 : ℕ))
  have hcompare : (140 : ℚ) ≤ (n : ℚ) - 169 :=
    (le_sub_iff_add_le).mpr (hNumeral.trans hnQ)
  intro l q
  by_contra hnot
  obtain ⟨hShort, hLong⟩ := rank_certification_marginal_side_bounds hTables j l false q
      (lt_of_not_ge hnot)
  have hTrue : (n : ℚ) - 169 < cost j l₁ true q₁ := hLong l₁ q₁
  exact (not_lt_of_ge hcompare) ((hTrue.trans_le hWinner).trans (hShort l₀ q₀))

/-- At an actual processed inverse label, a bound at the reverse corner
excludes a marginal original row in every configuration. -/
private theorem rank_certification_original_rows_ge_seventyeight_of_inverse_measure_le
    {m n N : ℕ} {lengths : Fin N → ℕ}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (base : Finset (Fin N)) (j : Fin N) (hj : j ∈ base)
    (hReverse : ((signedOcc base j).2.1.length : ℚ) / lengths j ≤ (n : ℚ) - 169) :
    ∀ l q, 78 ≤ cost j l false q := by
  obtain ⟨l₁, q₁, hrow⟩ := hTables.exists_row_at_corner base j
  simp only [hj, ite_true] at hrow
  rw [hrow] at hReverse
  intro l q
  by_contra hnot
  have h := (rank_certification_marginal_side_bounds hTables j l false q (lt_of_not_ge hnot)).2 l₁
      q₁
  exact (not_lt_of_ge hReverse) h

end BurnsideX.Proof

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem card_le_three_of_subset_neighbours (s : Finset ℕ) (y : ℕ)
    (hs : ∀ x ∈ s, x = y ∨ x + 1 = y ∨ y + 1 = x) : s.card ≤ 3 := by
  have hsub : s ⊆ {y, y - 1, y + 1} := by
    intro x hx
    rcases hs x hx with h | h | h
    · rw [h]
      exact Finset.mem_insert_self y _
    · have hxy : x = y - 1 := by rw [← h, Nat.add_sub_cancel]
      exact Finset.mem_insert_of_mem (hxy.symm ▸ Finset.mem_insert_self (y - 1) _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm))
  apply (Finset.card_le_card hsub).trans
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])))

private theorem card_neighbours_le_two_of_separated
    (test : Finset ℕ) (hgap : ∀ x ∈ test, x + 1 ∉ test)
    (y : ℕ) (s : Finset ℕ) (hsub : s ⊆ test)
    (hs : ∀ x ∈ s, x = y ∨ x + 1 = y ∨ y + 1 = x) : s.card ≤ 2 := by
  by_cases hy : y ∈ test
  · have hsmall : s.card ≤ 1 := by
      apply (Finset.card_le_one_iff_subset_singleton).mpr
      refine ⟨y, ?_⟩
      intro x hx
      rcases hs x hx with h | h | h
      · exact Finset.mem_singleton.mpr h
      · exact False.elim (hgap x (hsub hx) (h.symm ▸ hy))
      · exact False.elim (hgap y hy (h ▸ hsub hx))
    exact hsmall.trans (Nat.le_succ 1)
  · have hpair : s ⊆ {y - 1, y + 1} := by
      intro x hx
      rcases hs x hx with h | h | h
      · exact False.elim (hy (h ▸ hsub hx))
      · have hxy : x = y - 1 := by rw [← h, Nat.add_sub_cancel]
        exact hxy.symm ▸ Finset.mem_insert_self (y - 1) _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
    exact (Finset.card_le_card hpair).trans
      ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton]))

private theorem card_neighbours_le_one_of_outside_interval
    (s : Finset ℕ) (y low high : ℕ) (hsub : s ⊆ Finset.Ico low high)
    (hy : y ∉ Finset.Ico low high)
    (hs : ∀ x ∈ s, x = y ∨ x + 1 = y ∨ y + 1 = x) : s.card ≤ 1 := by
  apply (Finset.card_le_one_iff_subset_singleton).mpr
  by_cases hlo : low ≤ y
  · have hhi : high ≤ y := le_of_not_gt (fun h => hy (Finset.mem_Ico.mpr ⟨hlo, h⟩))
    refine ⟨y - 1, ?_⟩
    intro x hx
    have hxhi := (Finset.mem_Ico.mp (hsub hx)).2
    rcases hs x hx with h | h | h
    · exact False.elim ((not_lt_of_ge hhi) (h ▸ hxhi))
    · exact Finset.mem_singleton.mpr (by rw [← h, Nat.add_sub_cancel])
    · have hsuc : y + 1 < high := by rw [h]; exact hxhi
      exact False.elim ((not_lt_of_ge (hhi.trans (Nat.le_succ y))) hsuc)
  · have hylow : y < low := lt_of_not_ge hlo
    refine ⟨y + 1, ?_⟩
    intro x hx
    have hxlo := (Finset.mem_Ico.mp (hsub hx)).1
    rcases hs x hx with h | h | h
    · exact False.elim (hlo (h ▸ hxlo))
    · have hxy : x < y := by rw [← h]; exact Nat.lt_succ_self x
      exact False.elim ((not_lt_of_ge hxlo) (hxy.trans hylow))
    · exact Finset.mem_singleton.mpr h.symm

/-- Every missing element is next to a processed common label. Spaced test
indices contribute at most two markers per common label. For consecutive test
indices only the processed labels that are themselves tested can contribute
more than one marker. -/
private theorem prepared_periodic_labels_card_le_of_processed_neighbours
    (common processed : Finset ℕ) (first period count : ℕ) (hperiod : 0 < period)
    (hProcessed : processed ⊆ common)
    (hMissing : ∀ x ∈ (Finset.range count).image (fun q => first + q * period), x ∉ common →
      ∃ y ∈ processed, x + 1 = y ∨ y + 1 = x) :
    count ≤ if period = 1 then
      common.card + 2 * (processed ∩ (Finset.range count).image (fun q => first + q * period)).card
    else 2 * common.card := by
  classical
  let test := (Finset.range count).image (fun q => first + q * period)
  change count ≤ if period = 1 then common.card + 2 * (processed ∩ test).card else 2 * common.card
  have hTestCard : test.card = count := by
    change ((Finset.range count).image (fun q => first + q * period)).card = count
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro x y hxy
    exact Nat.eq_of_mul_eq_mul_right hperiod (Nat.add_left_cancel hxy)
  let cover (y : ℕ) := test.filter (fun x => x = y ∨ (y ∈ processed ∧ (x + 1 = y ∨ y + 1 = x)))
  have hCoverSubset : test ⊆ common.biUnion cover := by
    intro x hx
    by_cases hxc : x ∈ common
    · exact Finset.mem_biUnion.mpr ⟨x, hxc, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
    · obtain ⟨y, hy, hadj⟩ := hMissing x hx hxc
      exact Finset.mem_biUnion.mpr ⟨y, hProcessed hy, Finset.mem_filter.mpr ⟨hx, Or.inr ⟨hy, hadj⟩⟩⟩
  have hCounting : count ≤ ∑ y ∈ common, (cover y).card := by
    rw [← hTestCard]
    exact (Finset.card_le_card hCoverSubset).trans Finset.card_biUnion_le
  have hTestSub (y : ℕ) : cover y ⊆ test := fun _ hx => (Finset.mem_filter.mp hx).1
  have hNear (y : ℕ) : ∀ x ∈ cover y, x = y ∨ x + 1 = y ∨ y + 1 = x := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  by_cases hOne : period = 1
  · rw [ite_eq_left hOne]
    have hInterval : test = Finset.Ico first (first + count) := by
      ext x
      constructor
      · intro hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
        rw [hOne, Nat.mul_one]
        exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Finset.mem_range.mp
            hq) _⟩
      · intro hx
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
        have heq : first + (x - first) = x := Nat.add_sub_of_le hlo
        refine Finset.mem_image.mpr ⟨x - first, Finset.mem_range.mpr ?_, ?_⟩
        · exact Nat.lt_of_add_lt_add_left (heq.symm ▸ hhi)
        · simpa only [hOne, Nat.mul_one] using heq
    have hTerm (y : ℕ) : (cover y).card ≤ 1 + if y ∈ processed ∩ test then 2 else 0 := by
      by_cases hp : y ∈ processed
      · by_cases ht : y ∈ test
        · rw [ite_eq_left (Finset.mem_inter.mpr ⟨hp, ht⟩)]
          exact card_le_three_of_subset_neighbours (cover y) y (hNear y)
        · rw [ite_eq_right (fun h => ht (Finset.mem_inter.mp h).2), Nat.add_zero]
          exact card_neighbours_le_one_of_outside_interval (cover y) y first (first + count)
            (hInterval ▸ hTestSub y) (hInterval ▸ ht) (hNear y)
      · rw [ite_eq_right (fun h => hp (Finset.mem_inter.mp h).1), Nat.add_zero]
        apply (Finset.card_le_one_iff_subset_singleton).mpr
        refine ⟨y, ?_⟩
        intro x hx
        apply Finset.mem_singleton.mpr
        rcases (Finset.mem_filter.mp hx).2 with h | ⟨h, _⟩
        · exact h
        · exact False.elim (hp h)
    apply hCounting.trans ((Finset.sum_le_sum fun y _ => hTerm y).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const]
    simp only [Nat.nsmul_eq_mul, Nat.mul_one]
    apply Nat.add_le_add_left
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    exact fun _ hy => (Finset.mem_filter.mp hy).2
  · rw [ite_eq_right hOne]
    have htwo : 2 ≤ period := Nat.succ_le_of_lt (lt_of_le_of_ne hperiod (Ne.symm hOne))
    have hGap (x : ℕ) (hx : x ∈ test) : x + 1 ∉ test := by
      intro hx'
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q', _, hq'⟩ := Finset.mem_image.mp hx'
      have hlt : first + q * period < first + q' * period := hq'.symm ▸ Nat.lt_succ_self _
      have hq : q < q' := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left hlt)
      have hstep : (q + 1) * period ≤ q' * period := Nat.mul_le_mul_right _ hq
      have htwoStep : first + (q * period + 2) ≤ first + q' * period :=
        Nat.add_le_add_left ((Nat.add_le_add_left htwo _).trans
          (by simpa only [Nat.add_mul, Nat.one_mul] using hstep)) _
      rw [hq', ← Nat.add_assoc] at htwoStep
      exact Nat.not_succ_le_self _ htwoStep
    apply hCounting.trans ((Finset.sum_le_sum fun y _ =>
      card_neighbours_le_two_of_separated test hGap y (cover y) (hTestSub y) (hNear y)).trans ?_)
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- Eleven translated central labels cannot be covered by five surviving
labels with at most two processed translates. A missing translate may use
either adjacent processed common label as its witness. -/
private theorem prepared_eleven_periodic_labels_impossible_of_two_processed
    (common processed : Finset ℕ) (first period : ℕ) (hperiod : 0 < period)
    (hcommon : common.card ≤ 5) (hProcessed : processed ⊆ common)
    (hTwo : (processed ∩ (Finset.range 11).image (fun q => first + q * period)).card ≤ 2)
    (hMissing : ∀ x, first ≤ x → x ≤ first + (11 - 1) * period → x ∉ common →
      ∃ y ∈ processed, x + 1 = y ∨ y + 1 = x) : False := by
  have hcount := prepared_periodic_labels_card_le_of_processed_neighbours
    common processed first period 11 hperiod hProcessed (by
      intro x hx hxNot
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact hMissing _ (Nat.le_add_right _ _) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hq))) _) hxNot)
  by_cases hOne : period = 1
  · rw [ite_eq_left hOne] at hcount
    exact (Nat.not_succ_le_self 10) (hcount.trans
      ((Nat.add_le_add hcommon (Nat.mul_le_mul_left 2 hTwo)).trans (Nat.le_succ 9)))
  · rw [ite_eq_right hOne] at hcount
    exact (Nat.not_succ_le_self 10) (hcount.trans (Nat.mul_le_mul_left 2 hcommon))

/-- Bound the tested processed range by the old labels that can be marginal. -/
private theorem card_le_of_mapped_membership {β : Type*} {N K : ℕ}
    (old : Fin K → Fin N) (new : Fin K → β)
    (hOld : Function.Injective old) (test : Finset β) (bad : Finset (Fin N))
    (hLift : ∀ y ∈ test, ∃ k, new k = y ∧ old k ∈ bad) : test.card ≤ bad.card := by
  classical
  let indices := Finset.univ.filter (fun k => old k ∈ bad)
  have hTest : test ⊆ indices.image new := by
    intro y hy
    obtain ⟨k, rfl, hk⟩ := hLift y hy
    exact Finset.mem_image_of_mem new (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hBad : indices.image old ⊆ bad := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hk).2
  calc
    test.card ≤ (indices.image new).card := Finset.card_le_card hTest
    _ ≤ indices.card := Finset.card_image_le
    _ = (indices.image old).card := (Finset.card_image_of_injective _ hOld).symm
    _ ≤ bad.card := Finset.card_le_card hBad

end BurnsideX.Proof

/-! # The actual two certification scans and their three-mark open middle

Construct all cuts and endpoint marks together. Counting the two inner
endpoints as central marks is a separate proved finite-set deduction.
-/


namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

open scoped symmDiff

/-- Read the actual arbitrary-mask toggle before invoking the finite policy.
Noninteraction makes both endpoint rows constant, so a literal body-length
change is an actual essential edge even at a rebased corner. -/
private theorem prepared_interaction_of_body_toggle_length_change
    {m n s N : ℕ} {lengths : Fin N → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ} {sequence : ℕ → Bool}
    {interacts : Fin N → Fin N → Prop} {allowedLeft allowedRight : Fin N → Bool → Prop}
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores
          sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (T : Finset (Fin N)) (i j : Fin N) (hne : i ≠ j)
    (hChange : (signedOcc T j).2.1.length ≠
      (signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length) :
    (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ interacts i j := by
  classical
  have hAdjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    by_contra hnot
    have hSame := ((rank_certification_signed_toggle_transport hSigned T i j hne).noninteracting
        hnot).1
    exact hChange (congrArg List.length hSame.symm)
  refine ⟨hAdjacent, ?_⟩
  by_contra hnot
  have hnotReverse : ¬interacts j i := by
    intro hji
    obtain ⟨hne', U, hU, hEffect⟩ := (hPolicy.interaction j i).mp hji
    apply hnot
    exact (hPolicy.interaction i j).mpr
      ⟨hne'.symm, U, by simpa only [Finset.pair_comm] using hU, Or.symm hEffect⟩
  have hIrrelevant := rank_winner_certified_irrelevant_rows hSigned hTables hPolicy
  let choice := fun p : ℕ => if hp : p < N then
    if (⟨p, hp⟩ : Fin N) ∈ T then true else false else false
  have hMask : Finset.univ.filter (fun k : Fin N => choice k.val = true) = T := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, choice, dite_eq_left k.isLt, Fin.eta]
    by_cases hk : k ∈ T <;> simp only [hk, ite_true, ite_false, Bool.false_eq_true, iff_self]
  have hBase := rank_certification_measure_of_choice hTables choice j
  rw [hMask] at hBase
  have hRatio : ((signedOcc T j).2.1.length : ℚ) / (lengths j : ℚ) =
      ((signedOcc (if i ∈ T then T.erase i else insert i T) j).2.1.length : ℚ) /
        (lengths j : ℚ) := by
    rcases hAdjacent with hBefore | hAfter
    · have hCover : i ⋖ j := by
        rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
        exact hBefore
      have hNone : ∀ k, k ⋖ j → ¬interacts k j := by
        intro k hk
        have hki : k = i := hk.unique_left hCover
        simpa only [hki] using hnot
      have hConstant := hIrrelevant.1 j hNone
      have hToggle := rank_certification_measure_after_previous_choice_toggle hTables choice i j
          hBefore
      dsimp only at hToggle
      rw [hMask] at hToggle
      exact hBase.trans ((hConstant _ _ _).trans ((hConstant _ _ _).symm.trans hToggle.symm))
    · have hCover : j ⋖ i := by
        rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
        exact hAfter
      have hNone : ∀ k, j ⋖ k → ¬interacts j k := by
        intro k hk
        have hki : k = i := hk.unique_right hCover
        simpa only [hki] using hnotReverse
      have hConstant := hIrrelevant.2 j hNone
      have hToggle := rank_certification_measure_after_next_choice_toggle hTables choice j i
          hAfter.symm
      dsimp only at hToggle
      rw [hMask] at hToggle
      exact hBase.trans ((hConstant _ _ _).trans ((hConstant _ _ _).symm.trans hToggle.symm))
  exact hChange (Nat.cast_injective ((div_left_inj₀
    (show (lengths j : ℚ) ≠ 0 from ne_of_gt (Nat.cast_pos.mpr (hTables.period_pos j)))).mp hRatio))

/-- The initial essential pair is constructed from the SAME marked cube,
including an arbitrary processed base. No chosen-cap alignment is assumed. -/
private theorem prepared_initial_edge_of_rebased_cube
    {m n s N M K : ℕ} {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ} {sequence : ℕ → Bool}
    {interacts : Fin N → Fin N → Prop} {otherInteracts : Fin M → Fin M → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores
          sideCoreRoots)
    (hOtherSigned : RankCertificationSignedFamilyHypotheses m n s M
      (fun i j : Fin M => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      otherLengths otherWords otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n s N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight interacts allowedLeft allowedRight)
    (hOtherPolicy : RankWinnerCertifiedPolicyHypotheses m n s M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight otherInteracts
      otherAllowedLeft otherAllowedRight)
    (f : Fin K → Fin N) (g : Fin K → Fin M) (hf : StrictMono f) (hg : StrictMono g)
    (base : Finset (Fin M))
    (hCube : ∀ T : Finset (Fin K), ∀ k,
      (signedOcc (T.image f) (f k)).2.1 =
        (otherSignedOcc (base ∆ T.image g) (g k)).2.1)
    (i j : Fin K) (hij : i < j) (hInteraction : interacts (f i) (f j)) :
    g i ⋖ g j ∧ otherInteracts (g i) (g j) := by
  classical
  obtain ⟨hne, T, hT, hChange⟩ := (rank_winner_interaction_iff_body_change
    hSigned sequence interacts allowedLeft allowedRight hPolicy (f i) (f j)).mp hInteraction
  let U := Finset.univ.filter (fun k : Fin K => f k ∈ T)
  have hImage : U.image f = T := by
    ext k
    constructor
    · intro hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      exact (Finset.mem_filter.mp hq).2
    · intro hk
      rcases Finset.mem_insert.mp (hT hk) with heq | heq
      · subst k
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      · have heq' := Finset.mem_singleton.mp heq
        subst k
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have hBase (k : Fin K) : (signedOcc T (f k)).2.1.length =
      (otherSignedOcc (base ∆ U.image g) (g k)).2.1.length := by
    simpa only [hImage] using congrArg List.length (hCube U k)
  have hFlipped (k q : Fin K) :
      (signedOcc (if f k ∈ T then T.erase (f k) else insert (f k) T) (f q)).2.1.length =
      (otherSignedOcc (if g k ∈ base ∆ U.image g then (base ∆ U.image g).erase (g k)
        else insert (g k) (base ∆ U.image g)) (g q)).2.1.length := by
    have hc := congrArg List.length (hCube (if k ∈ U then U.erase k else insert k U) q)
    rw [image_signed_toggle f hf.injective, hImage,
      rebased_image_toggle_eq_toggle g hg.injective base U k] at hc
    exact hc
  have hOrdered := hg hij
  have hResult : ((g i).val + 1 = (g j).val ∨ (g j).val + 1 = (g i).val) ∧
      otherInteracts (g i) (g j) := by
    rcases hChange with hChange | hChange
    · apply prepared_interaction_of_body_toggle_length_change hOtherSigned hOtherTables hOtherPolicy
        (base ∆ U.image g) (g i) (g j) (ne_of_lt hOrdered)
      simpa only [hBase j, hFlipped i j] using hChange
    · have hReverse := prepared_interaction_of_body_toggle_length_change hOtherSigned hOtherTables
        hOtherPolicy
        (base ∆ U.image g) (g j) (g i) (ne_of_gt hOrdered)
        (by simpa only [hBase i, hFlipped j i] using hChange)
      refine ⟨hReverse.1.symm, ?_⟩
      obtain ⟨hNe, V, hV, hEffect⟩ := (hOtherPolicy.interaction (g j) (g i)).mp hReverse.2
      exact (hOtherPolicy.interaction (g i) (g j)).mpr
        ⟨hNe.symm, V, by simpa only [Finset.pair_comm] using hV, Or.symm hEffect⟩
  refine ⟨?_, hResult.2⟩
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  have hAdj := hResult.1
  change (g i).val < (g j).val at hOrdered
  omega

/-- Compose the actual source scan and common cube: both target initial-edge
premises are proved here before invoking the checked all-status realizer. -/
theorem prepared_output_scan_of_actual_source_scan {m n r N M K : ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)} {sequence : ℕ → Bool}
    (hOldOrder : StrictMono oldIndex) (hNewOrder : StrictMono newIndex)
    (hMarks : ∀ (U : Finset (Fin K)) (j : Fin K),
      signedOcc (U.image oldIndex) (oldIndex j) =
        otherSignedOcc (baseNew ∆ U.image newIndex) (newIndex j))
    (hPeriods : ∀ j, lengths (oldIndex j) = otherLengths (newIndex j))
    (hOldMarginal : ∀ i : Fin N, (∀ j, oldIndex j ≠ i) → ∃ l q, cost i l false q < 78)
    (hNewMarginal : ∀ i : Fin M, (∀ j, newIndex j ≠ i) → ∃ l q, otherCost i l false q < 78)
    (hBaseCovered : baseNew ⊆ Finset.univ.image newIndex)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (hlocal : ∀ S i j, i ≠ j → ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (signedOcc (if i ∈ S then S.erase i else insert i S) j).2.1.length =
        (signedOcc S j).2.1.length)
    (hSourceSigned : RankCertificationSignedFamilyHypotheses m n r N
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores
          sideCoreRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r M
      (fun i j : Fin M => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      otherLengths otherWords otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (sourceInteracts : Fin N → Fin N → Prop)
    (sourceAllowedLeft sourceAllowedRight : Fin N → Bool → Prop)
    (interacts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin M → Bool → Prop)
    (hSourcePolicy : RankWinnerCertifiedPolicyHypotheses m n r N sequence lengths words signedOcc
        signedRoots
      signedLeft signedRight sourceInteracts sourceAllowedLeft sourceAllowedRight)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r M sequence otherLengths otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight interacts allowedLeft
          allowedRight)
    (hbound : 491 ≤ n) (j i : Fin K)
    (hOldCover : oldIndex j ⋖ oldIndex i)
    (hSourceEssential : sourceInteracts (oldIndex j) (oldIndex i))
    {t : ℕ} {ha : (oldIndex j).val + 1 < N} {b : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      (oldIndex j).val t ha b (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0)
      g mask W) :
    ∃ (hStart : (newIndex j).val + 1 < M) (t' : ℕ) (g' : ℕ → Bool)
      (mask' : Finset (Fin M)) (W' : FreeGroup (Fin m)),
    ∃ _hNewScan : RankCertificationScanWordHypotheses m n r M otherLengths otherWords
      otherSignedOcc otherSignedRoots (newIndex j).val t' hStart
      (if newIndex i ∈ baseNew then !b else b)
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if sequence q then 31 else 0) g' mask' W',
      (∀ x y : Fin M, x ⋖ y → (newIndex j).val ≤ x.val →
        y.val ≤ (newIndex j).val + t' → interacts x y) ∧
      ∃ (L : ℕ) (endpoint : Fin K),
        (L = t ∨ L + 1 = t) ∧
        (oldIndex endpoint).val = (oldIndex j).val + L ∧
        (newIndex endpoint).val = (newIndex j).val + L ∧
        (t' = L ∨ t' = L + 1) ∧
        (L + 1 = t → ∀ k, (oldIndex k).val ≠ (oldIndex j).val + t) := by
  have hji : j < i := hOldOrder.lt_iff_lt.mp hOldCover.lt
  obtain ⟨hNewCover, hNewEssential⟩ := prepared_initial_edge_of_rebased_cube
    hSourceSigned hSigned hOtherTables hSourcePolicy hPolicy oldIndex newIndex
    hOldOrder hNewOrder baseNew (fun T k => congrArg (fun o => o.2.1) (hMarks T k))
    j i hji hSourceEssential
  have hIrrelevant := (rank_winner_certified_irrelevant_rows hSigned hOtherTables hPolicy).2
  have hRows (x y : Fin M) (hxy : x ⋖ y) (hnot : ¬interacts x y) (l own q : Bool) :
      otherCost x l own q = otherCost x l own false := by
    apply hIrrelevant x
    intro k hk
    have hky : k = y := hk.unique_right hxy
    simpa only [hky] using hnot
  exact
      exists_rank_common_adjacent_right_scan_any_status_of_base_image_coverage_with_missing_terminal
    hOldOrder hNewOrder hMarks hPeriods hOldMarginal hNewMarginal hBaseCovered
    hTables hOtherTables hlocal hSigned interacts hRows hbound j i hOldCover
    hNewCover hNewEssential hScan

theorem prepared_output_scan_of_rephased_source_scan {m n r N M K : ℕ}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyOcc otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {otherFamilyRoots otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {lengths : Fin N → ℕ} {otherLengths : Fin M → ℕ}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {oldIndex : Fin K → Fin N} {newIndex : Fin K → Fin M}
    {baseNew : Finset (Fin M)}
    (hOldOrder : StrictMono oldIndex) (hNewOrder : StrictMono newIndex)
    (frozen : Finset (Fin N)) (hFrozenRange : ∀ k, oldIndex k ∉ frozen)
    (hMarks : ∀ (U : Finset (Fin K)) (j : Fin K),
      signedOcc (frozen ∪ U.image oldIndex) (oldIndex j) =
        otherSignedOcc (baseNew ∆ U.image newIndex) (newIndex j))
    (hPeriods : ∀ j, lengths (oldIndex j) = otherLengths (newIndex j))
    (hOldMarginal : ∀ i : Fin N, (∀ j, oldIndex j ≠ i) → ∃ l q, cost i l (if i ∈ frozen then true
        else false) q < 78)
    (hNewMarginal : ∀ i : Fin M, (∀ j, newIndex j ≠ i) → ∃ l q, otherCost i l false q < 78)
    (hBaseCovered : baseNew ⊆ Finset.univ.image newIndex)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hOtherTables : RankCertificationMeasureTablesHypotheses m n M otherLengths otherSignedOcc
        otherCost)
    (hSourceSigned : RankCertificationSignedFamilyHypotheses m n r N
      (fun i j : Fin N => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores
          sideCoreRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r M
      (fun i j : Fin M => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      otherLengths otherWords otherFamilyOcc otherFamilyRoots otherSignedOcc otherSignedRoots
      otherSignedLeft otherSignedRight otherSideCores otherSideCoreRoots)
    (sourceInteracts : Fin N → Fin N → Prop)
    (sourceAllowedLeft sourceAllowedRight : Fin N → Bool → Prop)
    (interacts : Fin M → Fin M → Prop)
    (allowedLeft allowedRight : Fin M → Bool → Prop)
    (hSourcePolicy : RankWinnerCertifiedPolicyHypotheses m n r N rankCertificationSequence lengths
        words signedOcc signedRoots
      signedLeft signedRight sourceInteracts sourceAllowedLeft sourceAllowedRight)
    (hPolicy : RankWinnerCertifiedPolicyHypotheses m n r M rankCertificationSequence otherLengths
        otherWords
      otherSignedOcc otherSignedRoots otherSignedLeft otherSignedRight interacts allowedLeft
          allowedRight)
    (mid : RankRephasedScanSource m n r N)
    (hMidLengths : ∀ j, lengths j = mid.lengths j)
    (hMidMarks : ∀ T j, signedOcc T j = mid.signedOcc (frozen ∆ T) j)
    (hbound : 491 ≤ n) (j i : Fin K)
    (hOldCover : oldIndex j ⋖ oldIndex i)
    (hSourceEssential : sourceInteracts (oldIndex j) (oldIndex i))
    {t : ℕ} {ha : (oldIndex j).val + 1 < N} {b : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin N)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r N lengths words signedOcc signedRoots
      (oldIndex j).val t ha b (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q
          then 31 else 0)
      g mask W) :
    ∃ (hStart : (newIndex j).val + 1 < M) (t' : ℕ) (g' : ℕ → Bool)
      (mask' : Finset (Fin M)) (W' : FreeGroup (Fin m)),
    ∃ _hNewScan : RankCertificationScanWordHypotheses m n r M otherLengths otherWords
      otherSignedOcc otherSignedRoots (newIndex j).val t' hStart
      (if newIndex i ∈ baseNew then !b else b)
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g' mask' W',
      (∀ x y : Fin M, x ⋖ y → (newIndex j).val ≤ x.val →
        y.val ≤ (newIndex j).val + t' → interacts x y) ∧
      ∃ (L : ℕ) (endpoint : Fin K),
        (L = t ∨ L + 1 = t) ∧
        (oldIndex endpoint).val = (oldIndex j).val + L ∧
        (newIndex endpoint).val = (newIndex j).val + L ∧
        (t' = L ∨ t' = L + 1) ∧
        (L + 1 = t → ∀ k, (oldIndex k).val ≠ (oldIndex j).val + t) := by
  classical
  have hRephasedMarks (T : Finset (Fin K)) (k : Fin K) :
      mid.signedOcc (T.image oldIndex) (oldIndex k) =
        otherSignedOcc (baseNew ∆ T.image newIndex) (newIndex k) := by
    have hUnion : frozen ∆ T.image oldIndex = frozen ∪ T.image oldIndex := by
      ext x
      by_cases hx : x ∈ T.image oldIndex
      · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hx
        have hMid := Finset.mem_image_of_mem oldIndex hk'
        simp only [Finset.mem_symmDiff, Finset.mem_union, hMid, hFrozenRange k', not_false_eq_true,
          false_and, true_and, false_or]
      · simp only [Finset.mem_symmDiff, Finset.mem_union, hx, not_false_eq_true,
          false_and, and_true, or_false]
    have hMid := hMidMarks (frozen ∆ T.image oldIndex) (oldIndex k)
    rw [symmDiff_symmDiff_cancel_left] at hMid
    have hMatch := hMarks T k
    rw [← hUnion] at hMatch
    exact hMid.symm.trans hMatch
  have hCosts := rank_complete_rebased_measure_rows hTables mid.data.tables frozen hMidLengths
      hMidMarks
  have hMidMarginal (x : Fin N) (hx : ∀ k, oldIndex k ≠ x) : ∃ l q, mid.cost x l false q < 78 := by
    obtain ⟨l, q, hSmall⟩ := hOldMarginal x hx
    refine ⟨rankRephasedBit frozen (x.val - 1) l, rankRephasedBit frozen (x.val + 1) q, ?_⟩
    rw [hCosts, rankRephasedBit_involutive, rankRephasedBit_involutive, rankRephasedBit_fin]
    exact hSmall
  have hMidLocal (T : Finset (Fin N)) (x y : Fin N) (hne : x ≠ y)
      (hNot : ¬(x.val + 1 = y.val ∨ y.val + 1 = x.val)) :
      (mid.signedOcc (if x ∈ T then T.erase x else insert x T) y).2.1.length =
        (mid.signedOcc T y).2.1.length :=
    congrArg List.length ((rank_certification_signed_toggle_transport mid.data.signed T x y
        hne).noninteracting hNot).1
  have hMidCube (T : Finset (Fin N)) (k : Fin N) :
      (signedOcc (T.image id) (id k)).2.1 = (mid.signedOcc (frozen ∆ T.image id) (id k)).2.1 :=
    congrArg (fun x => x.2.1) (hMidMarks (T.image id) (id k))
  obtain ⟨_, hMidEssential⟩ := prepared_initial_edge_of_rebased_cube
    hSourceSigned mid.data.signed mid.data.tables hSourcePolicy mid.data.policy id id
    strictMono_id strictMono_id frozen hMidCube (oldIndex j) (oldIndex i) hOldCover.lt
        hSourceEssential
  have hJI := hOldOrder.lt_iff_lt.mp hOldCover.lt
  obtain ⟨hNewCover, hNewEssential⟩ := prepared_initial_edge_of_rebased_cube
    mid.data.signed hSigned hOtherTables mid.data.policy hPolicy oldIndex newIndex
    hOldOrder hNewOrder baseNew (fun T k => congrArg (fun o => o.2.1) (hRephasedMarks T k))
    j i hJI hMidEssential
  let start := (oldIndex j).val
  let flip := fun q => rankRephasedBit frozen (start + q) false
  have hStep : start + 1 = (oldIndex i).val :=
    Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp hOldCover)
  have hFlipStart : flip 0 = false := by
    change rankRephasedBit frozen ((oldIndex j).val + 0) false = false
    rw [Nat.add_zero, rankRephasedBit_fin, ite_eq_right (hFrozenRange j)]
  have hFlipFirst : flip 1 = false := by
    change rankRephasedBit frozen (start + 1) false = false
    rw [hStep, rankRephasedBit_fin, ite_eq_right (hFrozenRange i)]
  have hRow (q : ℕ) (hq : 1 ≤ q) (hqt : q ≤ t) (l own right : Bool) :
      mid.cost ⟨start + q, (Nat.add_le_add_left hqt start).trans_lt hScan.end_bound⟩ l own right =
        cost ⟨start + q, (Nat.add_le_add_left hqt start).trans_lt hScan.end_bound⟩
          (if flip (q - 1) then !l else l) (if flip q then !own else own)
          (if flip (q + 1) then !right else right) := by
    have hBefore := rankRephasedBit_from_false frozen (start + (q - 1)) l
    have hHere := rankRephasedBit_from_false frozen (start + q) own
    have hAfter := rankRephasedBit_from_false frozen (start + (q + 1)) right
    have h := hCosts ⟨start + q, (Nat.add_le_add_left hqt start).trans_lt hScan.end_bound⟩ l own
        right
    change mid.cost _ l own right = cost _ (rankRephasedBit frozen (start + q - 1) l)
      (rankRephasedBit frozen (start + q) own) (rankRephasedBit frozen (start + q + 1) right) at h
    rw [Nat.add_sub_assoc hq, Nat.add_assoc start q 1, hBefore, hHere, hAfter] at h
    exact h
  obtain ⟨_, _, _, hMidScan, _, _⟩ := exists_rank_certification_scan_same_length_rephase
    hTables mid.data.signed mid.data.tables ha hScan.end_bound hScan flip hFlipStart hRow
  simp only [hFlipFirst, Bool.false_eq_true, ite_false] at hMidScan
  have hIrrelevant := (rank_winner_certified_irrelevant_rows hSigned hOtherTables hPolicy).2
  have hRows (x y : Fin M) (hxy : x ⋖ y) (hnot : ¬interacts x y) (l own q : Bool) :
      otherCost x l own q = otherCost x l own false := by
    apply hIrrelevant x
    intro k hk
    have hky : k = y := hk.unique_right hxy
    simpa only [hky] using hnot
  exact
      exists_rank_common_adjacent_right_scan_any_status_of_base_image_coverage_with_missing_terminal
    hOldOrder hNewOrder hRephasedMarks (fun k => (hMidLengths (oldIndex k)).symm.trans (hPeriods k))
    hMidMarginal hNewMarginal hBaseCovered mid.data.tables hOtherTables hMidLocal hSigned
        interacts hRows
    hbound j i hOldCover hNewCover hNewEssential hMidScan

/-- The actual old prefix cap has no interior long label. Two long labels
meeting it would share the same sixteen-period trace before the same cut. -/
private theorem prepared_free_suffix_prefix_cuts
    {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (A : FreeGroup (Fin m)) (P E : List (Fin m × Bool)) (hword : A.toWord = P ++ E)
    (hFree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 15 b.toWord).flatten <:+: E)
    (occ : Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (roots : Fin N → FreeGroup (Fin m)) (hOrdered : StrictMono (fun i => (occ i).1.length))
    (hMarks : ∀ i, IsMaximalRankOccurrence n s A (occ i).1 (occ i).2.1 (occ i).2.2 ∧
      roots i ^ n ∈ relators n s ∧ ∃ K : ℕ,
        (occ i).2.1 <+: (List.replicate K (roots i).toWord).flatten ∧
          78 * (roots i).toWord.length ≤ (occ i).2.1.length) :
    (∀ i, (occ i).1.length < P.length) ∧
      ∀ i j, i < j → (occ i).1.length + (occ i).2.1.length < P.length := by
  have hFree46 : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n s →
      ¬(List.replicate 46 b.toWord).flatten <:+: E := by
    intro b hb hsub
    exact hFree b hb ((flatten_replicate_prefix b.toWord (show 15 ≤ 46 by omega)).isInfix.trans
        hsub)
  have hRootPos (i : Fin N) : 0 < (roots i).toWord.length :=
    List.length_pos_iff.mpr (fun hnil =>
      (root_properties_of_pow_mem_relators n s (by omega) hs (roots i) (hMarks i).2.1).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hnil))
  have hTrace (i : Fin N) (hCross : P.length ≤ (occ i).1.length + (occ i).2.1.length) :
      (occ i).1.length + 16 * (roots i).toWord.length ≤ P.length := by
    obtain ⟨hmax, hb, K, hperiod, hlong⟩ := hMarks i
    have hMarkWord := ((isMaximalRankOccurrence_iff n s A _ _ _).mp hmax).2.1
    have hMarkLength := congrArg List.length hMarkWord
    have hTotalLength := congrArg List.length hword
    simp only [List.length_append] at hMarkLength hTotalLength
    have hOutside := free_middle_occurrence_has_boundary_trace m n hm hn hbound s hs hprev
      (roots i) hb K A.toWord (occ i).1 (occ i).2.1 (occ i).2.2 P E []
      hperiod hMarkWord (by simpa only [List.append_nil] using hword) hlong hCross
      (by omega) hFree46
    have hPositive := hRootPos i
    rcases hOutside with hLeft | hRight
    · exact hLeft
    · omega
  constructor
  · intro i
    by_cases hCross : P.length ≤ (occ i).1.length + (occ i).2.1.length
    · have h := hTrace i hCross
      have hPos := hRootPos i
      omega
    · omega
  · intro i j hij
    by_contra hnot
    have hCrossI : P.length ≤ (occ i).1.length + (occ i).2.1.length := by omega
    have hEnd := (hMarks i).1.end_lt_of_start_lt A
      (occ i).1 (occ i).2.1 (occ i).2.2 (occ j).1 (occ j).2.1 (occ j).2.2
      (hMarks j).1 (hOrdered hij)
    have hCrossJ : P.length ≤ (occ j).1.length + (occ j).2.1.length := by omega
    obtain ⟨hMaxI, hRelI, K, hPeriodI, _⟩ := hMarks i
    obtain ⟨hMaxJ, hRelJ, J, hPeriodJ, _⟩ := hMarks j
    obtain ⟨hLeft, _, _⟩ := hMaxI.eq_of_long_prefixes_at_cut m n hm hn hbound s hprev
      A (occ i).1 (occ i).2.1 (occ i).2.2 (occ j).1 (occ j).2.1 (occ j).2.2
      hMaxJ (roots i) (roots j) hRelI hRelJ K J hPeriodI hPeriodJ P.length
      (hTrace i hCrossI) (hTrace j hCrossJ) hCrossI hCrossJ
    have hStart := hOrdered hij
    change (occ i).1.length < (occ j).1.length at hStart
    have hLength := congrArg List.length hLeft
    omega

/-- Exact range omission can change eligibility only beside a processed
label; distant toggles leave the literal original body unchanged. -/
private theorem prepared_omitted_label_has_processed_neighbour
    {m n s M : ℕ} {lengths : Fin M → ℕ}
    {words : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n s M
      (fun i j : Fin M => i.val + 1 = j.val ∨ j.val + 1 = i.val)
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores
          sideCoreRoots)
    (T : Finset (Fin M)) (j : Fin M) (hj : j ∉ T)
    (hOriginal : 78 * lengths j ≤ (signedOcc ∅ j).2.1.length)
    (hShort : (signedOcc T j).2.1.length < 78 * lengths j) :
    ∃ k ∈ T, j.val + 1 = k.val ∨ k.val + 1 = j.val := by
  classical
  have hSubset : T ⊆ Finset.univ.erase j := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨fun hkj => hj (hkj ▸ hk), Finset.mem_univ k⟩
  have hLocal := rank_certification_signed_side_locality hSigned
    (by intro i k; simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]) false j T hSubset
  simp only [Bool.false_eq_true, ite_false] at hLocal
  by_contra hNo
  have hEmpty : T.filter (fun k => j.val + 1 = k.val ∨ k.val + 1 = j.val) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hkT, hAdj⟩ := Finset.mem_filter.mp hk
    exact hNo ⟨k, hkT, hAdj⟩
  rw [hEmpty] at hLocal
  have hSame := congrArg List.length hLocal.1
  omega

/-- At most one surviving old label beyond the actual common endpoint
leaves at most four new tail labels: that label, its two neighbours and the
possible successor of the endpoint. This counts actual new indices. -/
private theorem prepared_tail_bound_of_single_common_successor
    {M K : ℕ} (f : Fin K → Fin M) (hf : StrictMono f)
    (endpoint last : Fin K) (base : Finset (Fin M))
    (hBase : base ⊆ Finset.univ.image f)
    (hLast : ∀ k, endpoint < k → k = last)
    (hMissing : ∀ j : Fin M, (∀ k, f k ≠ j) →
      ∃ i ∈ base, j.val + 1 = i.val ∨ i.val + 1 = j.val) :
    M ≤ (f endpoint).val + 5 := by
  classical
  have hPosition (j : Fin M) (hj : (f endpoint).val < j.val) :
      j.val = (f endpoint).val + 1 ∨ j.val = (f last).val ∨
        j.val + 1 = (f last).val ∨ (f last).val + 1 = j.val := by
    by_cases hMatched : ∃ k, f k = j
    · obtain ⟨k, rfl⟩ := hMatched
      have hk : endpoint < k := hf.lt_iff_lt.mp hj
      exact Or.inr (Or.inl (congrArg (fun k => (f k).val) (hLast k hk)))
    · have hNot : ∀ k, f k ≠ j := by intro k heq; exact hMatched ⟨k, heq⟩
      obtain ⟨i, hi, hAdj⟩ := hMissing j hNot
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hBase hi)
      by_cases hk : k ≤ endpoint
      · have hBefore := hf.monotone hk
        change (f k).val ≤ (f endpoint).val at hBefore
        exact Or.inl (by omega)
      · have hkLast : k = last := hLast k (by omega)
        rw [hkLast] at hAdj
        exact Or.inr (Or.inr hAdj)
  by_contra hLong
  let x : Fin M := ⟨(f endpoint).val + 2, by omega⟩
  let y : Fin M := ⟨(f endpoint).val + 5, by omega⟩
  have hx := hPosition x (by dsimp only [x]; omega)
  have hy := hPosition y (by dsimp only [y]; omega)
  dsimp only [x, y] at hx hy
  omega

/-- A selected old correcting cap cannot contain two whole copies of the
tested absent period. Higher ranks use the existing nesting marker; rank
two uses the actual selected rank-one two-run output. -/
private theorem prepared_selected_correction_not_double_power
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankConstructionHypotheses m n q triangles)
    (a d₁ d₂ d₃ : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hCyclic : IsCyclicallyCanonical n (s - 1) a)
    (hAbsent : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hTriangle : IsCanonicalTriangle n (s - 1) d₁ d₂ d₃)
    (hSelected : ∃ H K p q X : FreeGroup (Fin m),
      H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s - 1) ∧
        triangles (s - 1) H K = (p, q, X, d₁, d₂, d₃)) :
    ¬(List.replicate 2 a.toWord).flatten <:+: d₃.toWord := by
  intro hSub
  by_cases hTwo : s = 2
  · subst s
    obtain ⟨H, K, p, q, X, hH, hK, hTuple⟩ := hSelected
    have hShape := rankOne_selected_correction_shape (by omega : 0 < m) hn
      (hprev 1 (by omega)) H K p q X d₁ d₂ d₃ hH hK hTuple
    obtain ⟨c, d, I, J, hRuns⟩ := hShape.output
    have hLength := two_constant_runs_overlap_lt_two_periods a.toWord
      (List.replicate 2 a.toWord).flatten 2 I J c d
      (primitive_word_not_constant_of_pow_absent n 2 (by omega) a ha hAbsent)
      (List.infix_refl _) (by simpa only [hRuns] using hSub)
    simp only [PowerRemainder.length_flatten_replicate] at hLength
    omega
  · obtain ⟨b, _, _, hb, hMarker⟩ := exists_rank_relator_cyclicPowerSubword m n hm hn hbound s
      (by omega) (hprev (s - 1) le_rfl).toRankCoreHypotheses a ha hCyclic hAbsent
    obtain ⟨P, Q, hSplit⟩ := hMarker.power_isInfix_double
    have hDouble : (List.replicate 2 a.toWord).flatten = a.toWord ++ a.toWord := by
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    have hMarkerSub : (List.replicate 15 b.toWord).flatten <:+:
        (List.replicate 2 a.toWord).flatten := by
      refine ⟨P, Q, ?_⟩
      simpa only [hDouble] using hSplit
    exact (not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
      d₃ hTriangle.free.2.2 d₃.toWord (List.infix_refl _) b hb) (hMarkerSub.trans hSub)

private theorem prepared_origin_le_power_start_add_two
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ q, q ≤ s - 1 → RankConstructionHypotheses m n q triangles)
    (W a p d₁ d₂ d₃ : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hCyclic : IsCyclicallyCanonical n (s - 1) a)
    (hAbsent : a ^ n ∉ (⋃ q ≤ s, relators n q))
    (hTriangle : IsCanonicalTriangle n (s - 1) d₁ d₂ d₃)
    (hSelected : ∃ H K p q X : FreeGroup (Fin m),
      H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s - 1) ∧
        triangles (s - 1) H K = (p, q, X, d₁, d₂, d₃))
    (powerPrefix powerSuffix tail origin : List (Fin m × Bool)) (N : ℕ) (hN : 2 ≤ N)
    (hPower : W.toWord = powerPrefix ++ (List.replicate N a.toWord).flatten ++ powerSuffix)
    (hWord : W.toWord = p.toWord ++ d₃.toWord ++ tail)
    (hp : p.toWord.length ≤ powerPrefix.length)
    (hOrigin : origin.length ≤ p.toWord.length + d₃.toWord.length) :
    origin.length ≤ powerPrefix.length + 2 * a.toWord.length := by
  by_contra hLong
  have hFirstTwo : W.toWord = powerPrefix ++ (List.replicate 2 a.toWord).flatten ++
      ((List.replicate (N - 2) a.toWord).flatten ++ powerSuffix) := by
    rw [hPower, show N = 2 + (N - 2) by omega, List.replicate_add, List.flatten_append]
    simp only [show 2 + (N - 2) - 2 = N - 2 by omega, List.append_assoc]
  have hSub : (List.replicate 2 a.toWord).flatten <:+: d₃.toWord :=
    isInfix_of_literal_interval_containment W.toWord
      powerPrefix (List.replicate 2 a.toWord).flatten
        ((List.replicate (N - 2) a.toWord).flatten ++ powerSuffix)
      p.toWord d₃.toWord tail hFirstTwo hWord hp
      (by simp only [PowerRemainder.length_flatten_replicate]; omega)
  exact prepared_selected_correction_not_double_power hm hn hbound hs hprev a d₁ d₂ d₃
    ha hCyclic hAbsent hTriangle hSelected hSub

/-- The actual prefix scan and its at-most-five-label output tail cost at
most ten physical periodic positions, including the first two copies. -/
private theorem prepared_prefix_periodic_count_of_scan_and_short_tail
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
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
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ k ≤ r, relators n k))
    (P Q : List (Fin m × Bool)) (N : ℕ) (hN : 15 ≤ N)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (u : List (Fin m × Bool)) (phase : ℕ) (positions : Finset ℕ)
    (hPhase : phase < a.toWord.length)
    (hPositions : ∀ k ∈ positions, k < N ∧
      0 < phase + k * a.toWord.length ∧
      phase + k * a.toWord.length + u.length < N * a.toWord.length ∧
      ∃ j : Fin J, (familyOcc ∅ j).2.1 = u ∧
        (familyOcc ∅ j).1.length = P.length + phase + k * a.toWord.length)
    (hOrigin : (familyOcc ∅ ⟨start, by have := hScan.end_bound; omega⟩).1.length ≤
      P.length + 2 * a.toWord.length)
    (endpoint : Fin J) (hEndpoint : endpoint.val ≤ start + t)
    (hTail : J ≤ endpoint.val + 5) : positions.card ≤ 10 := by
  classical
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hnil => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hnil))
  let early := positions.filter (fun k => phase + k * a.toWord.length ≤ 2 * a.toWord.length)
  let proper := positions.filter (fun k => 2 * a.toWord.length < phase + k * a.toWord.length ∧
    P.length + phase + k * a.toWord.length < (familyOcc ∅ endpoint).1.length)
  let tail := positions.filter (fun k => 2 * a.toWord.length < phase + k * a.toWord.length ∧
    (familyOcc ∅ endpoint).1.length ≤ P.length + phase + k * a.toWord.length)
  have hEarlyRange : early.card ≤ (Finset.range 2).card := by
    by_cases hzero : phase = 0
    · apply Finset.card_le_card_of_injOn (fun k => k - 1)
      · intro k hk
        obtain ⟨hk, hcut⟩ := Finset.mem_filter.mp hk
        have hPositive := (hPositions k hk).2.1
        have hkLower : 1 ≤ k := by
          by_contra hnot
          have hkZero : k = 0 := by omega
          rw [hkZero, Nat.zero_mul, hzero, zero_add] at hPositive
          omega
        have hkUpper : k ≤ 2 := by
          by_contra hnot
          have hMul := Nat.mul_le_mul_right a.toWord.length (show 3 ≤ k by omega)
          rw [hzero, zero_add] at hcut
          omega
        apply Finset.mem_range.mpr
        change k - 1 < 2
        omega
      · intro k hk l hl heq
        change k - 1 = l - 1 at heq
        have hkPos := (hPositions k (Finset.mem_filter.mp hk).1).2.1
        have hlPos := (hPositions l (Finset.mem_filter.mp hl).1).2.1
        have hkNe : k ≠ 0 := by
          intro heq
          rw [heq, Nat.zero_mul, hzero, zero_add] at hkPos
          omega
        have hlNe : l ≠ 0 := by
          intro heq
          rw [heq, Nat.zero_mul, hzero, zero_add] at hlPos
          omega
        omega
    · have hSub : early ⊆ Finset.range 2 := by
        intro k hk
        have hcut := (Finset.mem_filter.mp hk).2
        apply Finset.mem_range.mpr
        by_contra hnot
        have hMul := Nat.mul_le_mul_right a.toWord.length (show 2 ≤ k by omega)
        omega
      exact Finset.card_le_card hSub
  have hEarly : early.card ≤ 2 := by simpa only [Finset.card_range] using hEarlyRange
  have hLate (k : ℕ) (hk : k ∈ proper) : 2 ≤ k := by
    have hcut := (Finset.mem_filter.mp hk).2.1
    by_contra hnot
    have hMul := Nat.mul_le_mul_right a.toWord.length (show k ≤ 1 by omega)
    omega
  let cropped := proper.image (fun k => k - 2)
  let P' := P ++ (List.replicate 2 a.toWord).flatten
  have hCropWord : A.toWord = P' ++ (List.replicate (N - 2) a.toWord).flatten ++ Q := by
    rw [hword, show N = 2 + (N - 2) by omega, List.replicate_add, List.flatten_append]
    simp only [P', show 2 + (N - 2) - 2 = N - 2 by omega, List.append_assoc]
  have hP' : P'.length = P.length + 2 * a.toWord.length := by
    simp only [P', List.length_append, PowerRemainder.length_flatten_replicate]
  have hCropSelected (k' : ℕ) (hk' : k' ∈ cropped) :
      0 < phase + k' * a.toWord.length ∧
      phase + k' * a.toWord.length + u.length < (N - 2) * a.toWord.length ∧
      ∃ j : Fin J, start < j.val ∧ j.val < start + t ∧
        (familyOcc ∅ j).2.1 = u ∧
        (familyOcc ∅ j).1.length = P'.length + phase + k' * a.toWord.length := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hk'
    obtain ⟨hkPosition, hLateCut, hEndCut⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, hPositive, hEnd, j, hBody, hPosition⟩ := hPositions k hkPosition
    have hK : k = 2 + (k - 2) := by have := hLate k hk; omega
    have hN' : N = 2 + (N - 2) := by omega
    have hShift : phase + k * a.toWord.length =
        2 * a.toWord.length + (phase + (k - 2) * a.toWord.length) := by
      conv_lhs => rw [hK, Nat.add_mul]
      omega
    have hOriginStart : (familyOcc ∅ ⟨start, by have := hScan.end_bound; omega⟩).1.length <
        (familyOcc ∅ j).1.length := by rw [hPosition]; omega
    have hStart : start < j.val := hFamily.ordered.lt_iff_lt.mp hOriginStart
    have hBeforeEndpoint : j < endpoint := hFamily.ordered.lt_iff_lt.mp
      (by rw [hPosition]; exact hEndCut)
    have hEndIndex : j.val < start + t := by have := hBeforeEndpoint; omega
    refine ⟨?_, ?_, j, hStart, hEndIndex, hBody, ?_⟩
    · rw [hShift] at hLateCut
      omega
    · rw [hShift, hN', Nat.add_mul] at hEnd
      omega
    · rw [hP', hPosition]
      omega
  have hCropped : cropped.card ≤ 3 :=
    rank_certification_covered_periodic_positions_card_le_three hm hn hbound hr hprev
      hFamily hNarrow hSigned hTables hScan a ha hacyc hnot P' Q (N - 2) (by omega)
      hCropWord u phase cropped hCropSelected (by simpa only [hP'] using hOrigin)
  have hProper : proper.card ≤ 3 := by
    have hCard : cropped.card = proper.card := Finset.card_image_iff.mpr (by
      intro k hk l hl hkl
      change k - 2 = l - 2 at hkl
      have hkBound := hLate k hk
      have hlBound := hLate l hl
      omega)
    omega
  let tailMarks := (Finset.Ici endpoint).image (familyOcc ∅)
  have hTailSub : tail ⊆ (Finset.range N).filter (fun k =>
      (P.length + phase) + k * a.toWord.length ∈ tailMarks.image (fun v => v.1.length)) := by
    intro k hk
    obtain ⟨hkPosition, _, hAfterCut⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkN, _, _, j, hBody, hPosition⟩ := hPositions k hkPosition
    have hj : endpoint ≤ j := hFamily.ordered.le_iff_le.mp (by rw [hPosition]; exact hAfterCut)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, ?_⟩
    exact Finset.mem_image.mpr ⟨familyOcc ∅ j,
      Finset.mem_image_of_mem _ (Finset.mem_Ici.mpr hj), hPosition⟩
  have hTailMarks : tailMarks.card ≤ 5 := by
    apply Finset.card_image_le.trans
    rw [Fin.card_Ici]
    omega
  have hTailCount : tail.card ≤ 5 := (Finset.card_le_card hTailSub).trans
    ((card_affine_positions_in_image_filter_le (Finset.range N) tailMarks (fun v => v.1.length)
      (P.length + phase) a.toWord.length hapos).trans hTailMarks)
  have hCover : positions ⊆ early ∪ proper ∪ tail := by
    intro k hk
    by_cases hEarlyCut : phase + k * a.toWord.length ≤ 2 * a.toWord.length
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,
        hEarlyCut⟩))
    · by_cases hBeforeCut : P.length + phase + k * a.toWord.length < (familyOcc ∅ endpoint).1.length
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hk, by omega, hBeforeCut⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, by omega, by omega⟩)
  have hCount := Finset.card_le_card hCover
  have hFirst := Finset.card_union_le early proper
  have hSecond := Finset.card_union_le (early ∪ proper) tail
  omega

/-- The actual free outgoing correction excludes an eligible mark
between its retained cut and the supplied processed observer. Its first
fifteen periods would lie wholly in that same correction. -/
private theorem prepared_no_long_mark_before_owner_in_free_cap
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (W : FreeGroup (Fin m)) (P D tail ownerL ownerBody ownerR markL markBody markR :
      List (Fin m × Bool))
    (hword : W.toWord = P ++ D ++ tail)
    (hFree : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n s →
      ¬(List.replicate 15 c.toWord).flatten <:+: D)
    (hOwner : IsMaximalRankOccurrence n s W ownerL ownerBody ownerR)
    (hMark : IsMaximalRankOccurrence n s W markL markBody markR)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n s) (hb : b ^ n ∈ relators n s)
    (K J : ℕ) (hOwnerPeriod : ownerBody <+: (List.replicate K a.toWord).flatten)
    (hMarkPeriod : markBody <+: (List.replicate J b.toWord).flatten)
    (hLong : 78 * b.toWord.length ≤ markBody.length)
    (hCut : ownerL.length ≤ P.length + D.length)
    (hAfter : P.length ≤ markL.length) (hBefore : markL.length < ownerL.length) : False := by
  have hEnd := (hMark.end_le_start_add_sixteen m n hm hn hbound s hs hprev
    W markL markBody markR ownerL ownerBody ownerR hOwner b a hb ha J K
    hMarkPeriod hOwnerPeriod hBefore).1
  have hCopies : (List.replicate 15 b.toWord).flatten <+: markBody :=
    List.prefix_of_prefix_length_le
      (flatten_replicate_prefix _ (show 15 ≤ J + 15 by omega))
      (hMarkPeriod.trans (flatten_replicate_prefix _ (show J ≤ J + 15 by omega)))
      (by simp only [PowerRemainder.length_flatten_replicate]; omega)
  obtain ⟨rest, hRest⟩ := hCopies
  have hMarkWord : W.toWord = markL ++ (List.replicate 15 b.toWord).flatten ++ (rest ++ markR) := by
    have h := ((isMaximalRankOccurrence_iff n s W markL markBody markR).mp hMark).2.1
    simpa only [← hRest, List.append_assoc] using h
  exact hFree b hb (isInfix_of_literal_interval_containment W.toWord markL
    (List.replicate 15 b.toWord).flatten (rest ++ markR) P D tail hMarkWord hword hAfter
    (by simp only [PowerRemainder.length_flatten_replicate]; omega))

/-- The given first selected tuple supplies its actual persistent free cap. -/
theorem prepared_first_processed_free_cap {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) {s : ℕ} (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A
      E
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      E
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots)
    (j : Fin N) (T : Finset (Fin N)) (hj : j ∈ T) (hmin : ∀ k ∈ T, j ≤ k)
    (P Q : FreeGroup (Fin m))
    (hChosen : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n s (words {j})
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 (familyRoots ∅ j) P Q) :
    ∃ D : FreeGroup (Fin m),
      P.toWord ++ D.toWord <+: (words T).toWord ∧
      (∀ c : FreeGroup (Fin m), c ^ n ∈ relators n s →
        ¬(List.replicate 15 c.toWord).flatten <:+: D.toWord) ∧
      (signedOcc T j).1.length ≤ P.toWord.length + D.toWord.length ∧
      ∀ (L u R : List (Fin m × Bool)), IsMaximalRankOccurrence n s (words T) L u R →
        ∀ (c : FreeGroup (Fin m)) (K : ℕ), c ^ n ∈ relators n s →
          u <+: (List.replicate K c.toWord).flatten → 78 * c.toWord.length ≤ u.length →
            P.toWord.length ≤ L.length → (signedOcc T j).1.length ≤ L.length := by
  classical
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hjActive : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hPeriodLength := (hFamily.stage ∅).period_length j hjActive
  obtain ⟨K, hPeriod⟩ := (hFamily.stage ∅).fractional j hjActive
  have hRel := (hFamily.stage ∅).relator j hjActive
  have hUpper : (familyOcc ∅ j).2.1.length ≤ (n - 46) * (familyRoots ∅ j).toWord.length := by
    have h := (hFamily.original_bounds j).2
    rw [← hPeriodLength] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.le_add_right 46 76) n))
  have hLower : 15 * (familyRoots ∅ j).toWord.length ≤ (familyOcc ∅ j).2.1.length := by
    have h := (hFamily.original_bounds j).1
    rw [← hPeriodLength] at h
    omega
  obtain ⟨p', q', _hBoundary, _hLeftProtected, _hRightProtected, _hPShort, _hQShort,
      f₁, f₂, f₃, e', middle', tail', cap', hOld, _hOldCap, _hOldShort, _hOldSelected⟩ :=
    exists_rank_selected_singleton_boundaries_with_selected_marked_caps hm hn hbound hs hprev
      hFamily hSigned j
  have hOldExists : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n s (familyOcc ∅ j).1
        (((familyRoots ∅ j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ j).2.1).toWord
        (words {j}) p d₁ d₂ d₃ e (signedRoots {j} j) middle tail
        (signedOcc {j} j) (familyRoots ∅ j).toWord.length := by
    refine ⟨p', f₁, f₂, f₃, e', middle', tail', ?_⟩
    simpa only [hPeriodLength] using hOld
  obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, _hRight, hDiagram, _hSelectedD, _hSelectedE⟩ :=
    RankChosenTurnBoundaryHypotheses.exists_diagram_at_observer_of_rank_ge_two hm hn hbound hs
      hcores (words {j}) (familyRoots ∅ j) P Q (familyOcc ∅ j).1 (familyOcc ∅ j).2.1
      (familyOcc ∅ j).2.2 hChosen (hFamily.stage {j}).canonical hRel K hPeriod hUpper
      (signedOcc {j} j) (signedRoots {j} j) hOldExists
  have hOriginalWord := ((isMaximalRankOccurrence_iff n s (words ∅) (familyOcc ∅ j).1
    (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2).mp
      ((hFamily.stage ∅).maximal j hjActive)).2.1
  obtain ⟨capLeft, hCapWord, hCapShort⟩ :=
    RankComplementDiagramHypotheses.exists_short_left_cap_of_source hm hn hbound (by omega) hcores
      (words ∅) (words {j}) (familyRoots ∅ j) P d₁ d₂ d₃ e₁ (signedRoots {j} j)
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 middle
      (e₃.toWord ++ Q.toWord) (signedOcc {j} j) hDiagram (hFamily.stage ∅).canonical
      hOriginalWord hRel K hPeriod hLower hUpper
  have hCapShort' : capLeft.length < 15 * lengths j := by simpa only [hPeriodLength] using hCapShort
  have hCorePrefix : (signedOcc {j} j).1 ++ signedLeft {j} j ++ sideCores j true <+:
      (words {j}).toWord := by
    have hWord := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side {j} j).maximal).2.1
    have hCore := hSigned.core_decomposition {j} j
    simp only [Finset.mem_singleton_self, ite_true] at hCore
    exact ⟨signedRight {j} j ++ (signedOcc {j} j).2.2,
      by simpa only [hCore, List.append_assoc] using hWord.symm⟩
  have hPrefixSingleton : P.toWord ++ d₃.toWord <+: (words {j}).toWord :=
    ⟨middle ++ e₃.toWord ++ Q.toWord, by simpa only [List.append_assoc] using hDiagram.word.symm⟩
  have hPrefixCore : P.toWord ++ d₃.toWord <+:
      (signedOcc {j} j).1 ++ signedLeft {j} j ++ sideCores j true := by
    apply List.prefix_of_prefix_length_le hPrefixSingleton hCorePrefix
    have hCapLength := congrArg List.length hCapWord
    have hCoreLong := hSigned.core_long j true
    simp only [List.length_append] at hCapLength ⊢
    omega
  have hPrefix := hSigned.prefix_of_first_processed_cut j T hj hmin (P.toWord ++ d₃.toWord)
      hPrefixCore
  have hFirstLeft := hSigned.left_context_eq_singleton_of_first_processed j T hj hmin
  have hCut : (signedOcc T j).1.length ≤ P.toWord.length + d₃.toWord.length := by
    rw [hFirstLeft]
    exact hDiagram.contains_start
  have hFree (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s) :
      ¬(List.replicate 15 c.toWord).flatten <:+: d₃.toWord :=
    not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
      d₃ (IsCanonicalTriangle.free hDiagram.triangle).2.2 d₃.toWord (List.infix_refl _) c hc
  refine ⟨d₃, hPrefix, hFree, hCut, ?_⟩
  intro markL markBody markR hMark c J hc hMarkPeriod hLong hAfter
  by_contra hnot
  obtain ⟨ownerK, hOwnerPeriod⟩ := (hSigned.side T j).fractional
  obtain ⟨tail, hTail⟩ := hPrefix
  apply prepared_no_long_mark_before_owner_in_free_cap hm hn hbound (by omega) hcores
    (words T) P.toWord d₃.toWord tail (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
    markL markBody markR (by simpa only [List.append_assoc] using hTail.symm) hFree
    (hSigned.side T j).maximal hMark (signedRoots T j) c (hSigned.side T j).relator hc
    ownerK J hOwnerPeriod hMarkPeriod hLong hCut hAfter (by omega)

private theorem prepared_no_long_mark_after_owner_in_free_cap
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (W : FreeGroup (Fin m)) (P D tail ownerL ownerBody ownerR markL markBody markR :
      List (Fin m × Bool))
    (hword : W.toWord = tail ++ D ++ P)
    (hFree : ∀ c : FreeGroup (Fin m), c ^ n ∈ relators n s →
      ¬(List.replicate 15 c.toWord).flatten <:+: D)
    (hOwner : IsMaximalRankOccurrence n s W ownerL ownerBody ownerR)
    (hMark : IsMaximalRankOccurrence n s W markL markBody markR)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n s) (hb : b ^ n ∈ relators n s)
    (K J : ℕ) (hOwnerPeriod : ownerBody <+: (List.replicate K a.toWord).flatten)
    (hMarkPeriod : markBody <+: (List.replicate J b.toWord).flatten)
    (hLong : 78 * b.toWord.length ≤ markBody.length)
    (hCut : ownerR.length ≤ P.length + D.length)
    (hAfter : P.length ≤ markR.length) (hBefore : markR.length < ownerR.length) : False := by
  obtain ⟨haInv, _haLength, ⟨KInv, hOwnerInvPeriod⟩, _⟩ :=
    inverse_rank_fractional_period_properties m n hm hn hbound s hs hprev
      a ha ownerBody K hOwnerPeriod
  obtain ⟨hbInv, hbLength, ⟨JInv, hMarkInvPeriod⟩, _⟩ :=
    inverse_rank_fractional_period_properties m n hm hn hbound s hs hprev
      b hb markBody J hMarkPeriod
  have hInvWord : W⁻¹.toWord = FreeGroup.invRev P ++ FreeGroup.invRev D ++ FreeGroup.invRev
      tail := by
    simp only [FreeGroup.toWord_inv, hword, FreeGroup.invRev_append, List.append_assoc]
  have hFreeInv (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s) :
      ¬(List.replicate 15 c.toWord).flatten <:+: FreeGroup.invRev D := by
    intro hsub
    have hcInv : c⁻¹ ^ n ∈ relators n s := by
      simpa only [inv_pow] using relators_inv_of_core n s (by omega) hs hprev (c ^ n) hc
    apply hFree c⁻¹ hcInv
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv, FreeGroup.invRev_invRev]
      using invRev_isInfix hsub
  apply prepared_no_long_mark_before_owner_in_free_cap hm hn hbound hs hprev W⁻¹
    (FreeGroup.invRev P) (FreeGroup.invRev D) (FreeGroup.invRev tail)
    (FreeGroup.invRev ownerR) (FreeGroup.invRev ownerBody) (FreeGroup.invRev ownerL)
    (FreeGroup.invRev markR) (FreeGroup.invRev markBody) (FreeGroup.invRev markL)
    hInvWord hFreeInv (hOwner.inv m n hm hn hbound s hprev) (hMark.inv m n hm hn hbound s hprev)
    ((FreeGroup.mk ownerBody)⁻¹ * a⁻¹ * FreeGroup.mk ownerBody)
    ((FreeGroup.mk markBody)⁻¹ * b⁻¹ * FreeGroup.mk markBody)
    haInv hbInv KInv JInv hOwnerInvPeriod hMarkInvPeriod
    (by simpa only [hbLength, FreeGroup.invRev_length] using hLong)
    (by simpa only [FreeGroup.invRev_length] using hCut)
    (by simpa only [FreeGroup.invRev_length] using hAfter)
    (by simpa only [FreeGroup.invRev_length] using hBefore)

theorem prepared_last_processed_free_cap {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) {s : ℕ} (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A
      E
      lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hSigned : RankCertificationSignedFamilyHypotheses m n s N
      E
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots)
    (j : Fin N) (T : Finset (Fin N)) (hj : j ∈ T) (hmax : ∀ k ∈ T, k ≤ j)
    (P Q : FreeGroup (Fin m))
    (hChosen : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n s (words {j})
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 (familyRoots ∅ j) P Q) :
    ∃ D : FreeGroup (Fin m),
      D.toWord ++ Q.toWord <:+ (words T).toWord ∧
      (∀ c : FreeGroup (Fin m), c ^ n ∈ relators n s →
        ¬(List.replicate 15 c.toWord).flatten <:+: D.toWord) ∧
      (signedOcc T j).2.2.length ≤ Q.toWord.length + D.toWord.length ∧
      ∀ (L u R : List (Fin m × Bool)), IsMaximalRankOccurrence n s (words T) L u R →
        ∀ (c : FreeGroup (Fin m)) (K : ℕ), c ^ n ∈ relators n s →
          u <+: (List.replicate K c.toWord).flatten → 78 * c.toWord.length ≤ u.length →
            Q.toWord.length ≤ R.length → (signedOcc T j).2.2.length ≤ R.length := by
  classical
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hjActive : j ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hPeriodLength := (hFamily.stage ∅).period_length j hjActive
  obtain ⟨K, hPeriod⟩ := (hFamily.stage ∅).fractional j hjActive
  have hRel := (hFamily.stage ∅).relator j hjActive
  have hUpper : (familyOcc ∅ j).2.1.length ≤ (n - 46) * (familyRoots ∅ j).toWord.length := by
    have h := (hFamily.original_bounds j).2
    rw [← hPeriodLength] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.le_add_right 46 76) n))
  have hLower : 15 * (familyRoots ∅ j).toWord.length ≤ (familyOcc ∅ j).2.1.length := by
    have h := (hFamily.original_bounds j).1
    rw [← hPeriodLength] at h
    omega
  obtain ⟨p', q', _hBoundary, _hLeftProtected, _hRightProtected, _hPShort, _hQShort,
      f₁, f₂, f₃, e', middle', tail', cap', hOld, _hOldCap, _hOldShort, _hOldSelected⟩ :=
    exists_rank_selected_singleton_boundaries_with_selected_marked_caps hm hn hbound hs hprev
      hFamily hSigned j
  have hOldExists : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n s (familyOcc ∅ j).1
        (((familyRoots ∅ j) ^ n)⁻¹ * FreeGroup.mk (familyOcc ∅ j).2.1).toWord
        (words {j}) p d₁ d₂ d₃ e (signedRoots {j} j) middle tail
        (signedOcc {j} j) (familyRoots ∅ j).toWord.length := by
    refine ⟨p', f₁, f₂, f₃, e', middle', tail', ?_⟩
    simpa only [hPeriodLength] using hOld
  obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hRight, hE, hDiagram, _hSelectedD, _hSelectedE⟩ :=
    RankChosenTurnBoundaryHypotheses.exists_diagram_at_observer_with_right_triangle hm hn hbound hs
      hcores (words {j}) (familyRoots ∅ j) P Q (familyOcc ∅ j).1 (familyOcc ∅ j).2.1
      (familyOcc ∅ j).2.2 hChosen (hFamily.stage {j}).canonical hRel K hPeriod hUpper
      (signedOcc {j} j) (signedRoots {j} j) hOldExists
  have hOriginalWord := ((isMaximalRankOccurrence_iff n s (words ∅) (familyOcc ∅ j).1
    (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2).mp
      ((hFamily.stage ∅).maximal j hjActive)).2.1
  obtain ⟨capRight, hCapWord, hCapShort⟩ :=
    RankComplementDiagramHypotheses.exists_short_right_cap_of_source hm hn hbound (by omega) hcores
      (words ∅) (words {j}) (familyRoots ∅ j) P d₁ d₂ d₃ e₁ e₂ e₃ Q (signedRoots {j} j)
      (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2 middle
      (signedOcc {j} j) hDiagram hE hRight (hFamily.stage ∅).canonical
      hOriginalWord hRel K hPeriod hLower hUpper
  have hCapShort' : capRight.length < 15 * lengths j := by simpa only [hPeriodLength] using
      hCapShort
  have hCoreSuffix : sideCores j true ++ signedRight {j} j ++ (signedOcc {j} j).2.2 <:+
      (words {j}).toWord := by
    have hWord := ((isMaximalRankOccurrence_iff n s _ _ _ _).mp (hSigned.side {j} j).maximal).2.1
    have hCore := hSigned.core_decomposition {j} j
    simp only [Finset.mem_singleton_self, ite_true] at hCore
    exact ⟨(signedOcc {j} j).1 ++ signedLeft {j} j,
      by simpa only [hCore, List.append_assoc] using hWord.symm⟩
  have hSuffixSingleton : e₃.toWord ++ Q.toWord <:+ (words {j}).toWord :=
    ⟨P.toWord ++ d₃.toWord ++ middle, by simpa only [List.append_assoc] using hDiagram.word.symm⟩
  have hSuffixCore : e₃.toWord ++ Q.toWord <:+
      sideCores j true ++ signedRight {j} j ++ (signedOcc {j} j).2.2 := by
    apply List.suffix_of_suffix_length_le hSuffixSingleton hCoreSuffix
    have hCapLength := congrArg List.length hCapWord
    have hCoreLong := hSigned.core_long j true
    simp only [List.length_append] at hCapLength ⊢
    omega
  have hSuffix := hSigned.suffix_of_last_processed_cut j T hj hmax (e₃.toWord ++ Q.toWord)
      hSuffixCore
  have hLastRight := hSigned.right_context_eq_singleton_of_last_processed j T hj hmax
  have hCut : (signedOcc T j).2.2.length ≤ Q.toWord.length + e₃.toWord.length := by
    rw [hLastRight]
    have h := congrArg List.length hCapWord
    simp only [List.length_append] at h
    omega
  have hFree (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n s) :
      ¬(List.replicate 15 c.toWord).flatten <:+: e₃.toWord :=
    not_rank_power_fifteen_in_free_fragment n s (by omega) (by omega)
      e₃ hE.free.2.2 e₃.toWord (List.infix_refl _) c hc
  refine ⟨e₃, hSuffix, hFree, hCut, ?_⟩
  intro markL markBody markR hMark c J hc hMarkPeriod hLong hAfter
  by_contra hnot
  obtain ⟨ownerK, hOwnerPeriod⟩ := (hSigned.side T j).fractional
  obtain ⟨before, hBefore⟩ := hSuffix
  apply prepared_no_long_mark_after_owner_in_free_cap hm hn hbound (by omega) hcores
    (words T) Q.toWord e₃.toWord before (signedOcc T j).1 (signedOcc T j).2.1 (signedOcc T j).2.2
    markL markBody markR (by simpa only [List.append_assoc] using hBefore.symm) hFree
    (hSigned.side T j).maximal hMark (signedRoots T j) c (hSigned.side T j).relator hc
    ownerK J hOwnerPeriod hMarkPeriod hLong hCut hAfter (by omega)

/-- Construct thirteen actual complete-family copies from the displayed power. -/
private theorem prepared_thirteen_positioned_originals
    {m n s J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n s J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : 0 < a.toWord.length) (hcyclic : FreeGroup.IsCyclicallyReduced a.toWord) (hN : 15 ≤ N)
    (L U R : List (Fin m × Bool)) (hL : L ≠ []) (hR : R ≠ [])
    (hmax : IsMaximalRankOccurrence n s (a ^ N) L U R)
    (hshort : U.length < 2 * a.toWord.length)
    (c : FreeGroup (Fin m)) (K : ℕ) (hc : c ^ n ∈ relators n s)
    (hperiod : U <+: (List.replicate K c.toWord).flatten) (hlong : 78 * c.toWord.length ≤
        U.length) :
    ∃ indices : Fin 13 → Fin J,
      (∀ q, (familyOcc ∅ (indices q)).1.length =
        (familyOcc ∅ (indices 0)).1.length + q.val * a.toWord.length) ∧
      (∀ q, (familyOcc ∅ (indices q)).2.1 = U) ∧
      (∀ q, familyRoots ∅ (indices q) = c) ∧
      (∀ q, lengths (indices q) = c.toWord.length) ∧
      P.length < (familyOcc ∅ (indices 0)).1.length ∧
      (familyOcc ∅ (indices 0)).1.length ≤ P.length + a.toWord.length ∧
      (familyOcc ∅ (indices 12)).1.length + U.length < P.length + 15 * a.toWord.length := by
  classical
  let phase := L.length % a.toWord.length
  let offset : ℕ := if phase = 0 then 1 else 0
  have hphase : phase < a.toWord.length := Nat.mod_lt _ ha
  have hFits15 (q : Fin 13) :
      0 < phase + (offset + q.val) * a.toWord.length ∧
        phase + (offset + q.val) * a.toWord.length + U.length < 15 * a.toWord.length := by
    have hq := q.isLt
    by_cases hz : phase = 0
    · have hoffset : offset = 1 := ite_eq_left hz
      rw [hoffset, hz, Nat.zero_add]
      constructor
      · exact Nat.mul_pos (by omega) ha
      · have hbound := Nat.mul_le_mul_right a.toWord.length (show 1 + q.val + 2 ≤ 15 by omega)
        have hlt := Nat.add_lt_add_left hshort ((1 + q.val) * a.toWord.length)
        rw [← Nat.add_mul] at hlt
        exact hlt.trans_le hbound
    · have hoffset : offset = 0 := ite_eq_right hz
      rw [hoffset, Nat.zero_add]
      constructor
      · have hpos : 0 < phase := Nat.pos_of_ne_zero hz
        omega
      · have hthree : phase + U.length < 3 * a.toWord.length := by omega
        have hbound := Nat.mul_le_mul_right a.toWord.length (show q.val + 3 ≤ 15 by omega)
        have hlt := Nat.add_lt_add_left hthree (q.val * a.toWord.length)
        rw [← Nat.add_mul] at hlt
        omega
  have hFits (q : Fin 13) :
      0 < phase + (offset + q.val) * a.toWord.length ∧
        phase + (offset + q.val) * a.toWord.length + U.length < N * a.toWord.length :=
    ⟨(hFits15 q).1, (hFits15 q).2.trans_le (Nat.mul_le_mul_right a.toWord.length hN)⟩
  have hEach (q : Fin 13) : ∃ j : Fin J,
      (familyOcc ∅ j).2.1 = U ∧ familyRoots ∅ j = c ∧ lengths j = c.toWord.length ∧
        (familyOcc ∅ j).1.length = P.length + phase + (offset + q.val) * a.toWord.length := by
    obtain ⟨L', R', hMax, hStart, _hEnd⟩ := exists_maximal_rank_periodic_translate
      m n hm hn hbound s hprev a A hcyclic N P Q L U R hword hmax hL hR
        (offset + q.val) (hFits q).1 (hFits q).2
    obtain ⟨j, hj, _hUnique⟩ := exists_unique_rank_certification_label_index
      (by omega : 16 ≤ n) hFamily (L', U, R') c K hMax hc hperiod hlong
    have hActive : j ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
    refine ⟨j, congrArg (fun t => t.2.1) hj.1, hj.2, ?_, ?_⟩
    · have hLength := (hFamily.stage ∅).period_length j hActive
      rw [hj.2] at hLength
      exact hLength.symm
    · simpa only [hj.1, phase] using hStart
  choose indices hBodies hRoots hLengths hStarts using hEach
  have hZero := hStarts (0 : Fin 13)
  change (familyOcc ∅ (indices 0)).1.length =
    P.length + phase + (offset + 0) * a.toWord.length at hZero
  simp only [Nat.add_zero] at hZero
  refine ⟨indices, ?_, hBodies, hRoots, hLengths, ?_, ?_, ?_⟩
  · intro q
    rw [hStarts q, hZero, Nat.add_mul]
    omega
  · rw [hZero]
    have := (hFits (0 : Fin 13)).1
    change 0 < phase + (offset + 0) * a.toWord.length at this
    simp only [Nat.add_zero] at this
    omega
  · rw [hZero]
    by_cases hz : phase = 0
    · have ho : offset = 1 := ite_eq_left hz
      rw [hz, ho]
      simpa only [Nat.add_zero, Nat.one_mul] using
        (le_rfl : P.length + a.toWord.length ≤ P.length + a.toWord.length)
    · have ho : offset = 0 := ite_eq_right hz
      rw [ho]
      simp only [Nat.zero_mul, Nat.add_zero]
      omega
  · rw [hStarts 12]
    change P.length + phase + (offset + 12) * a.toWord.length + U.length < P.length + 15 *
        a.toWord.length
    have := (hFits15 (12 : Fin 13)).2
    change phase + (offset + 12) * a.toWord.length + U.length < 15 * a.toWord.length at this
    omega

/-- The actual thirteen original translates carry one label period across their whole span. -/
private theorem prepared_periodic_original_label_span
    {m n s J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n s J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : 0 < a.toWord.length) (indices : Fin 13 → Fin J)
    (hPosition : ∀ q, (familyOcc ∅ (indices q)).1.length =
      (familyOcc ∅ (indices 0)).1.length + q.val * a.toWord.length)
    (U : List (Fin m × Bool)) (hBody : ∀ q, (familyOcc ∅ (indices q)).2.1 = U)
    (hleft : P.length < (familyOcc ∅ (indices 0)).1.length)
    (hright : (familyOcc ∅ (indices 12)).1.length + U.length < P.length + N * a.toWord.length) :
    ∃ period : ℕ, 0 < period ∧
      (∀ q, (indices q).val = (indices 0).val + q.val * period) ∧
      ∀ i : Fin J, indices 0 ≤ i → i ≤ indices 11 → ∃ j : Fin J,
        j.val = i.val + period ∧
        (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
        familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
        (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length := by
  have hactive (i : Fin J) : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hmax (i : Fin J) : IsMaximalRankOccurrence n s A (familyOcc ∅ i).1
      (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (hactive i)
  have hends (i j : Fin J) (hij : i ≤ j) :
      (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
        (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length := by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact ((hmax i).end_lt_of_start_lt A _ _ _ _ _ _ (hmax j) (hFamily.ordered hlt)).le
    · exact le_rfl
  have hIndexOrder : StrictMono indices := by
    intro i j hij
    apply hFamily.ordered.lt_iff_lt.mp
    rw [hPosition i, hPosition j]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij ha) _
  have hstep : (familyOcc ∅ (indices 1)).1.length =
      (familyOcc ∅ (indices 0)).1.length + a.toWord.length := by
    have h := hPosition (1 : Fin 13)
    change (familyOcc ∅ (indices 1)).1.length =
      (familyOcc ∅ (indices 0)).1.length + 1 * a.toWord.length at h
    simpa only [Nat.one_mul] using h
  have hforward (i : Fin J) (hi₀ : indices 0 ≤ i) (hi₁₁ : i ≤ indices 11) :
      ∃ j : Fin J, (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
        familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
        (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length := by
    have hlo := hFamily.ordered.monotone hi₀
    have hhi := hends i (indices 11) hi₁₁
    rw [hBody 11, hPosition 11] at hhi
    have hRight := hright
    rw [hPosition 12] at hRight
    have hsourceEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length <
        P.length + N * a.toWord.length := by omega
    have hphase : ((familyOcc ∅ i).1.length - P.length) % a.toWord.length =
        ((familyOcc ∅ i).1.length - P.length + a.toWord.length) % a.toWord.length := by
      simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    obtain ⟨j, hbody, hroot, hlength, hposition⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
        a P Q N hword i (by omega) hsourceEnd
        ((familyOcc ∅ i).1.length - P.length + a.toWord.length) (by omega)
        (by omega) hphase
    exact ⟨j, hbody, hroot, hlength, by omega⟩
  have hback (j : Fin J) (hj₁ : indices 1 ≤ j) (hj₁₂ : j ≤ indices 12) :
      ∃ i : Fin J, (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length := by
    have hlo := hFamily.ordered.monotone hj₁
    have hhi := hends j (indices 12) hj₁₂
    rw [hBody 12] at hhi
    have hsourceEnd : (familyOcc ∅ j).1.length + (familyOcc ∅ j).2.1.length <
        P.length + N * a.toWord.length := by omega
    have hcut : a.toWord.length < (familyOcc ∅ j).1.length - P.length := by omega
    have hphase : ((familyOcc ∅ j).1.length - P.length) % a.toWord.length =
        ((familyOcc ∅ j).1.length - P.length - a.toWord.length) % a.toWord.length := by
      conv_lhs => rw [← Nat.sub_add_cancel hcut.le]
      simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    obtain ⟨i, _hbody, _hroot, _hlength, hposition⟩ :=
      exists_certification_original_label_at_periodic_position hm hn hbound hprev hFamily
        a P Q N hword j (by omega) hsourceEnd
        ((familyOcc ∅ j).1.length - P.length - a.toWord.length) (by omega)
        (by omega) hphase
    exact ⟨i, by omega⟩
  let period := (indices 1).val - (indices 0).val
  have hi₀₁ : indices 0 < indices 1 := hIndexOrder (by omega)
  have hperiod : 0 < period := by dsimp only [period]; exact Nat.sub_pos_of_lt hi₀₁
  have htranslated (i : Fin J) (hi₀ : indices 0 ≤ i) (hi₁₁ : i ≤ indices 11) :
      ∃ j : Fin J, j.val = i.val + period ∧
        (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
        familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
        (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length := by
    obtain ⟨j, hbody, hroot, hlength, hposition⟩ := hforward i hi₀ hi₁₁
    have hj₁ : indices 1 ≤ j := hFamily.ordered.le_iff_le.mp (by
      have hlo := hFamily.ordered.monotone hi₀
      omega)
    have hj₁₂ : j ≤ indices 12 := hFamily.ordered.le_iff_le.mp (by
      have hhi := hFamily.ordered.monotone hi₁₁
      rw [hPosition 11] at hhi
      rw [hPosition 12]
      omega)
    have hgap := ordered_label_gap_eq_of_bidirectional_physical_translation
      (fun k : Fin J => (familyOcc ∅ k).1.length) hFamily.ordered
      (indices 0) i (indices 1) j a.toWord.length hstep hposition
      (fun k hk₀ hki => by
        obtain ⟨l, _, _, _, hl⟩ := hforward k hk₀ (hki.le.trans hi₁₁)
        exact ⟨l, hl⟩)
      (fun l hl₁ hlj => hback l hl₁ (hlj.le.trans hj₁₂))
    refine ⟨j, ?_, hbody, hroot, hlength, hposition⟩
    dsimp only [period]
    change (indices 0).val ≤ i.val at hi₀
    change (indices 1).val ≤ j.val at hj₁
    change (indices 0).val < (indices 1).val at hi₀₁
    omega
  have hAll : ∀ q (hq : q < 13), (indices ⟨q, hq⟩).val = (indices 0).val + q * period := by
    intro q
    induction q with
    | zero => intro hq; simp only [Nat.zero_mul, Nat.add_zero]; rfl
    | succ q ih =>
      intro hq
      have hq' : q < 13 := by omega
      have hLow : indices 0 ≤ indices ⟨q, hq'⟩ :=
        hIndexOrder.monotone (show (0 : Fin 13) ≤ ⟨q, hq'⟩ from by change 0 ≤ q; omega)
      have hHigh : indices ⟨q, hq'⟩ ≤ indices 11 :=
        hIndexOrder.monotone (show (⟨q, hq'⟩ : Fin 13) ≤ 11 from by change q ≤ 11; omega)
      obtain ⟨j, hj, _hBody, _hRoot, _hLength, hStart⟩ :=
        htranslated (indices ⟨q, hq'⟩) hLow hHigh
      have heq : j = indices ⟨q + 1, hq⟩ := hFamily.ordered.injective (by
        rw [hStart, hPosition ⟨q, hq'⟩, hPosition ⟨q + 1, hq⟩]
        change ((familyOcc ∅ (indices 0)).1.length + q * a.toWord.length) + a.toWord.length =
          (familyOcc ∅ (indices 0)).1.length + (q + 1) * a.toWord.length
        rw [Nat.add_mul, Nat.one_mul]
        omega)
      rw [heq, ih hq'] at hj
      rw [Nat.add_mul, Nat.one_mul]
      omega
  exact ⟨period, hperiod, fun q => hAll q.val q.isLt, htranslated⟩

/-- Both neighbours are translated before comparing the eleven guarded middle cost rows. -/
private theorem prepared_middle_cost_rows_of_thirteen_originals
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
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
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : 0 < a.toWord.length) (indices : Fin 13 → Fin J)
    (hPosition : ∀ q, (familyOcc ∅ (indices q)).1.length =
      (familyOcc ∅ (indices 0)).1.length + q.val * a.toWord.length)
    (U : List (Fin m × Bool)) (hBody : ∀ q, (familyOcc ∅ (indices q)).2.1 = U)
    (hleft : P.length < (familyOcc ∅ (indices 0)).1.length)
    (hright : (familyOcc ∅ (indices 12)).1.length + U.length < P.length + N * a.toWord.length) :
    ∃ period : ℕ, 0 < period ∧
      (∀ q, (indices q).val = (indices 0).val + q.val * period) ∧
      (∀ i : Fin J, indices 0 ≤ i → i ≤ indices 11 → ∃ j : Fin J,
        j.val = i.val + period ∧
        (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
        familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
        (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length) ∧
      ∀ i j : Fin J, j.val = i.val + period →
        (indices 0).val + 1 ≤ i.val → i.val + 1 ≤ (indices 11).val → ∀ l own right,
          cost i l own right = cost j l own right := by
  obtain ⟨period, hperiod, hIndex, hMove⟩ := prepared_periodic_original_label_span hm hn hbound
    hprev hFamily a P Q N hword ha indices hPosition U hBody hleft hright
  let base := (indices 0).val
  have hLast : (indices 12).val = base + 12 * period := by
    have h := hIndex (12 : Fin 13)
    change (indices 12).val = base + 12 * period at h
    exact h
  have hPenultimate : (indices 11).val = base + 11 * period := by
    have h := hIndex (11 : Fin 13)
    change (indices 11).val = base + 11 * period at h
    exact h
  have hBound : base + 12 * period < J := by rw [← hLast]; exact (indices 12).isLt
  have hMoveNat (x : ℕ) (hlo : base ≤ x) (hhi : x ≤ base + 11 * period) :
      (familyOcc ∅ ⟨x, by omega⟩).2.1 = (familyOcc ∅ ⟨x + period, by omega⟩).2.1 ∧
        familyRoots ∅ ⟨x, by omega⟩ = familyRoots ∅ ⟨x + period, by omega⟩ ∧
        lengths ⟨x, by omega⟩ = lengths ⟨x + period, by omega⟩ ∧
        (familyOcc ∅ ⟨x + period, by omega⟩).1.length =
          (familyOcc ∅ ⟨x, by omega⟩).1.length + a.toWord.length := by
    obtain ⟨j, hj, hBody, hRoot, hLength, hStart⟩ := hMove ⟨x, by omega⟩
      (by change base ≤ x; exact hlo) (by change x ≤ (indices 11).val; omega)
    have heq : j = ⟨x + period, by omega⟩ := Fin.ext hj
    exact ⟨by simpa only [heq] using hBody.symm, by simpa only [heq] using hRoot.symm,
      by simpa only [heq] using hLength.symm, by simpa only [heq] using hStart⟩
  have hActive (i : Fin J) : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hMax (i : Fin J) : IsMaximalRankOccurrence n r A (familyOcc ∅ i).1
      (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (hActive i)
  have hInside (x : ℕ) (hlo : base ≤ x) (hhi : x ≤ base + 12 * period) :
      P.length < (familyOcc ∅ ⟨x, by omega⟩).1.length ∧
        (familyOcc ∅ ⟨x, by omega⟩).1.length + (familyOcc ∅ ⟨x, by omega⟩).2.1.length <
          P.length + N * a.toWord.length := by
    let i : Fin J := ⟨x, by omega⟩
    have hStart := hFamily.ordered.monotone (show indices 0 ≤ i from hlo)
    have hEnd : (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length ≤
        (familyOcc ∅ (indices 12)).1.length + U.length := by
      by_cases hi : i = indices 12
      · rw [hi, hBody 12]
      · have hne : x ≠ (indices 12).val := by
          intro heq
          exact hi (Fin.ext heq)
        have hlt : i < indices 12 := by change x < (indices 12).val; omega
        have h := (hMax i).end_lt_of_start_lt A _ _ _ _ _ _ (hMax (indices 12)) (hFamily.ordered
            hlt)
        simpa only [hBody 12] using h.le
    exact ⟨by change P.length < (familyOcc ∅ i).1.length; omega,
      by change (familyOcc ∅ i).1.length + (familyOcc ∅ i).2.1.length < _; omega⟩
  refine ⟨period, hperiod, hIndex, hMove, ?_⟩
  intro source target hShift hStartLow hSourceHigh l own right
  let center := source.val
  change base + 1 ≤ center at hStartLow
  change center + 1 ≤ (indices 11).val at hSourceHigh
  rw [hPenultimate] at hSourceHigh
  let i : Bool → Fin J := fun b => ⟨if b then center - 1 + period else center - 1, by
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
  let j : Bool → Fin J := fun b => ⟨if b then center + period else center, by
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
  let k : Bool → Fin J := fun b => ⟨if b then center + 1 + period else center + 1, by
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
  have hLeft : ∀ b, i b ⋖ j b := by
    intro b
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    cases b <;> simp only [i, j, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hRight : ∀ b, j b ⋖ k b := by
    intro b
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    cases b <;> simp only [j, k, Bool.false_eq_true, ite_false, ite_true]; omega
  have hMI := hMoveNat (center - 1) (by omega) (by omega)
  have hMJ := hMoveNat center (by omega) (by omega)
  have hMK := hMoveNat (center + 1) (by omega) hSourceHigh
  have hRi : ∀ b, familyRoots ∅ (i b) = familyRoots ∅ (i false) := by
    intro b; cases b with
    | false => rfl
    | true => exact hMI.2.1.symm
  have hRj : ∀ b, familyRoots ∅ (j b) = familyRoots ∅ (j false) := by
    intro b; cases b with
    | false => rfl
    | true => exact hMJ.2.1.symm
  have hRk : ∀ b, familyRoots ∅ (k b) = familyRoots ∅ (k false) := by
    intro b; cases b with
    | false => rfl
    | true => exact hMK.2.1.symm
  have hBi : ∀ b, (familyOcc ∅ (i b)).2.1 = (familyOcc ∅ (i false)).2.1 := by
    intro b; cases b with
    | false => rfl
    | true => exact hMI.1.symm
  have hBj : ∀ b, (familyOcc ∅ (j b)).2.1 = (familyOcc ∅ (j false)).2.1 := by
    intro b; cases b with
    | false => rfl
    | true => exact hMJ.1.symm
  have hIL : ∀ b, P.length < (familyOcc ∅ (i b)).1.length := by
    intro b; cases b with
    | false => exact (hInside (center - 1) (by omega) (by omega)).1
    | true => exact (hInside (center - 1 + period) (by omega) (by omega)).1
  have hJR : ∀ b, (familyOcc ∅ (j b)).1.length + (familyOcc ∅ (j false)).2.1.length <
      P.length + N * a.toWord.length := by
    intro b
    rw [← hBj b]
    cases b with
    | false => exact (hInside center (by omega) (by omega)).2
    | true => exact (hInside (center + period) (by omega) (by omega)).2
  have hKR : ∀ b, (familyOcc ∅ (k b)).1.length ≤ P.length + N * a.toWord.length := by
    intro b
    cases b with
    | false => have h := (hInside (center + 1) (by omega) (by omega)).2; change (familyOcc ∅
        ⟨center + 1, by omega⟩).1.length ≤ _; omega
    | true => have h := (hInside (center + 1 + period) (by omega) (by omega)).2; change (familyOcc
        ∅ ⟨center + 1 + period, by omega⟩).1.length ≤ _; omega
  have hCorners := rank_certification_eight_corners_of_physical_translates hm hn hbound hr hprev
    hFamily hNarrow hSigned hTables a P Q N hword i j k hLeft hRight
    (familyRoots ∅ (i false)) (familyRoots ∅ (j false)) (familyRoots ∅ (k false))
    (familyOcc ∅ (i false)).2.1 (familyOcc ∅ (j false)).2.1
    hRi hRj hRk hBi hBj hIL hJR hKR hMI.2.2.2 hMJ.2.2.2 hMK.2.2.2 l own right
  have hJFalse : j false = source := Fin.ext rfl
  have hJTrue : j true = target := Fin.ext hShift.symm
  simpa only [hJFalse, hJTrue] using hCorners

/-- Reflect the SAME thirteen positioned cuts inside their first-fifteen-copy
window. The first reversed cut is within three copies, with both strict
interior endpoint laws retained. -/
private theorem prepared_inverse_thirteen_positions {α : Type*}
    (word P a Q U : List α)
    (marks : Fin 13 → List α × List α × List α)
    (hword : word = P ++ (List.replicate 15 a).flatten ++ Q)
    (hMarks : ∀ q, word = (marks q).1 ++ (marks q).2.1 ++ (marks q).2.2)
    (hBody : ∀ q, (marks q).2.1 = U)
    (hPosition : ∀ q, (marks q).1.length = (marks 0).1.length + q.val * a.length)
    (hLeft : P.length < (marks 0).1.length)
    (hRight : (marks 12).1.length + U.length < P.length + 15 * a.length) :
    (∀ q : Fin 13, (marks q.rev).2.2.length = (marks 12).2.2.length + q.val * a.length) ∧
      Q.length < (marks 12).2.2.length ∧
      (marks 12).2.2.length ≤ Q.length + 3 * a.length ∧
      (marks 0).2.2.length + U.length < Q.length + 15 * a.length := by
  have hTotal := congrArg List.length hword
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hTotal
  have hLengths (q : Fin 13) : word.length = (marks q).1.length + U.length +
      (marks q).2.2.length := by
    simpa only [List.length_append, hBody q] using congrArg List.length (hMarks q)
  have hLastPosition := hPosition (12 : Fin 13)
  change (marks 12).1.length = (marks 0).1.length + 12 * a.length at hLastPosition
  have hLastLength := hLengths (12 : Fin 13)
  have hFirstLength := hLengths (0 : Fin 13)
  refine ⟨?_, by omega, by omega, by omega⟩
  intro q
  have hRev : q.rev.val + q.val = 12 := by
    have := q.isLt
    change 13 - (q.val + 1) + q.val = 12
    omega
  have hMul : q.rev.val * a.length + q.val * a.length = 12 * a.length := by
    rw [← Nat.add_mul, hRev]
  have hRevPosition := hPosition q.rev
  have hRevLength := hLengths q.rev
  omega

section

variable
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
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
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : 0 < a.toWord.length) (hN : 15 ≤ N) (indices : Fin 13 → Fin J)
    (hPosition : ∀ q, (familyOcc ∅ (indices q)).1.length =
      (familyOcc ∅ (indices 0)).1.length + q.val * a.toWord.length)
    (U : List (Fin m × Bool)) (hBody : ∀ q, (familyOcc ∅ (indices q)).2.1 = U)
    (c : FreeGroup (Fin m)) (hRoot : ∀ q, familyRoots ∅ (indices q) = c)
    (hleft : P.length < (familyOcc ∅ (indices 0)).1.length)
    (hNear : (familyOcc ∅ (indices 0)).1.length ≤ P.length + 3 * a.toWord.length)
    (hright : (familyOcc ∅ (indices 12)).1.length + U.length < P.length + N * a.toWord.length)
    (hsharp : U.length < a.toWord.length + c.toWord.length)
    (period : ℕ) (hperiod : 0 < period)
    (hIndex : ∀ q, (indices q).val = (indices 0).val + q.val * period)
    (hMove : ∀ i : Fin J, indices 0 ≤ i → i ≤ indices 11 → ∃ j : Fin J,
      j.val = i.val + period ∧ (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
      familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
      (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length)
    (q : Fin 2)
    (hFirstProper : start < (indices ⟨q.val, by have := q.isLt; omega⟩).val)
    (hLastProper : (indices ⟨q.val + 3, by have := q.isLt; omega⟩).val < start + t)

include hm hn hbound hr hprev hFamily hNarrow hSigned hTables hScan a P Q N hword ha hN indices
    hPosition U hBody c hRoot hleft hNear hright hsharp period hperiod hIndex hMove q
    hFirstProper hLastProper in
/-- Four consecutive actual proper translates contradict the scan, even when its origin lies inside
the power. -/
private theorem prepared_four_proper_translates_impossible : False := by
  have hBound := hScan.end_bound
  have hq := q.isLt
  let i₀ := indices ⟨q.val, by omega⟩
  let i₁ := indices ⟨q.val + 1, by omega⟩
  let i₂ := indices ⟨q.val + 2, by omega⟩
  let i₃ := indices ⟨q.val + 3, by omega⟩
  have hIndexAdd (k : ℕ) (hk : q.val + k < 13) :
      (indices ⟨q.val + k, hk⟩).val = i₀.val + k * period := by
    have h := hIndex ⟨q.val + k, hk⟩
    have h0 := hIndex ⟨q.val, by omega⟩
    change (indices ⟨q.val + k, hk⟩).val = (indices 0).val + (q.val + k) * period at h
    change i₀.val = (indices 0).val + q.val * period at h0
    rw [Nat.add_mul] at h
    omega
  have hPosAdd (k : ℕ) (hk : q.val + k < 13) :
      (familyOcc ∅ (indices ⟨q.val + k, hk⟩)).1.length =
        (familyOcc ∅ i₀).1.length + k * a.toWord.length := by
    have h := hPosition ⟨q.val + k, hk⟩
    have h0 := hPosition ⟨q.val, by omega⟩
    change (familyOcc ∅ (indices ⟨q.val + k, hk⟩)).1.length =
      (familyOcc ∅ (indices 0)).1.length + (q.val + k) * a.toWord.length at h
    change (familyOcc ∅ i₀).1.length = (familyOcc ∅ (indices 0)).1.length + q.val *
        a.toWord.length at h0
    rw [Nat.add_mul] at h
    omega
  have hi₁ : i₁.val = i₀.val + period := by simpa only [Nat.one_mul] using hIndexAdd 1 (by omega)
  have hi₂ : i₂.val = i₀.val + 2 * period := hIndexAdd 2 (by omega)
  have hi₃ : i₃.val = i₀.val + 3 * period := hIndexAdd 3 (by omega)
  have hp₁ : (familyOcc ∅ i₁).1.length = (familyOcc ∅ i₀).1.length + a.toWord.length := by
    simpa only [Nat.one_mul] using hPosAdd 1 (by omega)
  have hp₂ : (familyOcc ∅ i₂).1.length = (familyOcc ∅ i₁).1.length + a.toWord.length := by
    have h := hPosAdd 2 (by omega)
    change (familyOcc ∅ i₂).1.length = (familyOcc ∅ i₀).1.length + 2 * a.toWord.length at h
    omega
  have hp₃ : (familyOcc ∅ i₃).1.length = (familyOcc ∅ i₂).1.length + a.toWord.length := by
    have h := hPosAdd 3 (by omega)
    have h' := hPosAdd 2 (by omega)
    change (familyOcc ∅ i₃).1.length = (familyOcc ∅ i₀).1.length + 3 * a.toWord.length at h
    change (familyOcc ∅ i₂).1.length = (familyOcc ∅ i₀).1.length + 2 * a.toWord.length at h'
    omega
  have hOrder : StrictMono indices := by
    intro x y hxy
    change (indices x).val < (indices y).val
    rw [hIndex x, hIndex y]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hxy hperiod) _
  have hZeroLe : indices 0 ≤ i₀ := hOrder.monotone (by change 0 ≤ q.val; omega)
  have hThreeLe : i₃ ≤ indices 12 := hOrder.monotone (by change q.val + 3 ≤ 12; omega)
  have hI₀Start := hFamily.ordered.monotone hZeroLe
  have hI₃Start := hFamily.ordered.monotone hThreeLe
  have hWindowRight : (familyOcc ∅ i₃).1.length + U.length < P.length + N * a.toWord.length := by
      omega
  have hActive (i : Fin J) : i ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hMax (i : Fin J) : IsMaximalRankOccurrence n r A (familyOcc ∅ i).1
      (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2 := by
    simpa only [hFamily.source] using (hFamily.stage ∅).maximal i (hActive i)
  by_cases hlong : 2 ≤ period
  · apply rank_certification_scan_false_of_long_physical_label_period hm hn hbound hr hprev
      hFamily hNarrow hSigned hTables hScan a P Q N hword i₀.val period hlong hFirstProper
          (by omega)
    · intro x hxlo hxhi
      let k : Fin J := ⟨x, by omega⟩
      have hk₀ : indices 0 ≤ k := le_trans hZeroLe (by change i₀.val ≤ x; exact hxlo)
      have hk₁₂ : k ≤ indices 12 := le_trans (show k ≤ i₃ from by change x ≤ i₃.val; omega) hThreeLe
      have hStart := hFamily.ordered.monotone hk₀
      have hEnd : (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤
          (familyOcc ∅ (indices 12)).1.length + U.length := by
        by_cases heq : k = indices 12
        · rw [heq, hBody 12]
        · have hlt := lt_of_le_of_ne hk₁₂ heq
          have h := (hMax k).end_lt_of_start_lt A _ _ _ _ _ _ (hMax (indices 12)) (hFamily.ordered
              hlt)
          simpa only [hBody 12] using h.le
      exact ⟨by change P.length < (familyOcc ∅ k).1.length; omega,
        by change (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length < _; omega⟩
    · intro x hxlo hxhi
      have hIdx₂Le : i₂ ≤ indices 11 := hOrder.monotone (by change q.val + 2 ≤ 11; omega)
      obtain ⟨j, hj, hB, hR, hLen, hStart⟩ := hMove ⟨x, by omega⟩
        (le_trans hZeroLe (by change i₀.val ≤ x; exact hxlo))
        (le_trans (show (⟨x, by omega⟩ : Fin J) ≤ i₂ from by change x ≤ i₂.val; omega) hIdx₂Le)
      have heq : j = ⟨x + period, by omega⟩ := Fin.ext hj
      exact ⟨by simpa only [heq] using hB.symm, by simpa only [heq] using hR.symm,
        by simpa only [heq] using hLen.symm, by simpa only [heq] using hStart⟩
  · have hone : period = 1 := by omega
    let distance := (familyOcc ∅ i₀).1.length - P.length
    have hDistance : 0 < distance := by dsimp only [distance]; omega
    have hDistanceEq : (familyOcc ∅ i₀).1.length = P.length + distance := by
      dsimp only [distance]
      omega
    have hEarly : (familyOcc ∅ i₀).1.length ≤ P.length + 4 * a.toWord.length := by
      have h := hPosition ⟨q.val, by omega⟩
      change (familyOcc ∅ i₀).1.length = (familyOcc ∅ (indices 0)).1.length + q.val *
          a.toWord.length at h
      have hMul := Nat.mul_le_mul_right a.toWord.length (show q.val ≤ 1 by omega)
      omega
    let cropCount := (distance - 1) / a.toWord.length
    have hDivision := Nat.mod_add_div (distance - 1) a.toWord.length
    change (distance - 1) % a.toWord.length + a.toWord.length * cropCount =
      distance - 1 at hDivision
    rw [Nat.mul_comm a.toWord.length cropCount] at hDivision
    have hRemainder := Nat.mod_lt (distance - 1) ha
    have hCropCount : cropCount ≤ 4 := by
      by_contra hnot
      have hMul := Nat.mul_le_mul_right a.toWord.length (show 5 ≤ cropCount by omega)
      omega
    let crop := P ++ (List.replicate cropCount a.toWord).flatten
    have hCropLength : crop.length = P.length + cropCount * a.toWord.length := by
      simp only [crop, List.length_append, PowerRemainder.length_flatten_replicate]
    have hqN : cropCount ≤ N := by omega
    have hSum : cropCount * a.toWord.length + (N - cropCount) * a.toWord.length = N *
        a.toWord.length := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hqN]
    have hCropEnd : crop.length + (N - cropCount) * a.toWord.length = P.length + N *
        a.toWord.length := by omega
    have hPower : (List.replicate N a.toWord).flatten =
        (List.replicate cropCount a.toWord).flatten ++ (List.replicate (N - cropCount)
            a.toWord).flatten := by
      conv_lhs => rw [← Nat.add_sub_of_le hqN]
      rw [List.replicate_add, List.flatten_append]
    have hCropWord : A.toWord = crop ++ (List.replicate (N - cropCount) a.toWord).flatten ++ Q := by
      rw [hword, hPower]
      simp only [crop, List.append_assoc]
    have hCropLeft : crop.length < (familyOcc ∅ i₀).1.length := by omega
    have hCropNear : (familyOcc ∅ i₀).1.length ≤ crop.length + a.toWord.length := by omega
    by_cases hBig : 79 * c.toWord.length ≤ U.length
    · obtain ⟨next, hNextIndex, hNextRoot, _hNextPrefix, hNextPosition, hNextFit⟩ :=
        exists_period_one_next_large_original_label_in_six_copies hm hn hbound hprev hFamily
          a crop Q (N - cropCount) hCropWord ha (by omega) i₀ i₂ i₃ c (hRoot _)
          hCropLeft (by rw [hBody _]; omega) (by rw [hBody _]; exact hBig)
          (by rw [hBody _]; exact hsharp) hCropNear (hPosAdd 3 (by omega)) hp₃ (by omega)
      exact rank_period_one_scan_false_of_five_original_starts hm hn hbound hr hprev
        hFamily hNarrow hSigned hTables hScan a crop Q (N - cropCount) hCropWord ha i₀ i₁ i₂ i₃
            next c U
        (hRoot _) (hRoot _) (hRoot _) (hRoot _) hNextRoot
        (hBody _) (hBody _) (hBody _) (hBody _) hp₁ hp₂ hp₃ hNextPosition
        (by omega) (by omega) (by omega) hNextIndex hFirstProper hLastProper hCropLeft
        (by omega) (by omega)
    · have hc : c ^ n ∈ relators n r := by
        have hRoot₀ : familyRoots ∅ i₀ = c := hRoot _
        rw [← hRoot₀]
        exact (hFamily.stage ∅).relator i₀ (hActive i₀)
      have hcPos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1.ne_one
            (FreeGroup.toWord_eq_nil_iff.mp hz))
      have hCost (k : Fin 13) : cost (indices k) false false false = (U.length : ℚ) /
          c.toWord.length := by
        have hrow := hTables.represents (indices k) false ∅ false false (by simp)
          (by intro j _; simp) (by intro j _; simp)
        have hs := ((hSigned.side ∅ (indices k)).unprocessed (by simp)).1
        have hlen := (hFamily.stage ∅).period_length (indices k) (hActive _)
        simp only [Bool.false_eq_true, ite_false, hs, hBody k, ← hlen, hRoot k] at hrow
        exact hrow.symm
      have hSmall : (U.length : ℚ) / c.toWord.length < 79 := by
        apply (div_lt_iff₀ (Nat.cast_pos.mpr hcPos)).mpr
        exact_mod_cast (show U.length < 79 * c.toWord.length by omega)
      apply rank_certification_scan_false_of_three_small_original_rows hbound hTables hScan i₀.val
          hFirstProper (by omega)
      intro x hxlo hxhi
      have hcases : x = i₀.val ∨ x = i₁.val ∨ x = i₂.val := by omega
      rcases hcases with h | h | h
      · have heq : (⟨x, by omega⟩ : Fin J) = i₀ := Fin.ext h
        rw [heq]
        change cost (indices ⟨q.val, by omega⟩) false false false < 79
        rw [hCost]
        exact hSmall
      · have heq : (⟨x, by omega⟩ : Fin J) = i₁ := Fin.ext h
        rw [heq]
        change cost (indices ⟨q.val + 1, by omega⟩) false false false < 79
        rw [hCost]
        exact hSmall
      · have heq : (⟨x, by omega⟩ : Fin J) = i₂ := Fin.ext h
        rw [heq]
        change cost (indices ⟨q.val + 2, by omega⟩) false false false < 79
        rw [hCost]
        exact hSmall

end

/-- Count the actual proper positions in the same thirteen-copy array. -/
private theorem prepared_proper_translate_card_le_three
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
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
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : 0 < a.toWord.length) (hN : 15 ≤ N) (indices : Fin 13 → Fin J)
    (hPosition : ∀ q, (familyOcc ∅ (indices q)).1.length =
      (familyOcc ∅ (indices 0)).1.length + q.val * a.toWord.length)
    (U : List (Fin m × Bool)) (hBody : ∀ q, (familyOcc ∅ (indices q)).2.1 = U)
    (c : FreeGroup (Fin m)) (hRoot : ∀ q, familyRoots ∅ (indices q) = c)
    (hleft : P.length < (familyOcc ∅ (indices 0)).1.length)
    (hNear : (familyOcc ∅ (indices 0)).1.length ≤ P.length + 3 * a.toWord.length)
    (hright : (familyOcc ∅ (indices 12)).1.length + U.length < P.length + N * a.toWord.length)
    (hsharp : U.length < a.toWord.length + c.toWord.length)
    (period : ℕ) (hperiod : 0 < period)
    (hIndex : ∀ q, (indices q).val = (indices 0).val + q.val * period)
    (hMove : ∀ i : Fin J, indices 0 ≤ i → i ≤ indices 11 → ∃ j : Fin J,
      j.val = i.val + period ∧ (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
      familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
      (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length)
    (hOrigin : start ≤ (indices 0).val) : (Finset.univ.filter (fun q : Fin 13 =>
      start < (indices q).val ∧ (indices q).val < start + t)).card ≤ 3 := by
  classical
  let proper := Finset.univ.filter (fun q : Fin 13 =>
    start < (indices q).val ∧ (indices q).val < start + t)
  change proper.card ≤ 3
  by_contra hnot
  have hlarge : 4 ≤ proper.card := by omega
  have hne : proper.Nonempty := Finset.card_pos.mp (by omega)
  let first := proper.min' hne
  let last := proper.max' hne
  have hFirst := (Finset.mem_filter.mp (Finset.min'_mem proper hne)).2.1
  have hLast := (Finset.mem_filter.mp (Finset.max'_mem proper hne)).2.2
  have hSub : proper ⊆ Finset.Icc first last := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le proper k hk, Finset.le_max' proper k hk⟩
  have hCard := Finset.card_le_card hSub
  rw [Fin.card_Icc] at hCard
  have hGap : first.val + 3 ≤ last.val := by omega
  have hOneLt : (indices 0).val < (indices 1).val := by
    rw [hIndex 1]
    change (indices 0).val < (indices 0).val + 1 * period
    omega
  have hOneLast : (indices 1).val ≤ (indices last).val := by
    rw [hIndex 1, hIndex last]
    change (indices 0).val + 1 * period ≤ (indices 0).val + last.val * period
    exact Nat.add_le_add_left (Nat.mul_le_mul_right period (by omega)) _
  have hOneMem : (1 : Fin 13) ∈ proper := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_le_of_lt hOrigin hOneLt, lt_of_le_of_lt hOneLast hLast⟩
  have hFirstOne : first ≤ 1 := Finset.min'_le proper 1 hOneMem
  have hFirstBound : first.val < 2 := by change first.val ≤ 1 at hFirstOne; omega
  have hLastIndex : (indices ⟨first.val + 3, by have := last.isLt; omega⟩).val ≤
      (indices last).val := by
    rw [hIndex _, hIndex last]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right period hGap) _
  exact prepared_four_proper_translates_impossible hm hn hbound hr hprev hFamily hNarrow hSigned
    hTables hScan a P Q N hword ha hN indices hPosition U hBody c hRoot hleft hNear hright hsharp
      period hperiod hIndex hMove ⟨first.val, hFirstBound⟩ hFirst (lt_of_le_of_lt hLastIndex hLast)

section PreparedCountSourceStops

variable {m n r N M : ℕ} {A B : FreeGroup (Fin m)}
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    {interacts : Fin N → Fin N → Prop}
    {allowedLeft allowedRight : Fin N → Bool → Prop}
    {minimum : Fin N → Bool → Bool × Bool}
    {corners : Fin N → Bool → Finset (Fin N)}
    {otherLengths : Fin M → ℕ}
    {otherCores : Fin M → List (Fin m × Bool)} {otherCoreRoots : Fin M → FreeGroup (Fin m)}
    {otherWords : Finset (Fin M) → FreeGroup (Fin m)}
    {otherFamilyOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherFamilyRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherFamilyLeft otherFamilyRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSideRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {otherSignedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {otherSignedLeft otherSignedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {otherSideCores : Fin M → Bool → List (Fin m × Bool)}
    {otherSideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    {otherCost : Fin M → Bool → Bool → Bool → ℚ}
    {otherInteracts : Fin M → Fin M → Prop}
    {otherAllowedLeft otherAllowedRight : Fin M → Bool → Prop}
    {otherMinimum : Fin M → Bool → Bool × Bool}
    {otherCorners : Fin M → Bool → Finset (Fin M)}
    {choice otherChoice : ℕ → Bool}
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

section

variable
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 1 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (H : FreeGroup (Fin m)) (hCanonical : H ∈ canonicalWords n (r + 1))
    (common oldTail newTail p P : List (Fin m × Bool))
    (hSourceWord : A.toWord = common ++ oldTail) (hInputWord : H.toWord = common ++ newTail)
    (hpP : p <+: P) (hpCases : p = common ∨ p = P)
    (base : Finset (Fin N)) (first : Fin N)


namespace prepared_actual_left_scan_cut

variable
    (hChoiceFirst : choice first.val = true) (hFirstMin : ∀ i ∈ base, first ≤ i)
    (hPSource : P.length ≤ (familyOcc ∅ first).1.length)
    {K : ℕ} (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M) (baseNew : Finset (Fin M))
    (hOldOrder : StrictMono oldIndex) (hNewOrder : StrictMono newIndex)
    (frozen : Finset (Fin N)) (hFrozenRange : ∀ k, oldIndex k ∉ frozen)
    (hCube : ∀ (T : Finset (Fin K)) (k : Fin K),
      signedOcc (frozen ∪ T.image oldIndex) (oldIndex k) =
        otherSignedOcc (baseNew ∆ T.image newIndex) (newIndex k))
    (hPeriods : ∀ k, lengths (oldIndex k) = otherLengths (newIndex k))
    (hOldMarginal : ∀ i : Fin N, (∀ k, oldIndex k ≠ i) → ∃ l q, cost i l (if i ∈ frozen then true
        else false) q < 78)
    (hNewMarginal : ∀ i : Fin M, (∀ k, newIndex k ≠ i) → ∃ l q, otherCost i l false q < 78)
    (hBaseCovered : baseNew ⊆ Finset.univ.image newIndex)
    (hRange : ∀ i : Fin N, i ∈ Set.range oldIndex ↔
      78 * lengths i ≤ (signedOcc base i).2.1.length)
    (hAtBase : ∀ k, signedOcc base (oldIndex k) = otherFamilyOcc ∅ (newIndex k))
    (mid : RankRephasedScanSource m n (r + 1) N)
    (hMidLengths : ∀ j, lengths j = mid.lengths j)
    (hMidMarks : ∀ T j, signedOcc T j = mid.signedOcc (frozen ∆ T) j)
    (anchor : Fin K) (hAnchor : oldIndex anchor = first)
    (observed : Fin M) (hObserved : p.length < (otherFamilyOcc ∅ observed).1.length)
    (hOriginIfP : p = P → (newIndex anchor).val ≤ observed.val)

include hRun hOtherRun common p P hpP hpCases base first hPSource oldIndex newIndex hOldOrder
    hNewOrder hRange hAtBase anchor hAnchor observed hObserved hOriginIfP in
private theorem left_cut_of_guarded_scan
    (hAnchorLeft : oldIndex anchor = first)
    (hLeftStopBefore : ∀ (owner : Fin N),
      (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length ≤ common.length →
        first < owner →
          ∃ endpoint,
            ((↑owner : ℕ) ≤ (↑(oldIndex endpoint) : ℕ) ∨
                (↑(oldIndex endpoint) : ℕ) + 1 = (↑owner : ℕ) ∧ ∀ (k : Fin K), oldIndex k ≠
      owner) ∧
              (↑(newIndex anchor) : ℕ) ≤ (↑observed : ℕ) ∧
                (endpoint = anchor ∨
                  ∃ own',
                    ∃ (ha' : (↑(newIndex anchor) : ℕ) + 1 < M),
                      ∃ t' g' mask' word',
                        RankCertificationScanWordHypotheses m n (r + 1) M otherLengths
      otherWords otherSignedOcc
                            otherSignedRoots (↑(newIndex anchor) : ℕ) t' ha' own'
                            (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q =
      true then 31 else 0) g' mask'
                            word' ∧
                          (↑(newIndex endpoint) : ℕ) ≤ (↑(newIndex anchor) : ℕ) + t'))
    (hEarlierLeftContext : ∀ k < first, (signedOcc base k).1 = (familyOcc ∅ k).1)
    (hEarlierBody : ∀ (k : Fin N), (↑k : ℕ) + 1 < (↑first : ℕ) → (signedOcc base k).2.1 =
      (familyOcc ∅ k).2.1) :
    ∃ cut,
      (cut = 0 ∨ ∃ endpoint, (↑(newIndex endpoint) : ℕ) = cut) ∧
        (Finset.univ.filter (fun k =>
          cut ≤ (newIndex k).val ∧
            (familyOcc ∅ (oldIndex k)).1.length + (familyOcc ∅ (oldIndex k)).2.1.length
              ≤ common.length)).card ≤
            1 ∧
          (cut ≤ (↑observed : ℕ) ∨
            ∃ own',
              ∃ (ha' : (↑(newIndex anchor) : ℕ) + 1 < M),
                ∃ t' g' mask' word',
                  RankCertificationScanWordHypotheses m n (r + 1) M otherLengths otherWords
      otherSignedOcc otherSignedRoots
                      (↑(newIndex anchor) : ℕ) t' ha' own'
                      (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true
      then 31 else 0) g' mask' word' ∧
                    (↑(newIndex anchor) : ℕ) ≤ (↑observed : ℕ) ∧ cut ≤ (↑(newIndex anchor) :
      ℕ) + t') := by
  classical
  have hLeftStopWithoutScan (owner : Fin N)
      (hOwnerWhole : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length ≤
          common.length)
      (hAfter : owner ≤ first) :
      (∃ endpoint : Fin K,
        (oldIndex endpoint = owner ∨ ((oldIndex endpoint).val + 1 = owner.val ∧ ∀ k,
            oldIndex k ≠ owner)) ∧
        (newIndex endpoint).val ≤ observed.val) ∨
      (owner.val = 0 ∧ ∀ k, oldIndex k ≠ owner) := by
    have hPosition (endpoint : Fin K) (hEnd : oldIndex endpoint ≤ owner) :
        (newIndex endpoint).val ≤ observed.val := by
      by_cases hpEq : p = P
      · have hFirstBefore : (newIndex anchor).val ≤ observed.val := hOriginIfP hpEq
        have hEndFirst : endpoint ≤ anchor := hOldOrder.le_iff_le.mp (by
          rw [hAnchorLeft]
          exact hEnd.trans hAfter)
        exact le_trans (hNewOrder.monotone hEndFirst) hFirstBefore
      · have hpEqL : p = common := hpCases.resolve_right hpEq
        have hEndLtFirst : oldIndex endpoint < first := by
          by_contra hnot
          have hEq : oldIndex endpoint = first := le_antisymm (hEnd.trans hAfter) (le_of_not_gt
              hnot)
          have hStart := hRun.family.ordered.monotone hEnd
          change (familyOcc ∅ (oldIndex endpoint)).1.length ≤
            (familyOcc ∅ owner).1.length at hStart
          rw [hEq] at hStart
          have hpLen := hpP.length_le
          rw [hpEqL] at hpLen
          have hpEqP : p = P := hpP.eq_of_length (by rw [hpEqL]; omega)
          exact hpEq hpEqP
        apply hOtherRun.family.ordered.le_iff_le.mp
        rw [← hAtBase endpoint, hEarlierLeftContext (oldIndex endpoint) hEndLtFirst]
        have hStart := hRun.family.ordered.monotone hEnd
        change (familyOcc ∅ (oldIndex endpoint)).1.length ≤ (familyOcc ∅ owner).1.length at hStart
        have h := hObserved
        rw [hpEqL] at h
        omega
    by_cases hOwnerCommon : ∃ endpoint, oldIndex endpoint = owner
    · obtain ⟨endpoint, hMap⟩ := hOwnerCommon
      exact Or.inl ⟨endpoint, Or.inl hMap, hPosition endpoint (by rw [hMap])⟩
    · have hOwnerMissing : ∀ k, oldIndex k ≠ owner := fun k hk => hOwnerCommon ⟨k, hk⟩
      by_cases hz : owner.val = 0
      · exact Or.inr ⟨hz, hOwnerMissing⟩
      · have hOwnerLt : owner < first := by
          apply lt_of_le_of_ne hAfter
          intro heq
          exact hOwnerMissing anchor (hAnchorLeft.trans heq.symm)
        let previous : Fin N := ⟨owner.val - 1, by have := owner.isLt; omega⟩
        have hBodyPrevious := hEarlierBody previous (by dsimp only [previous]; omega)
        have hEligible : 78 * lengths previous ≤ (signedOcc base previous).2.1.length := by
          rw [hBodyPrevious]
          exact (hRun.family.original_bounds previous).1
        obtain ⟨endpoint, hMap⟩ := (hRange previous).mpr hEligible
        apply Or.inl
        refine ⟨endpoint, Or.inr ⟨?_, hOwnerMissing⟩, hPosition endpoint ?_⟩
        · rw [hMap]; dsimp only [previous]; omega
        · rw [hMap]; change owner.val - 1 ≤ owner.val; omega
  have hLeftClosedCommonCard (owner : Fin N)
      (hLastWhole : ∀ k : Fin N,
        (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ common.length → k ≤ owner)
      (endpoint : Fin K)
      (hStop : owner.val ≤ (oldIndex endpoint).val ∨
        ((oldIndex endpoint).val + 1 = owner.val ∧ ∀ k, oldIndex k ≠ owner)) :
      (Finset.univ.filter (fun k : Fin K =>
        (newIndex endpoint).val ≤ (newIndex k).val ∧
        (familyOcc ∅ (oldIndex k)).1.length + (familyOcc ∅ (oldIndex k)).2.1.length ≤
            common.length)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hEach (k : Fin K) (hk :
        (newIndex endpoint).val ≤ (newIndex k).val ∧
        (familyOcc ∅ (oldIndex k)).1.length + (familyOcc ∅ (oldIndex k)).2.1.length ≤
            common.length) : k = endpoint := by
      have hlo := hOldOrder.monotone (hNewOrder.le_iff_le.mp hk.1)
      have hhi := hLastWhole (oldIndex k) hk.2
      apply hOldOrder.injective
      apply Fin.ext
      rcases hStop with hstop | ⟨hstop, hMissing⟩
      · change (oldIndex endpoint).val ≤ (oldIndex k).val at hlo
        change (oldIndex k).val ≤ owner.val at hhi
        omega
      · have hnot := hMissing k
        have hne : (oldIndex k).val ≠ owner.val := fun heq => hnot (Fin.ext heq)
        change (oldIndex endpoint).val ≤ (oldIndex k).val at hlo
        change (oldIndex k).val ≤ owner.val at hhi
        omega
    exact (hEach x (Finset.mem_filter.mp hx).2).trans (hEach y (Finset.mem_filter.mp hy).2).symm
  have hLeftCut : ∃ cut : ℕ, (cut = 0 ∨ ∃ endpoint : Fin K, (newIndex endpoint).val = cut) ∧
      (Finset.univ.filter (fun k : Fin K => cut ≤ (newIndex k).val ∧
        (familyOcc ∅ (oldIndex k)).1.length + (familyOcc ∅ (oldIndex k)).2.1.length ≤
            common.length)).card ≤ 1 ∧
      (cut ≤ observed.val ∨
        ∃ (own' : Bool) (ha' : (newIndex anchor).val + 1 < M)
          (t' : ℕ) (g' : ℕ → Bool) (mask' : Finset (Fin M)) (word' : FreeGroup (Fin m)),
          RankCertificationScanWordHypotheses m n (r + 1) M otherLengths otherWords otherSignedOcc
              otherSignedRoots
            (newIndex anchor).val t' ha' own'
            (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
            g' mask' word' ∧ (newIndex anchor).val ≤ observed.val ∧
              cut ≤ (newIndex anchor).val + t') := by
    let wholeLeft := Finset.univ.filter (fun k : Fin N =>
      (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ common.length)
    by_cases hNe : wholeLeft.Nonempty
    · let owner := wholeLeft.max' hNe
      have hOwnerWhole : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length ≤
          common.length :=
        (Finset.mem_filter.mp (Finset.max'_mem wholeLeft hNe)).2
      have hOwnerLast (k : Fin N)
          (hk : (familyOcc ∅ k).1.length + (familyOcc ∅ k).2.1.length ≤ common.length) : k ≤
              owner :=
        Finset.le_max' wholeLeft k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      by_cases hBefore : first < owner
      · obtain ⟨endpoint, hStop, hOrigin, hScanOrAnchor⟩ := hLeftStopBefore owner hOwnerWhole
          hBefore
        refine ⟨(newIndex endpoint).val, Or.inr ⟨endpoint, rfl⟩, hLeftClosedCommonCard owner
            hOwnerLast endpoint hStop, ?_⟩
        rcases hScanOrAnchor with hEq | ⟨own', ha', t', g', mask', word', hScan, hEndpoint⟩
        · apply Or.inl
          simpa only [hEq] using hOrigin
        · exact Or.inr ⟨own', ha', t', g', mask', word', hScan, hOrigin, hEndpoint⟩
      · obtain ⟨endpoint, hStop, hPosition⟩ | ⟨hZero, hMissing⟩ :=
          hLeftStopWithoutScan owner hOwnerWhole (le_of_not_gt hBefore)
        · have hStop' : owner.val ≤ (oldIndex endpoint).val ∨
              ((oldIndex endpoint).val + 1 = owner.val ∧ ∀ k, oldIndex k ≠ owner) := by
            rcases hStop with hEq | hDrop
            · exact Or.inl (by rw [hEq])
            · exact Or.inr hDrop
          refine ⟨(newIndex endpoint).val, Or.inr ⟨endpoint, rfl⟩, hLeftClosedCommonCard owner
              hOwnerLast endpoint hStop', Or.inl ?_⟩
          exact hPosition
        · refine ⟨0, Or.inl rfl, ?_, Or.inl (Nat.zero_le _)⟩
          apply Finset.card_le_one.mpr
          intro x hx y _hy
          have hWhole := (Finset.mem_filter.mp hx).2.2
          have hOwnerBound := hOwnerLast (oldIndex x) hWhole
          have hEq : oldIndex x = owner := Fin.ext (by
            change (oldIndex x).val ≤ owner.val at hOwnerBound
            omega)
          exact False.elim (hMissing x hEq)
    · refine ⟨0, Or.inl rfl, ?_, Or.inl (Nat.zero_le _)⟩
      apply Finset.card_le_one.mpr
      intro x hx y _hy
      have hWhole := (Finset.mem_filter.mp hx).2.2
      exact False.elim (hNe ⟨oldIndex x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWhole⟩⟩)
  exact hLeftCut

end prepared_actual_left_scan_cut

open prepared_actual_left_scan_cut

include hRun hOtherRun hm hn hbound hr hprev H hCanonical common oldTail newTail p P hSourceWord
    hInputWord hpP hpCases base first in
private theorem prepared_actual_left_scan_cut
    (_hFirst : first ∈ base)
    (hChoiceFirst : choice first.val = true) (hFirstMin : ∀ i ∈ base, first ≤ i)
    (hPSource : P.length ≤ (familyOcc ∅ first).1.length)
    {K : ℕ} (oldIndex : Fin K → Fin N) (newIndex : Fin K → Fin M) (baseNew : Finset (Fin M))
    (hOldOrder : StrictMono oldIndex) (hNewOrder : StrictMono newIndex)
    (frozen : Finset (Fin N)) (hFrozenRange : ∀ k, oldIndex k ∉ frozen)
    (hCube : ∀ (T : Finset (Fin K)) (k : Fin K),
      signedOcc (frozen ∪ T.image oldIndex) (oldIndex k) =
        otherSignedOcc (baseNew ∆ T.image newIndex) (newIndex k))
    (hPeriods : ∀ k, lengths (oldIndex k) = otherLengths (newIndex k))
    (hOldMarginal : ∀ i : Fin N, (∀ k, oldIndex k ≠ i) → ∃ l q, cost i l (if i ∈ frozen then true
        else false) q < 78)
    (hNewMarginal : ∀ i : Fin M, (∀ k, newIndex k ≠ i) → ∃ l q, otherCost i l false q < 78)
    (hBaseCovered : baseNew ⊆ Finset.univ.image newIndex)
    (hRange : ∀ i : Fin N, i ∈ Set.range oldIndex ↔
      78 * lengths i ≤ (signedOcc base i).2.1.length)
    (hAtBase : ∀ k, signedOcc base (oldIndex k) = otherFamilyOcc ∅ (newIndex k))
    (mid : RankRephasedScanSource m n (r + 1) N)
    (hMidLengths : ∀ j, lengths j = mid.lengths j)
    (hMidMarks : ∀ T j, signedOcc T j = mid.signedOcc (frozen ∆ T) j)
    (anchor : Fin K) (hAnchor : oldIndex anchor = first)
    (observed : Fin M) (hObserved : p.length < (otherFamilyOcc ∅ observed).1.length)
    (hOriginIfP : p = P → (newIndex anchor).val ≤ observed.val) :
    ∃ cut : ℕ, (cut = 0 ∨ ∃ endpoint : Fin K, (newIndex endpoint).val = cut) ∧
      (Finset.univ.filter (fun k : Fin K => cut ≤ (newIndex k).val ∧
        (familyOcc ∅ (oldIndex k)).1.length + (familyOcc ∅ (oldIndex k)).2.1.length ≤
            common.length)).card ≤ 1 ∧
      (cut ≤ observed.val ∨ ∃ (own' : Bool) (ha' : (newIndex anchor).val + 1 < M)
        (t' : ℕ) (g' : ℕ → Bool) (mask' : Finset (Fin M)) (word' : FreeGroup (Fin m)),
        RankCertificationScanWordHypotheses m n (r + 1) M otherLengths otherWords otherSignedOcc
            otherSignedRoots
          (newIndex anchor).val t' ha' own'
          (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
          g' mask' word' ∧ (newIndex anchor).val ≤ observed.val ∧ cut ≤ (newIndex anchor).val +
              t') := by
  classical
  have hPSourceStart := hPSource
  have hAnchorLeft := hAnchor
  have hAnchorOcc : otherFamilyOcc ∅ (newIndex anchor) = signedOcc base first := by
    rw [← hAnchor]
    exact (hAtBase anchor).symm
  have hInputReplay := canonical_word_has_winner_self_replay m n hm hn hbound r hr triangles hprev
      H hCanonical
  obtain ⟨_, _, Ni, inputLengths, inputCores, inputCoreRoots, inputWords, inputOcc, inputRoots,
    inputLeft, inputRight, inputSideOcc, inputSideRoots, inputSigned, inputSignedRoots,
    inputSignedLeft, inputSignedRight, inputSideCores, inputSideCoreRoots, inputCost,
        inputInteracts,
    inputAllowedLeft, inputAllowedRight, inputMinimum, inputCorners, inputChoice, inputRun, _⟩ :=
      (isRankWinnerOutput_iff n (r + 1) H H).mp hInputReplay
  have hLeftStopBefore (owner : Fin N)
      (hOwnerWhole : (familyOcc ∅ owner).1.length + (familyOcc ∅ owner).2.1.length ≤ common.length)
      (hBefore : first < owner) :
      ∃ endpoint : Fin K,
        (owner.val ≤ (oldIndex endpoint).val ∨
          ((oldIndex endpoint).val + 1 = owner.val ∧ ∀ k, oldIndex k ≠ owner)) ∧
        (newIndex anchor).val ≤ observed.val ∧
        (endpoint = anchor ∨ ∃ (own' : Bool) (ha' : (newIndex anchor).val + 1 < M)
          (t' : ℕ) (g' : ℕ → Bool) (mask' : Finset (Fin M)) (word' : FreeGroup (Fin m)),
          RankCertificationScanWordHypotheses m n (r + 1) M otherLengths otherWords otherSignedOcc
              otherSignedRoots
            (newIndex anchor).val t' ha' own'
            (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
            g' mask' word' ∧ (newIndex endpoint).val ≤ (newIndex anchor).val + t') := by
    have hSourceStart := hRun.family.ordered hBefore
    change (familyOcc ∅ first).1.length < (familyOcc ∅ owner).1.length at hSourceStart
    have hpEq : p = P := by
      rcases hpCases with heq | heq
      · have hpLen := hpP.length_le
        rw [heq] at hpLen
        omega
      · exact heq
    have hOrigin : (newIndex anchor).val ≤ observed.val := hOriginIfP hpEq
    have hKN : owner.val + 1 ≤ N := by have := owner.isLt; omega
    have hOwner : Fin.castLE hKN (Fin.last owner.val) = owner := Fin.ext rfl
    let earlier : Fin owner.val := ⟨first.val, hBefore⟩
    have hOwnerLong : 78 * (familyRoots ∅ (Fin.castLE hKN (Fin.last owner.val))).toWord.length ≤
        (familyOcc ∅ owner).2.1.length := by
      have hActive : owner ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
      rw [hOwner, (hRun.family.stage ∅).period_length owner hActive]
      exact (hRun.family.original_bounds owner).1
    obtain ⟨_, own, hStart, t, gChoice, scanMask, scanWord, hScan,
        hEssential, hOwnerReached, hProperLong⟩ :=
      exists_rank_prepared_source_scan_at_long_common_prefix_trace
        (hRun := hRun) (hOtherRun := inputRun) (hm := hm) (hn := hn) (hbound := hbound)
        (hr := hr) (hprev := hprev) (hCanonical := hCanonical) (hKN := hKN)
        (common := common) (oldTail := oldTail) (newTail := newTail)
        (hA := hSourceWord)
        (hB := hInputWord)
        (trace := (familyOcc ∅ owner).2.1)
        (hTrace := by simpa only [hOwner] using (List.prefix_refl (familyOcc ∅ owner).2.1))
        (hLong := hOwnerLong) (hFits := by simpa only [hOwner] using hOwnerWhole)
        (j := earlier) (hProcessed := hChoiceFirst)
    have hReached : owner.val ≤ first.val + t := by dsimp only [earlier] at hOwnerReached; omega
    let nextSource : Fin N := ⟨first.val + 1, hStart⟩
    have hInitialCover : first ⋖ nextSource := by rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
    by_cases hNextCommon : ∃ next, oldIndex next = nextSource
    · obtain ⟨next, hNextMap⟩ := hNextCommon
      have hOldCover : oldIndex anchor ⋖ oldIndex next := by
        rw [hAnchorLeft, hNextMap]
        exact hInitialCover
      have hInitialEdge : interacts (oldIndex anchor) (oldIndex next) := by
        rw [hAnchorLeft, hNextMap]
        apply hEssential first nextSource hInitialCover
        · exact le_rfl
        · have htPos := hScan.end_pos; dsimp only [nextSource]; omega
      obtain ⟨hStart', t', g', mask', W', hOutputScan, _hOutputEdges, Lc, endpoint,
          hLc, hOldEndpoint, hNewEndpoint, hNewLength, hDropped⟩ :=
        prepared_output_scan_of_rephased_source_scan hOldOrder hNewOrder frozen hFrozenRange
          hCube hPeriods hOldMarginal hNewMarginal hBaseCovered
          hRun.tables hOtherRun.tables hRun.signed hOtherRun.signed
          interacts allowedLeft allowedRight otherInteracts otherAllowedLeft otherAllowedRight
          hRun.policy hOtherRun.policy mid hMidLengths hMidMarks hbound anchor next hOldCover
              hInitialEdge
          (ha := by simpa only [hAnchorLeft, earlier] using hStart)
          (hScan := by
            have hScanCopy := hScan
            simp only [hAnchorLeft, earlier] at hScanCopy ⊢
            exact hScanCopy)
      rw [hAnchorLeft] at hOldEndpoint hDropped
      refine ⟨endpoint, ?_, hOrigin, Or.inr ⟨_, hStart', t', g', mask', W', hOutputScan, ?_⟩⟩
      · by_cases hle : owner.val ≤ (oldIndex endpoint).val
        · exact Or.inl hle
        · have hDrop : Lc + 1 = t := by rcases hLc with h | h <;> omega
          have hOwnerIndex : (oldIndex endpoint).val + 1 = owner.val := by omega
          exact Or.inr ⟨hOwnerIndex, fun k hk => hDropped hDrop k (by rw [hk]; omega)⟩
      · rcases hNewLength with h | h <;> omega
    · have hNotCommon (k : Fin K) : (oldIndex k).val ≠ first.val + 1 := by
        intro heq
        exact hNextCommon ⟨k, Fin.ext heq⟩
      have htOne : t = 1 := by
        by_contra hnot
        have htPos := hScan.end_pos
        have htLong : 1 < t := by omega
        have hLong := hProperLong 1 (by omega) htLong base
        change 78 * (signedRoots base nextSource).toWord.length ≤
          (signedOcc base nextSource).2.1.length at hLong
        have hLen := (hRun.signed.side base nextSource).period_length
        have hEligible : 78 * lengths nextSource ≤ (signedOcc base nextSource).2.1.length := by
          simpa only [hLen] using hLong
        obtain ⟨k, hk⟩ := (hRange nextSource).mpr hEligible
        exact hNextCommon ⟨k, hk⟩
      have hOwnerEq : owner.val = first.val + 1 := by omega
      refine ⟨anchor, Or.inr ⟨?_, ?_⟩, hOrigin, Or.inl rfl⟩
      · rw [hAnchorLeft]; omega
      · intro k hk
        exact hNotCommon k (by rw [hk]; omega)
  have hEarlierLeftContext (k : Fin N) (hk : k < first) :
      (signedOcc base k).1 = (familyOcc ∅ k).1 := by
    have h := finite_subset_locality (fun _ : Fin N => False) base
      (fun T => (signedOcc T k).1)
      (by
        intro T hT i hi _hFalse
        have hiMask := (Finset.mem_sdiff.mp hi).1
        have hki : k < i := hk.trans_le (hFirstMin i hiMask)
        exact ((hRun.signed.face T i (Finset.mem_sdiff.mp hi).2 k (ne_of_lt hki)).before_context
            hki).1)
      base (Finset.Subset.refl _)
    have hLocal : (signedOcc base k).1 = (signedOcc ∅ k).1 := by
      simpa only [Finset.filter_false] using h
    exact hLocal.trans (congrArg (fun x => x.1) ((hRun.signed.side ∅ k).unprocessed (by simp)).1)
  have hEarlierBody (k : Fin N) (hk : k.val + 1 < first.val) :
      (signedOcc base k).2.1 = (familyOcc ∅ k).2.1 := by
    have h := finite_subset_locality (fun _ : Fin N => False) base
      (fun T => (signedOcc T k).2.1)
      (by
        intro T hT i hi _hFalse
        have hiMask := (Finset.mem_sdiff.mp hi).1
        have hmin := hFirstMin i hiMask
        have hki : k ≠ i := by intro heq; have := congrArg Fin.val heq; omega
        have hNonadj : ¬(i.val + 1 = k.val ∨ k.val + 1 = i.val) := by omega
        exact ((hRun.signed.face T i (Finset.mem_sdiff.mp hi).2 k hki).noninteracting hNonadj).1)
      base (Finset.Subset.refl _)
    have hLocal : (signedOcc base k).2.1 = (signedOcc ∅ k).2.1 := by
      simpa only [Finset.filter_false] using h
    exact hLocal.trans (congrArg (fun x => x.2.1) ((hRun.signed.side ∅ k).unprocessed (by simp)).1)
  exact left_cut_of_guarded_scan
    hRun hOtherRun common p P hpP hpCases base first hPSource oldIndex newIndex hOldOrder
    hNewOrder hRange hAtBase anchor hAnchor observed hObserved hOriginIfP hAnchorLeft
    hLeftStopBefore hEarlierLeftContext hEarlierBody

end
end PreparedCountSourceStops

private theorem prepared_closed_scan_array_le_four
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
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
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (a : FreeGroup (Fin m)) (P Q : List (Fin m × Bool)) (N : ℕ)
    (hword : A.toWord = P ++ (List.replicate N a.toWord).flatten ++ Q)
    (ha : 0 < a.toWord.length) (hN : 15 ≤ N) (indices : Fin 13 → Fin J)
    (hPosition : ∀ q, (familyOcc ∅ (indices q)).1.length =
      (familyOcc ∅ (indices 0)).1.length + q.val * a.toWord.length)
    (U : List (Fin m × Bool)) (hBody : ∀ q, (familyOcc ∅ (indices q)).2.1 = U)
    (c : FreeGroup (Fin m)) (hRoot : ∀ q, familyRoots ∅ (indices q) = c)
    (hleft : P.length < (familyOcc ∅ (indices 0)).1.length)
    (hNear : (familyOcc ∅ (indices 0)).1.length ≤ P.length + 3 * a.toWord.length)
    (hright : (familyOcc ∅ (indices 12)).1.length + U.length < P.length + N * a.toWord.length)
    (hsharp : U.length < a.toWord.length + c.toWord.length)
    (period : ℕ) (hperiod : 0 < period)
    (hIndex : ∀ q, (indices q).val = (indices 0).val + q.val * period)
    (hMove : ∀ i : Fin J, indices 0 ≤ i → i ≤ indices 11 → ∃ j : Fin J,
      j.val = i.val + period ∧ (familyOcc ∅ j).2.1 = (familyOcc ∅ i).2.1 ∧
      familyRoots ∅ j = familyRoots ∅ i ∧ lengths j = lengths i ∧
      (familyOcc ∅ j).1.length = (familyOcc ∅ i).1.length + a.toWord.length)
    (hOrigin : start ≤ (indices 0).val)
    (cut : ℕ) (hCut : cut ≤ start + t) :
    (Finset.univ.filter (fun q : Fin 13 => (indices q).val < cut)).card ≤ 4 ∧
    (∀ q : Fin 13, (indices q).val < cut →
      (q = 0 ∧ (indices q).val = start) ∨ ∀ l right, 78 ≤ cost (indices q) l false right) ∧
    ((Finset.univ.filter (fun q : Fin 13 => (indices q).val < cut)).card = 4 →
      (indices 0).val = start ∧ (indices 3).val < start + t) := by
  classical
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hIndexOrder : StrictMono indices := by
    intro x y hxy
    change (indices x).val < (indices y).val
    rw [hIndex x, hIndex y]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hxy hperiod) _
  have hBound := hScan.end_bound
  let proper := Finset.univ.filter (fun q : Fin 13 =>
    start < (indices q).val ∧
      (indices q).val < start + t)
  let atAnchor := Finset.univ.filter (fun q : Fin 13 => (indices q).val = start)
  let left := Finset.univ.filter (fun q : Fin 13 => (indices q).val < cut)
  have hProperCard : proper.card ≤ 3 :=
    prepared_proper_translate_card_le_three hm hn hbound hr hprev
      hFamily hNarrow hSigned hTables hScan a P Q N hword
      ha hN indices hPosition U hBody c hRoot hleft
      hNear hright hsharp period hperiod hIndex hMove hOrigin
  have hAtAnchorCard : atAnchor.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    apply hIndexOrder.injective
    apply Fin.ext
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have hAbove (q : Fin 13) : start ≤ (indices q).val :=
    hOrigin.trans (hIndexOrder.monotone (show (0 : Fin 13) ≤ q from Nat.zero_le _))
  have hLeftSub : left ⊆ proper ∪ atAnchor := by
    intro q hq
    have hqEnd := (Finset.mem_filter.mp hq).2
    by_cases hEq : (indices q).val = start
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := hAbove q
      omega⟩)
  have hCount : left.card ≤ 4 :=
    (Finset.card_le_card hLeftSub).trans ((Finset.card_union_le _ _).trans (by omega))
  refine ⟨hCount, ?_, ?_⟩
  · intro q hq
    by_cases hEq : (indices q).val = start
    · left
      refine ⟨?_, hEq⟩
      apply hIndexOrder.injective
      apply Fin.ext
      exact le_antisymm (hEq.le.trans hOrigin)
        (hIndexOrder.monotone (show (0 : Fin 13) ≤ q from Nat.zero_le _))
    · right
      intro l right
      have hBelow := hAbove q
      have hHigh : (indices q).val < start + t := by omega
      have hNon := rank_certification_scan_interior_not_marginal hTables hScan
        ((indices q).val - start) (by omega) (by omega)
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence ((indices
            q).val - start))).1
        (rank_certification_marginal_threshold_band hbound (rankCertificationSequence ((indices
            q).val - start))).2 l false right
      simpa only [Nat.add_sub_of_le hBelow] using hNon
  · intro hFour
    change left.card = 4 at hFour
    have hFirstEq : (indices 0).val = start := by
      by_contra hnot
      have hEveryProper : left ⊆ proper := by
        intro q hq
        have hqEnd := (Finset.mem_filter.mp hq).2
        have hqOrder := hIndexOrder.monotone (show (0 : Fin 13) ≤ q from Nat.zero_le _)
        change (indices 0).val ≤ (indices q).val at hqOrder
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have h := (Finset.card_le_card hEveryProper).trans hProperCard
      omega
    refine ⟨hFirstEq, ?_⟩
    have hThirdLeft : (indices 3).val < cut := by
      by_contra hnot
      have hSmall : left ⊆ Finset.Iio (3 : Fin 13) := by
        intro q hq
        have hqEnd := (Finset.mem_filter.mp hq).2
        apply Finset.mem_Iio.mpr
        by_contra hqNot
        have hqOrder := hIndexOrder.monotone (le_of_not_gt hqNot)
        change (indices 3).val ≤ (indices q).val at hqOrder
        omega
      have h := Finset.card_le_card hSmall
      rw [Fin.card_Iio] at h
      change left.card ≤ 3 at h
      omega
    exact hThirdLeft.trans_le hCut

private theorem prepared_scan_cost_crossing
    {m n s J : ℕ} {lengths : Fin J → ℕ}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {ha : start + 1 < J} {own : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n s J lengths words signedOcc signedRoots
      start t ha own threshold g mask W)
    (j : Fin J) (hlo : start < j.val) (hhi : j.val < start + t) :
    cost j (g (j.val - 1)) (g j.val) (g (j.val + 1)) ≤ threshold (j.val - start) ∧
      threshold (j.val - start) < cost j (g (j.val - 1)) (g j.val) (!(g (j.val + 1))) := by
  have hBound := hScan.end_bound
  let q := j.val - start
  have hEq : start + q = j.val := by dsimp only [q]; omega
  have hRows := hScan.rows q (by dsimp only [q]; omega) (by dsimp only [q]; omega)
  have hCurrent := rank_certification_measure_of_choice hTables g ⟨start + q, by omega⟩
  have hToggle := rank_certification_measure_after_next_choice_toggle hTables g
    ⟨start + q, by omega⟩ ⟨start + q + 1, by omega⟩ rfl
  rw [← hScan.mask_eq] at hCurrent hToggle
  dsimp only at hRows
  rw [hCurrent, hToggle] at hRows
  simpa only [hEq] using hRows

private theorem prepared_scan_initial_cost_minimum
    {m n s J : ℕ} {lengths : Fin J → ℕ}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    {start t : ℕ} {ha : start + 1 < J} {own : Bool} {threshold : ℕ → ℚ}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {W : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n s J lengths words signedOcc signedRoots
      start t ha own threshold g mask W) :
    cost ⟨start + 1, ha⟩ (g start) (g (start + 1)) (g (start + 2)) ≤
      cost ⟨start + 1, ha⟩ (!(g start)) (g (start + 1)) (g (start + 2)) := by
  have hInitial := hScan.initial.1
  have hCurrent := rank_certification_measure_of_choice hTables g ⟨start + 1, ha⟩
  have hToggle := rank_certification_measure_after_previous_choice_toggle hTables g
    ⟨start, by have := hScan.end_bound; omega⟩ ⟨start + 1, ha⟩ rfl
  rw [← hScan.mask_eq] at hCurrent hToggle
  rw [hCurrent, hToggle] at hInitial
  simpa only [Nat.add_sub_cancel, Nat.add_assoc] using hInitial

private abbrev SingleLabelPeriodConstraints
    (m n r No Kc : ℕ) (outLengths : Fin No → ℕ)
    (outWords : Finset (Fin No) → FreeGroup (Fin m))
    (outSigned : Finset (Fin No) → Fin No →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outCost : Fin No → Bool → Bool → Bool → ℚ)
    (newIndex : Fin Kc → Fin No) (indices : Fin 13 → Fin No) (labelPeriod : ℕ)
    (anchorLeft anchorRight : Fin Kc) : Prop :=
    let newIndexInv : Fin Kc → Fin No := fun k => (newIndex k.rev).rev
    ∀ (_ : ℕ),
    ∀ (labelPeriodInv : ℕ),
    ∀ (_ : 0 < labelPeriodInv),
    ∀ (_ : labelPeriodInv = labelPeriod),
    ∀ (_ : ∀ (k : ℕ) (hk : k ≤ 10) (l own right : Bool), outCost (indices 1) l own right =
      outCost (indices ⟨k + 1, (by omega)⟩) l own right),
    ∀ (_ : ∃ j, newIndex j = indices 0),
    ∀ (_ : ∃ j, newIndex j = indices 12),
    ∀ (ownL : Bool),
    ∀ (haL : (↑(newIndex anchorLeft) : ℕ) + 1 < No),
    ∀ (tL : ℕ),
    ∀ (gLeft : ℕ → Bool),
    ∀ (maskL : Finset (Fin No)),
    ∀ (wordL : FreeGroup (Fin m)),
    ∀ (_ : RankCertificationScanWordHypotheses m n (r + 1) No outLengths outWords outSigned
      outSignedRoots
      (↑(newIndex anchorLeft) : ℕ) tL haL ownL
      (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31 else 0)
      gLeft maskL wordL),
    ∀ (_ : (↑(newIndex anchorLeft) : ℕ) ≤ (↑(indices 0) : ℕ)),
    ∀ (_ : ℕ),
    ∀ (gInv : ℕ → Bool),
    ∀ (_ : (↑(indices 0) : ℕ) = (↑(newIndex anchorLeft) : ℕ)),
    ∀ (_ : (↑(indices 3) : ℕ) < (↑(newIndex anchorLeft) : ℕ) + tL),
    ∀ (_ : (↑(newIndex anchorLeft) : ℕ) + tL < No),
    ∀ (_ : (↑(indices 1) : ℕ) = (↑(indices 0) : ℕ) + 1 * labelPeriod),
    ∀ (_ : (↑(indices 3) : ℕ) = (↑(indices 0) : ℕ) + 3 * labelPeriod),
    ∀ (_ : (↑(indices 9) : ℕ) = (↑(indices 0) : ℕ) + 9 * labelPeriod),
    ∀ (_ : (↑(indices 11) : ℕ) = (↑(indices 0) : ℕ) + 11 * labelPeriod),
    ∀ (_ : (↑(indices 12) : ℕ) = (↑(indices 0) : ℕ) + 12 * labelPeriod),
    let center₀ : Fin No := ⟨(↑(indices 0) : ℕ) + 1, (by omega)⟩
    let center₉ : Fin No := ⟨(↑(indices 9) : ℕ) + 1, (by omega)⟩
    let gRight : ℕ → Bool := fun k => gInv (No - (k + 1))
    ∀ (_ : (↑(newIndex anchorLeft) : ℕ) < (↑(indices 1) : ℕ) ∧ (↑(indices 1) : ℕ) <
      (↑(newIndex anchorLeft) : ℕ) + tL),
    ∀ (_ : ∀ (q : ℕ), (↑(n / 2) : ℚ) + 46 ≤ (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence
      q = true then 31 else 0),
    ∀ (_ : (outCost center₀ (gLeft ((↑center₀ : ℕ) - 1)) (gLeft (↑center₀ : ℕ)) (gLeft
      ((↑center₀ : ℕ) + 1)) ≤
        (↑(n / 2) : ℚ) + 46 +
          if rankCertificationSequence ((↑center₀ : ℕ) - (↑(newIndex anchorLeft) : ℕ)) = true
      then 31 else 0) ∧
      ((↑(n / 2) : ℚ) + 46 +
          if rankCertificationSequence ((↑center₀ : ℕ) - (↑(newIndex anchorLeft) : ℕ)) = true
      then 31 else 0) <
        outCost center₀ (gLeft ((↑center₀ : ℕ) - 1)) (gLeft (↑center₀ : ℕ)) !gLeft ((↑center₀
      : ℕ) + 1)),
    ∀ (_ : (outCost (indices 1) (gLeft ((↑(indices 1) : ℕ) - 1)) (gLeft (↑(indices 1) : ℕ))
      (gLeft ((↑(indices 1) : ℕ) + 1)) ≤
        (↑(n / 2) : ℚ) + 46 +
          if rankCertificationSequence ((↑(indices 1) : ℕ) - (↑(newIndex anchorLeft) : ℕ)) =
      true then 31 else 0) ∧
      ((↑(n / 2) : ℚ) + 46 +
          if rankCertificationSequence ((↑(indices 1) : ℕ) - (↑(newIndex anchorLeft) : ℕ)) =
      true then 31 else 0) <
        outCost (indices 1) (gLeft ((↑(indices 1) : ℕ) - 1)) (gLeft (↑(indices 1) : ℕ)) !gLeft
      ((↑(indices 1) : ℕ) + 1)),
    ∀ (_ : (outCost center₉ (gRight ((↑center₉ : ℕ) - 1)) (gRight (↑center₉ : ℕ)) (gRight
      ((↑center₉ : ℕ) + 1)) ≤
        (↑(n / 2) : ℚ) + 46 +
          if rankCertificationSequence ((↑center₉.rev : ℕ) - (↑(newIndexInv anchorRight.rev) :
      ℕ)) = true then 31 else 0) ∧
      ((↑(n / 2) : ℚ) + 46 +
          if rankCertificationSequence ((↑center₉.rev : ℕ) - (↑(newIndexInv anchorRight.rev) :
      ℕ)) = true then 31 else 0) <
        outCost center₉ (!gRight ((↑center₉ : ℕ) - 1)) (gRight (↑center₉ : ℕ)) (gRight
      ((↑center₉ : ℕ) + 1))),
    ∀ (_ : (outCost (indices 9) (gRight ((↑(indices 9) : ℕ) - 1)) (gRight (↑(indices 9) : ℕ))
      (gRight ((↑(indices 9) : ℕ) + 1)) ≤
        (↑(n / 2) : ℚ) + 46 +
          if rankCertificationSequence ((↑(indices 9).rev : ℕ) - (↑(newIndexInv
      anchorRight.rev) : ℕ)) = true then 31
          else 0) ∧
      ((↑(n / 2) : ℚ) + 46 +
          if rankCertificationSequence ((↑(indices 9).rev : ℕ) - (↑(newIndexInv
      anchorRight.rev) : ℕ)) = true then 31
          else 0) <
        outCost (indices 9) (!gRight ((↑(indices 9) : ℕ) - 1)) (gRight (↑(indices 9) : ℕ))
      (gRight ((↑(indices 9) : ℕ) + 1))),
    ∀ (_ : ∀ (l own right : Bool), outCost center₀ l own right = outCost center₉ l own right),
    False

private theorem exclude_a_single_label_period
    (m : ℕ) (n : ℕ) (hbound : 491 ≤ n) (r : ℕ) (_ : FreeGroup (Fin m)) (_ : FreeGroup (Fin m))
    (W : FreeGroup (Fin m)) (_ : FreeGroup (Fin m)) (_ : FreeGroup (Fin m))
    (_ : FreeGroup (Fin m)) (_ : ℕ) (_ : List (Fin m × Bool)) (_ : FreeGroup (Fin m))
    (Ns : ℕ)
    (_ : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m ×
      Bool))
    (_ : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m ×
      Bool))
    (_ : ℕ → Bool) (No : ℕ) (outLengths : Fin No → ℕ) (outCores : Fin No → List (Fin m × Bool))
    (outCoreRoots : Fin No → FreeGroup (Fin m))
    (outWords : Finset (Fin No) → FreeGroup (Fin m))
    (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin
      m × Bool))
    (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideCores : Fin No → Bool → List (Fin m × Bool))
    (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m))
    (outCost : Fin No → Bool → Bool → Bool → ℚ)
    (outInteracts : Fin No → Fin No → Prop) (outAllowedLeft : Fin No → Bool → Prop)
    (outAllowedRight : Fin No → Bool → Prop)
    (outMinimum : Fin No → Bool → Bool × Bool) (outCorners : Fin No → Bool → Finset (Fin No))
    (outChoice : ℕ → Bool)
    (outRun : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores outCoreRoots
      outWords outOcc outRoots outLeft outRight
      outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight
      outSideCores outSideCoreRoots outCost
      outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice)
    (Kc : ℕ) (_ : Fin Kc → Fin Ns) (newIndex : Fin Kc → Fin No) (_ : List (Fin m × Bool))
    (_ : List (Fin m × Bool))
    (indices : Fin 13 → Fin No) (labelPeriod : ℕ)
    (hRows : ∀ (i j : Fin No),
      (↑j : ℕ) = (↑i : ℕ) + labelPeriod →
        (↑(indices 0) : ℕ) + 1 ≤ (↑i : ℕ) →
          (↑i : ℕ) + 1 ≤ (↑(indices 11) : ℕ) → ∀ (l own right : Bool), outCost i l own right =
      outCost j l own right)
    (_ : Fin Ns) (_ : Fin Ns) (_ : FreeGroup (Fin m)) (_ : FreeGroup (Fin m))
    (anchorLeft : Fin Kc)
    (anchorRight : Fin Kc) (_ : FreeGroup (Fin m)) (_ : FreeGroup (Fin m)) (_ : Finset (Fin Ns))
    (_ : ℕ) :
    SingleLabelPeriodConstraints m n r No Kc outLengths outWords outSigned outSignedRoots
      outCost newIndex indices labelPeriod anchorLeft anchorRight := by
  unfold SingleLabelPeriodConstraints
  classical
  intro newIndexInv rightCutInv labelPeriodInv hLabelPeriodInv hSameLabelPeriod hMiddleRows
    hFirstMapped hLastMapped ownL haL tL gLeft maskL wordL hScanL hOriginL tR gInv hStartL
    hProperL₃ hEndBoundL hIndex₁ hIndex₃ hIndex₉ hIndex₁₁ hIndex₁₂ center₀ center₉ gRight
    hProperNextL hThreshold hLeftCenterRow hLeftNextRow hRightCenterRow hRightMarkerRow
    hCenterRows
  have hInitialWeak : outCost center₀ (gLeft (indices 0).val) (gLeft center₀.val) (gLeft
      (center₀.val + 1)) ≤
      outCost center₀ (!(gLeft (indices 0).val)) (gLeft center₀.val) (gLeft (center₀.val +
          1)) := by
    simpa only [center₀, hStartL, Nat.add_assoc] using prepared_scan_initial_cost_minimum
        outRun.tables hScanL
  have hOppositeStrict : outCost center₉ (gRight (indices 9).val) (gRight center₉.val)
      (gRight (center₉.val + 1)) <
      outCost center₉ (!(gRight (indices 9).val)) (gRight center₉.val) (gRight
          (center₉.val + 1)) := by
    simpa only [center₉, Nat.add_sub_cancel] using lt_of_le_of_lt hRightCenterRow.1
        hRightCenterRow.2
  have hInitialAnchorOwn
      (hInitialWeak : outCost center₀ (gLeft (indices 0).val) (gLeft center₀.val)
          (gLeft (center₀.val + 1)) ≤
        outCost center₀ (!(gLeft (indices 0).val)) (gLeft center₀.val) (gLeft (center₀.val
            + 1)))
      (hOppositeStrict : outCost center₉ (gRight (indices 9).val) (gRight center₉.val)
          (gRight (center₉.val + 1)) <
        outCost center₉ (!(gRight (indices 9).val)) (gRight center₉.val) (gRight
            (center₉.val + 1)))
      (hCenterHigh : ((n / 2 : ℕ) : ℚ) + 46 <
        outCost center₀ (gLeft (center₀.val - 1)) (gLeft center₀.val) (!(gLeft
            (center₀.val + 1))))
      (hOppositeCenterHigh : ((n / 2 : ℕ) : ℚ) + 46 <
        outCost center₉ (!(gRight (center₉.val - 1))) (gRight center₉.val) (gRight
            (center₉.val + 1)))
      (hNextHigh : ((n / 2 : ℕ) : ℚ) + 46 < outCost (indices 1)
        (gLeft ((indices 1).val - 1)) (gLeft (indices 1).val) (!(gLeft ((indices 1).val +
            1))))
      (hOppositeAnchorHigh : ((n / 2 : ℕ) : ℚ) + 46 < outCost (indices 9)
        (!(gRight ((indices 9).val - 1))) (gRight (indices 9).val) (gRight ((indices
            9).val + 1))) :
      gLeft (indices 0).val = gLeft (indices 1).val := by
    have hCenterOwn := high_integral_rows_own_eq_of_matching_tables
      outRun.tables ((Nat.le_add_right 30 461).trans hbound) center₀ center₉ _ _ _ _ _ _
          hCenterRows hCenterHigh hOppositeCenterHigh
    have hNextOwn := high_integral_rows_own_eq_of_matching_tables
      outRun.tables ((Nat.le_add_right 30 461).trans hbound) (indices 1) (indices 9) _ _ _
          _ _ _
      (hMiddleRows 8 (Nat.le_add_right 8 2)) hNextHigh hOppositeAnchorHigh
    have hWeak := rational_rectangle_weak_row_minimum_at_all_columns
      (fun l q => outCost center₀ l (gLeft center₀.val) q)
      (outRun.tables.rectangle center₀ (gLeft center₀.val))
      (gLeft (indices 0).val) (gLeft (center₀.val + 1)) hInitialWeak (gRight (center₉.val
          + 1))
    have hStrict : outCost center₀ (gRight (indices 9).val) (gLeft center₀.val)
          (gRight (center₉.val + 1)) <
        outCost center₀ (!(gRight (indices 9).val)) (gLeft center₀.val) (gRight
            (center₉.val + 1)) := by
      simpa only [hCenterOwn, hCenterRows] using hOppositeStrict
    have hLeftBit : gLeft (indices 0).val = gRight (indices 9).val := by
      by_contra hne
      have hopposite : gLeft (indices 0).val = !(gRight (indices 9).val) := by
        cases h₀ : gLeft (indices 0).val <;> cases h₁ : gRight (indices 9).val
        · exact False.elim (hne (h₀.trans h₁.symm))
        · rfl
        · rfl
        · exact False.elim (hne (h₀.trans h₁.symm))
      rw [hopposite, Bool.not_not] at hWeak
      exact (not_lt_of_ge hWeak) hStrict
    exact hLeftBit.trans hNextOwn.symm
  have hAnchorOwn := hInitialAnchorOwn hInitialWeak hOppositeStrict
    ((hThreshold _).trans_lt hLeftCenterRow.2) ((hThreshold _).trans_lt hRightCenterRow.2)
    ((hThreshold _).trans_lt hLeftNextRow.2) ((hThreshold _).trans_lt hRightMarkerRow.2)
  have hOwnPeriodic : gLeft (indices 0).val = gLeft ((indices 0).val + labelPeriod) := by
    simpa only [hIndex₁, Nat.one_mul] using hAnchorOwn
  have hLocalRows (q : ℕ) (hqlo : (indices 0).val + 1 ≤ q)
      (hqhi : q ≤ (indices 0).val + labelPeriod + 1) : ∀ l own right,
      outCost ⟨q, by omega⟩ l own right = outCost ⟨q + labelPeriod, by omega⟩ l own
          right := by
    exact hRows _ _ rfl hqlo (by change q + 1 ≤ (indices 11).val; omega)
  by_cases hLongPeriod : 2 ≤ labelPeriod
  · exact rank_certification_scan_false_of_periodic_rows_of_initial_own_eq
      outRun.signed outRun.tables ((Nat.le_add_right 30 461).trans hbound)
      hScanL (indices 0).val labelPeriod hLongPeriod
      (by omega) (by omega) hOwnPeriodic hLocalRows
  · have hPeriodOne : labelPeriod = 1 := by omega
    apply rank_certification_scan_false_of_period_one_rows_of_initial_own_eq
      outRun.signed outRun.tables ((Nat.le_add_right 30 461).trans hbound)
      hScanL (indices 0).val (by omega) (by omega)
    · simpa only [hPeriodOne] using hOwnPeriodic
    · intro q hlo hhi l own right
      simpa only [hPeriodOne] using hLocalRows q hlo (by omega) l own right

section

variable
    (m : ℕ) (n : ℕ) (hbound : 491 ≤ n) (r : ℕ) (L : FreeGroup (Fin m)) (R : FreeGroup (Fin m))
    (W : FreeGroup (Fin m)) (p : FreeGroup (Fin m)) (q : FreeGroup (Fin m))
    (a : FreeGroup (Fin m)) (N : ℕ) (uᵢ : List (Fin m × Bool)) (c : FreeGroup (Fin m))
    (Ns : ℕ)
    (srcOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin
      m × Bool))
    (srcSigned : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (srcChoice : ℕ → Bool) (No : ℕ) (outLengths : Fin No → ℕ)
    (outCores : Fin No → List (Fin m × Bool))
    (outCoreRoots : Fin No → FreeGroup (Fin m)) (outWords : Finset (Fin No) → FreeGroup (Fin m))
    (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin
      m × Bool))
    (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideCores : Fin No → Bool → List (Fin m × Bool))
    (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m))
    (outCost : Fin No → Bool → Bool → Bool → ℚ)
    (outInteracts : Fin No → Fin No → Prop) (outAllowedLeft : Fin No → Bool → Prop)
    (outAllowedRight : Fin No → Bool → Prop)
    (outMinimum : Fin No → Bool → Bool × Bool) (outCorners : Fin No → Bool → Finset (Fin No))
    (outChoice : ℕ → Bool)
    (outRun : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores outCoreRoots
      outWords outOcc outRoots outLeft outRight
      outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight
      outSideCores outSideCoreRoots outCost
      outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice)
    (Kc : ℕ) (oldIndex : Fin Kc → Fin Ns) (newIndex : Fin Kc → Fin No)
    (X₀ : List (Fin m × Bool))
    (Y₀ : List (Fin m × Bool)) (indices : Fin 13 → Fin No) (labelPeriod : ℕ)
    (hRows : ∀ (i j : Fin No),
      (↑j : ℕ) = (↑i : ℕ) + labelPeriod →
        (↑(indices 0) : ℕ) + 1 ≤ (↑i : ℕ) →
          (↑i : ℕ) + 1 ≤ (↑(indices 11) : ℕ) → ∀ (l own right : Bool), outCost i l own right =
      outCost j l own right)
    (first : Fin Ns) (last : Fin Ns) (P : FreeGroup (Fin m)) (Qlast : FreeGroup (Fin m))
    (hOutputDataInv : have inverseOcc := fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev
      x.2.1, FreeGroup.invRev x.1);
    have inverseRoot := fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u;
    have mirror := fun T => Finset.image Fin.rev T;
    RankWinnerComparisonDataHypotheses m n (r + 1) No W⁻¹ (fun j => outLengths j.rev)
      (fun j => FreeGroup.invRev (outCores j.rev)) (fun j => inverseRoot (outCores j.rev)
      (outCoreRoots j.rev))
      (fun T => (outWords (mirror T))⁻¹) (fun T j => inverseOcc (outOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outOcc (mirror T) j.rev).2.1 (outRoots (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outRight (mirror T) j.rev)) (fun T j => FreeGroup.invRev
      (outLeft (mirror T) j.rev))
      (fun T j => inverseOcc (outSideOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outSideOcc (mirror T) j.rev).2.1 (outSideRoots (mirror T)
      j.rev))
      (fun T j => inverseOcc (outSigned (mirror T) j.rev))
      (fun T j => inverseRoot (outSigned (mirror T) j.rev).2.1 (outSignedRoots (mirror T)
      j.rev))
      (fun T j => FreeGroup.invRev (outSignedRight (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outSignedLeft (mirror T) j.rev)) (fun j b =>
      FreeGroup.invRev (outSideCores j.rev b))
      (fun j b => inverseRoot (outSideCores j.rev b) (outSideCoreRoots j.rev b)) (fun j l own
      q => outCost j.rev q own l)
      (fun i j => outInteracts i.rev j.rev) (fun j own => outAllowedRight j.rev own) (fun j
      own => outAllowedLeft j.rev own)
      (fun j own => ((outMinimum j.rev own).2, (outMinimum j.rev own).1)) fun j own =>
      Finset.image Fin.rev (outCorners j.rev own))
    (anchorLeft : Fin Kc) (anchorRight : Fin Kc) (leftCorrection : FreeGroup (Fin m))
    (rightCorrection : FreeGroup (Fin m))
    (bad : Finset (Fin Ns)) (leftCut : ℕ)

include m n hbound r L R W p q a N uᵢ c Ns srcOcc srcSigned srcChoice No outLengths outCores
    outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned
    outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost
    outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun Kc
    oldIndex newIndex X₀ Y₀ indices labelPeriod hRows first last P Qlast hOutputDataInv
    anchorLeft anchorRight leftCorrection rightCorrection bad leftCut in
private theorem compare_the_two_scan_periods :
    let newIndexInv : Fin Kc → Fin No := fun k => (newIndex k.rev).rev
    ∀ (_ : ℕ),
    ∀ (labelPeriodInv : ℕ),
    ∀ (_ : 0 < labelPeriodInv),
    ∀ (_ : labelPeriodInv = labelPeriod),
    ∀ (_ : ∀ (k : ℕ) (hk : k ≤ 10) (l own right : Bool), outCost (indices 1) l own right =
      outCost (indices ⟨k + 1, (by omega)⟩) l own right),
    ∀ (_ : ∃ j, newIndex j = indices 0),
    ∀ (_ : ∃ j, newIndex j = indices 12),
    ∀ (ownL : Bool),
    ∀ (haL : (↑(newIndex anchorLeft) : ℕ) + 1 < No),
    ∀ (tL : ℕ),
    ∀ (gLeft : ℕ → Bool),
    ∀ (maskL : Finset (Fin No)),
    ∀ (wordL : FreeGroup (Fin m)),
    ∀ (_ : RankCertificationScanWordHypotheses m n (r + 1) No outLengths outWords outSigned
      outSignedRoots
      (↑(newIndex anchorLeft) : ℕ) tL haL ownL
      (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31 else 0)
      gLeft maskL wordL),
    ∀ (_ : (↑(newIndex anchorLeft) : ℕ) ≤ (↑(indices 0) : ℕ)),
    ∀ (ownR : Bool),
    ∀ (haR : (↑(newIndexInv anchorRight.rev) : ℕ) + 1 < No),
    ∀ (tR : ℕ),
    ∀ (gInv : ℕ → Bool),
    ∀ (maskR : Finset (Fin No)),
    ∀ (wordR : FreeGroup (Fin m)),
    ∀ (_ : RankCertificationScanWordHypotheses m n (r + 1) No (fun j => outLengths j.rev)
      (fun T => (outWords ((fun T => Finset.image Fin.rev T) T))⁻¹)
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (outSigned ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (outSigned ((fun T =>
      Finset.image Fin.rev T) T) j.rev).2.1
          (outSignedRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (↑(newIndexInv anchorRight.rev) : ℕ) tR haR ownR
      (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31 else 0)
      gInv maskR wordR),
    ∀ (_ : (↑(indices 0) : ℕ) = (↑(newIndex anchorLeft) : ℕ)),
    ∀ (_ : (↑(indices 3) : ℕ) < (↑(newIndex anchorLeft) : ℕ) + tL),
    ∀ (_ : (↑(indices 12).rev : ℕ) = (↑(newIndexInv anchorRight.rev) : ℕ)),
    ∀ (_ : (↑(indices 9).rev : ℕ) < (↑(newIndexInv anchorRight.rev) : ℕ) + tR),
    ∀ (_ : (↑(newIndex anchorLeft) : ℕ) + tL < No),
    ∀ (_ : (↑(indices 1) : ℕ) = (↑(indices 0) : ℕ) + 1 * labelPeriod),
    ∀ (_ : (↑(indices 3) : ℕ) = (↑(indices 0) : ℕ) + 3 * labelPeriod),
    ∀ (_ : (↑(indices 9) : ℕ) = (↑(indices 0) : ℕ) + 9 * labelPeriod),
    ∀ (_ : (↑(indices 11) : ℕ) = (↑(indices 0) : ℕ) + 11 * labelPeriod),
    ∀ (_ : (↑(indices 12) : ℕ) = (↑(indices 0) : ℕ) + 12 * labelPeriod),
    let center₀ : Fin No := ⟨(↑(indices 0) : ℕ) + 1, (by omega)⟩
    ∀ (_ : (↑(newIndex anchorLeft) : ℕ) < (↑center₀ : ℕ) ∧ (↑center₀ : ℕ) < (↑(newIndex
      anchorLeft) : ℕ) + tL),
    ∀ (_ : (↑(newIndex anchorLeft) : ℕ) < (↑(indices 1) : ℕ) ∧ (↑(indices 1) : ℕ) <
      (↑(newIndex anchorLeft) : ℕ) + tL),
    False := by
  classical
  intro newIndexInv rightCutInv labelPeriodInv hLabelPeriodInv hSameLabelPeriod hMiddleRows
    hFirstMapped hLastMapped ownL haL tL gLeft maskL wordL hScanL hOriginL ownR haR tR gInv
    maskR wordR hScanR hStartL hProperL₃ hStartR hProperR₃ hEndBoundL hIndex₁ hIndex₃ hIndex₉
    hIndex₁₁ hIndex₁₂ center₀ hProperCenterL hProperNextL
  let center₉ : Fin No := ⟨(↑(indices 9) : ℕ) + 1, (by omega)⟩
  let gRight : ℕ → Bool := fun k => gInv (No - (k + 1))
  have hProperCenterR : (newIndexInv anchorRight.rev).val < center₉.rev.val ∧
      center₉.rev.val < (newIndexInv anchorRight.rev).val + tR := by
    change (newIndexInv anchorRight.rev).val < No - (center₉.val + 1) ∧
      No - (center₉.val + 1) < (newIndexInv anchorRight.rev).val + tR
    change No - ((indices 12).val + 1) = (newIndexInv anchorRight.rev).val at hStartR
    change No - ((indices 9).val + 1) < (newIndexInv anchorRight.rev).val + tR at hProperR₃
    have := (indices 12).isLt
    dsimp only [center₉]
    omega
  have hProperMarkerR : (newIndexInv anchorRight.rev).val < (indices 9).rev.val ∧
      (indices 9).rev.val < (newIndexInv anchorRight.rev).val + tR := by
    change (newIndexInv anchorRight.rev).val < No - ((indices 9).val + 1) ∧
      No - ((indices 9).val + 1) < (newIndexInv anchorRight.rev).val + tR
    change No - ((indices 12).val + 1) = (newIndexInv anchorRight.rev).val at hStartR
    change No - ((indices 9).val + 1) < (newIndexInv anchorRight.rev).val + tR at hProperR₃
    have := (indices 12).isLt
    omega
  have hThreshold (q : ℕ) : ((n / 2 : ℕ) : ℚ) + 46 ≤
      ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0 :=
    scan_threshold_ge_forty_six n (rankCertificationSequence q)
  have hLeftCenterRow := prepared_scan_cost_crossing outRun.tables hScanL center₀
      hProperCenterL.1 hProperCenterL.2
  have hLeftNextRow := prepared_scan_cost_crossing outRun.tables hScanL (indices 1)
      hProperNextL.1 hProperNextL.2
  have hRightRows (j : Fin No) (hjPos : 0 < j.val) (hjNext : j.val + 1 < No)
      (hlo : (newIndexInv anchorRight.rev).val < j.rev.val)
      (hhi : j.rev.val < (newIndexInv anchorRight.rev).val + tR) :
      outCost j (gRight (j.val - 1)) (gRight j.val) (gRight (j.val + 1)) ≤
        (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence (j.rev.val - (newIndexInv
            anchorRight.rev).val) then 31 else 0) ∧
      (((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence (j.rev.val - (newIndexInv
          anchorRight.rev).val) then 31 else 0) <
        outCost j (!(gRight (j.val - 1))) (gRight j.val) (gRight (j.val + 1)) := by
    have hRows := prepared_scan_cost_crossing hOutputDataInv.tables hScanR j.rev hlo hhi
    have hOwn : gInv j.rev.val = gRight j.val := rfl
    have hPrevious : gInv (j.rev.val - 1) = gRight (j.val + 1) := by
      dsimp only [gRight]
      congr 1
    have hNext : gInv (j.rev.val + 1) = gRight (j.val - 1) := by
      dsimp only [gRight]
      congr 1
      change No - (j.val + 1) + 1 = No - (j.val - 1 + 1)
      omega
    simpa only [Fin.rev_rev, hOwn, hPrevious, hNext] using hRows
  have hRightCenterRow := hRightRows center₉ (by dsimp only [center₉]; omega)
    (by have := (indices 12).isLt; dsimp only [center₉]; omega) hProperCenterR.1
        hProperCenterR.2
  have hRightMarkerRow := hRightRows (indices 9) (by omega)
    (by have := (indices 12).isLt; omega) hProperMarkerR.1 hProperMarkerR.2
  have hCenterIter (k : ℕ) (hk : k ≤ 9) : ∀ l own right,
      outCost center₀ l own right =
        outCost ⟨center₀.val + k * labelPeriod, by
          have hMul := Nat.mul_le_mul_right labelPeriod hk
          have := (indices 12).isLt
          dsimp only [center₀]
          omega⟩ l own
            right := by
    induction k with
    | zero => intro l own right; simp only [Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      intro l own right
      have hPrevious := ih (by omega) l own right
      let source : Fin No := ⟨center₀.val + k * labelPeriod,
          by
            have hMul := Nat.mul_le_mul_right labelPeriod (show k ≤ 9 by omega)
            have := (indices 12).isLt
            dsimp only [center₀]
            omega⟩
      let target : Fin No := ⟨center₀.val + (k + 1) * labelPeriod,
          by
            have hMul := Nat.mul_le_mul_right labelPeriod hk
            have := (indices 12).isLt
            dsimp only [center₀]
            omega⟩
      have hMul := Nat.mul_le_mul_right labelPeriod (show k ≤ 8 by omega)
      have hStep : target.val = source.val + labelPeriod := by
        dsimp only [source, target]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hLow : (indices 0).val + 1 ≤ source.val := by dsimp only [source, center₀]; omega
      have hHigh : source.val + 1 ≤ (indices 11).val := by
        dsimp only [source, center₀]
        omega
      exact hPrevious.trans (hRows source target hStep hLow hHigh l own right)
  have hCenterRows : ∀ l own right, outCost center₀ l own right = outCost center₉ l own
      right := by
    intro l own right
    have h := hCenterIter 9 (by omega) l own right
    have hFin : (⟨center₀.val + 9 * labelPeriod, by
      have := (indices 12).isLt
      dsimp only [center₀]
      omega⟩ : Fin No) = center₉ := by
      apply Fin.ext
      dsimp only [center₀, center₉]
      omega
    simpa only [hFin] using h
  exact exclude_a_single_label_period m n hbound r L R W p q a N uᵢ c
    Ns srcOcc srcSigned srcChoice No outLengths
    outCores outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc
    outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight outSideCores
    outSideCoreRoots outCost outInteracts outAllowedLeft outAllowedRight outMinimum
    outCorners outChoice outRun Kc oldIndex newIndex X₀ Y₀ indices labelPeriod hRows
    first last P Qlast anchorLeft anchorRight leftCorrection rightCorrection bad
    leftCut rightCutInv labelPeriodInv hLabelPeriodInv hSameLabelPeriod hMiddleRows
    hFirstMapped hLastMapped ownL haL tL gLeft maskL wordL hScanL hOriginL tR gInv
    hStartL hProperL₃ hEndBoundL hIndex₁ hIndex₃ hIndex₉ hIndex₁₁ hIndex₁₂
    hProperNextL hThreshold hLeftCenterRow hLeftNextRow hRightCenterRow
    hRightMarkerRow hCenterRows

end

private abbrev statement_count_the_common_labels_result
    (m : ℕ)
    (n : ℕ)
    (r : ℕ)
    (W : FreeGroup (Fin m))
    (_ : FreeGroup (Fin
    m))
    (a : FreeGroup (Fin m))
    (N : ℕ)
    (uᵢ : List (Fin m × Bool))
    (c : FreeGroup (Fin m))
    (No : ℕ)
    (outLengths : Fin No → ℕ)
    (outWords : Finset (Fin No) → FreeGroup (Fin m))
    (outOcc : Finset (Fin
    No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSigned : Finset (Fin No) →
    Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outCost : Fin No → Bool → Bool → Bool → ℚ)
    (Kc : ℕ)
    (newIndex : Fin Kc → Fin No)
    (powerPrefix : List (Fin m × Bool))
    (powerSuffix : List (Fin m × Bool))
    (indices : Fin 13 → Fin No)
    (labelPeriod : ℕ)
    (anchorRight : Fin Kc)
    (leftCut : ℕ)
    (inverseOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (inverseRoot : List (Fin m × Bool) → FreeGroup (Fin m) → FreeGroup (Fin m))
    (newIndexInv : Fin Kc → Fin No)
    (rightCutInv : ℕ)
    : Prop :=
    ∀ (_ : rightCutInv ≤ (↑(indices 12).rev : ℕ) ∨
      ∃ own',
        ∃ (ha' : (↑(newIndexInv anchorRight.rev) : ℕ) + 1 < No),
          ∃ t' g' mask' word',
            RankCertificationScanWordHypotheses m n (r + 1) No (fun j => outLengths j.rev)
                (fun T => (outWords ((fun T => Finset.image Fin.rev T) T))⁻¹)
                (fun T j =>
                  (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev
      x.1))
                    (outSigned ((fun T => Finset.image Fin.rev T) T) j.rev))
                (fun T j =>
                  (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
                    (outSigned ((fun T => Finset.image Fin.rev T) T) j.rev).2.1
                    (outSignedRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
                (↑(newIndexInv anchorRight.rev) : ℕ) t' ha' own'
                (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31
      else 0) g' mask' word' ∧
              (↑(newIndexInv anchorRight.rev) : ℕ) ≤ (↑(indices 12).rev : ℕ) ∧
                rightCutInv ≤ (↑(newIndexInv anchorRight.rev) : ℕ) + t'),
    let remainingPower : List (Fin m × Bool) := (List.replicate (N - 15) a.toWord).flatten ++
      powerSuffix
    let indicesInv : Fin 13 → Fin No := fun q => (indices q.rev).rev
    ∀ (_ : W⁻¹.toWord = FreeGroup.invRev remainingPower ++ (List.replicate 15
      a⁻¹.toWord).flatten ++ FreeGroup.invRev powerPrefix),
    let cInv : FreeGroup (Fin m) := (FreeGroup.mk uᵢ)⁻¹ * c⁻¹ * FreeGroup.mk uᵢ
    ∀ (_ : ∀ (q : Fin 13),
      (inverseOcc (outOcc ∅ (indicesInv q).rev)).1.length =
        (inverseOcc (outOcc ∅ (indicesInv 0).rev)).1.length + (↑q : ℕ) * a⁻¹.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (inverseOcc (outOcc ∅ (indicesInv q).rev)).2.1 = FreeGroup.invRev
      uᵢ),
    ∀ (_ : ∀ (q : Fin 13), inverseRoot (outOcc ∅ (indicesInv q).rev).2.1 (outRoots ∅
      (indicesInv q).rev) = cInv),
    ∀ (_ : (FreeGroup.invRev remainingPower).length < (inverseOcc (outOcc ∅ (indicesInv
      0).rev)).1.length),
    ∀ (_ : (inverseOcc (outOcc ∅ (indicesInv 0).rev)).1.length ≤ (FreeGroup.invRev
      remainingPower).length + 3 * a⁻¹.toWord.length),
    ∀ (_ : (inverseOcc (outOcc ∅ (indicesInv 12).rev)).1.length + (FreeGroup.invRev uᵢ).length
      <
      (FreeGroup.invRev remainingPower).length + 15 * a⁻¹.toWord.length),
    ∀ (_ : (FreeGroup.invRev uᵢ).length < a⁻¹.toWord.length + cInv.toWord.length),
    ∀ (labelPeriodInv : ℕ),
    ∀ (_ : 0 < labelPeriodInv),
    ∀ (_ : ∀ (q : Fin 13), (↑(indicesInv q) : ℕ) = (↑(indicesInv 0) : ℕ) + (↑q : ℕ) *
      labelPeriodInv),
    ∀ (_ : ∀ (i : Fin No),
      indicesInv 0 ≤ i →
        i ≤ indicesInv 11 →
          ∃ j : Fin No,
            (↑j : ℕ) = (↑i : ℕ) + labelPeriodInv ∧
              ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev
      x.1))
                        (outOcc ((fun T => Finset.image Fin.rev T) ∅) j.rev)).2.1 =
                  ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev
      x.1))
                        (outOcc ((fun T => Finset.image Fin.rev T) ∅) i.rev)).2.1 ∧
                (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
                      (outOcc ((fun T => Finset.image Fin.rev T) ∅) j.rev).2.1
                      (outRoots ((fun T => Finset.image Fin.rev T) ∅) j.rev) =
                    (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
                      (outOcc ((fun T => Finset.image Fin.rev T) ∅) i.rev).2.1
                      (outRoots ((fun T => Finset.image Fin.rev T) ∅) i.rev) ∧
                  outLengths j.rev = outLengths i.rev ∧
                    ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1))
                            (outOcc ((fun T => Finset.image Fin.rev T) ∅) j.rev)).1.length =
                      ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1))
                              (outOcc ((fun T => Finset.image Fin.rev T) ∅) i.rev)).1.length +
                        a⁻¹.toWord.length),
    ∀ (_ : labelPeriodInv = labelPeriod),
    let rightCut : ℕ := No - (rightCutInv + 1)
    let central : Finset (Fin Kc) := {k | leftCut ≤ (↑(newIndex k) : ℕ) ∧ (↑(newIndex k) : ℕ)
      ≤ rightCut}
    let leftArray : Finset (Fin 13) := {q | (↑(indices q) : ℕ) < leftCut}
    let rightArrayInv : Finset (Fin 13) := {q | (↑(indicesInv q) : ℕ) < rightCutInv}
    let rightArray : Finset (Fin 13) := {q | rightCut < (↑(indices q) : ℕ)}
    ∀ (_ : StrictMono indicesInv),
    ∀ (_ : leftArray.card ≤ 4 ∧
      ∀ q ∈ leftArray, (q = 0 ∧ ∃ k, newIndex k = indices q) ∨ ∀ (l right : Bool), 78 ≤
      outCost (indices q) l false right),
    ∀ (_ : rightArrayInv.card ≤ 4 ∧
      ∀ q ∈ rightArrayInv,
        (q = 0 ∧ ∃ k, newIndex k = indices q.rev) ∨ ∀ (l right : Bool), 78 ≤ outCost (indices
      q.rev) right false l),
    ∀ (_ : rightArray.card ≤ rightArrayInv.card),
    ∀ (_ : rightArray.card ≤ 4 ∧
      ∀ q ∈ rightArray, (q = 12 ∧ ∃ k, newIndex k = indices q) ∨ ∀ (l right : Bool), 78 ≤
      outCost (indices q) l false right),
    ∀ (_ : ∀ (k : ℕ) (hk : k ≤ 10) (l own right : Bool), outCost (indices 1) l own right =
      outCost (indices ⟨k + 1, (by omega)⟩) l own right),
    let commonLabels : Finset ℕ := Finset.image (fun k => (↑(newIndex k) : ℕ)) central
    ∀ (_ : commonLabels.card ≤ 5),
    ∀ (_ : ∀ (k : ℕ) (hk : k < 11), ∃ j, newIndex j = indices ⟨k + 1, (by omega)⟩),
    False

private abbrev statement_count_the_common_labels : Prop :=
  ∀ (m : ℕ) (n : ℕ) (_ : 2 ≤ m) (_ : Odd n) (_ : 491 ≤ n) (r : ℕ) (_ : 1 ≤ r) (triangles : ℕ →
    FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup
    (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) (_ : FreeGroup (Fin m))
    (_ : FreeGroup (Fin m)) (W : FreeGroup (Fin m)) (p : FreeGroup (Fin m)) (q : FreeGroup (Fin
    m)) (a : FreeGroup (Fin m)) (_ : a ^ n ∉ ⋃ i, ⋃ (_ : i ≤ r + 1), relators n i) (N : ℕ) (_ :
    15 ≤ N) (uᵢ : List (Fin m × Bool)) (c : FreeGroup (Fin m)) (_ : ∀ i ≤ r + 1 - 1,
    RankCoreHypotheses m n i triangles) (Ns : ℕ) (_ : Finset (Fin Ns) → Fin Ns → List (Fin m ×
    Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (_ : Finset (Fin Ns) → Fin Ns → List (Fin
    m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcChoice : ℕ → Bool) (No : ℕ)
    (outLengths : Fin No → ℕ) (outCores : Fin No → List (Fin m × Bool)) (outCoreRoots : Fin No →
    FreeGroup (Fin m)) (outWords : Finset (Fin No) → FreeGroup (Fin m)) (outOcc : Finset (Fin
    No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (outRoots :
    Finset (Fin No) → Fin No → FreeGroup (Fin m)) (outLeft : Finset (Fin No) → Fin No → List
    (Fin m × Bool)) (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool)) (outSideOcc :
    Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)) (outSigned : Finset (Fin No) →
    Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (outSignedRoots :
    Finset (Fin No) → Fin No → FreeGroup (Fin m)) (outSignedLeft : Finset (Fin No) → Fin No →
    List (Fin m × Bool)) (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideCores : Fin No → Bool → List (Fin m × Bool)) (outSideCoreRoots : Fin No → Bool →
    FreeGroup (Fin m)) (outCost : Fin No → Bool → Bool → Bool → ℚ) (outInteracts : Fin No → Fin
    No → Prop) (outAllowedLeft : Fin No → Bool → Prop) (outAllowedRight : Fin No → Bool → Prop)
    (outMinimum : Fin No → Bool → Bool × Bool) (outCorners : Fin No → Bool → Finset (Fin No))
    (outChoice : ℕ → Bool) (_ : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores
    outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned
    outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost
    outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice) (Kc : ℕ) (_ :
    Fin Kc → Fin Ns) (newIndex : Fin Kc → Fin No) (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndex
    k ≠ i) → ∃ l q, outCost i l false q < 78) (X₀ : List (Fin m × Bool)) (Y₀ : List (Fin m ×
    Bool)),
    let powerPrefix : List (Fin m × Bool) := p.toWord ++ X₀
    let powerSuffix : List (Fin m × Bool) := Y₀ ++ q.toWord
    ∀ (_ : W.toWord = powerPrefix ++ (List.replicate N a.toWord).flatten ++ powerSuffix),
    ∀ (_ : 0 < a.toWord.length),
    ∀ (_ : uᵢ.length < a.toWord.length + c.toWord.length),
    ∀ (indices : Fin 13 → Fin No),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).1.length = (outOcc ∅ (indices 0)).1.length +
      (↑q : ℕ) * a.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).2.1 = uᵢ),
    ∀ (_ : ∀ (q : Fin 13), outRoots ∅ (indices q) = c),
    ∀ (_ : powerPrefix.length < (outOcc ∅ (indices 0)).1.length),
    ∀ (_ : (outOcc ∅ (indices 0)).1.length ≤ powerPrefix.length + a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + N *
      a.toWord.length),
    ∀ (labelPeriod : ℕ),
    ∀ (_ : 0 < labelPeriod),
    ∀ (_ : ∀ (q : Fin 13), (↑(indices q) : ℕ) = (↑(indices 0) : ℕ) + (↑q : ℕ) * labelPeriod),
    ∀ (_ : ∀ (i : Fin No),
      indices 0 ≤ i →
        i ≤ indices 11 →
          ∃ j : Fin No,
            (↑j : ℕ) = (↑i : ℕ) + labelPeriod ∧
              (outOcc ∅ j).2.1 = (outOcc ∅ i).2.1 ∧
                outRoots ∅ j = outRoots ∅ i ∧
                  outLengths j = outLengths i ∧ (outOcc ∅ j).1.length = (outOcc ∅ i).1.length
      + a.toWord.length),
    ∀ (_ : ∀ (i j : Fin No),
      (↑j : ℕ) = (↑i : ℕ) + labelPeriod →
        (↑(indices 0) : ℕ) + 1 ≤ (↑i : ℕ) →
          (↑i : ℕ) + 1 ≤ (↑(indices 11) : ℕ) → ∀ (l own right : Bool), outCost i l own right =
      outCost j l own right),
    ∀ (_ : StrictMono indices),
    ∀ (first : Fin Ns),
    ∀ (last : Fin Ns),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : first ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : last ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : have inverseOcc := fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1);
    have inverseRoot := fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u;
    have mirror := fun T => Finset.image Fin.rev T;
    RankWinnerComparisonDataHypotheses m n (r + 1) No W⁻¹ (fun j => outLengths j.rev)
      (fun j => FreeGroup.invRev (outCores j.rev)) (fun j => inverseRoot (outCores j.rev)
      (outCoreRoots j.rev))
      (fun T => (outWords (mirror T))⁻¹) (fun T j => inverseOcc (outOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outOcc (mirror T) j.rev).2.1 (outRoots (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outRight (mirror T) j.rev)) (fun T j => FreeGroup.invRev
      (outLeft (mirror T) j.rev))
      (fun T j => inverseOcc (outSideOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outSideOcc (mirror T) j.rev).2.1 (outSideRoots (mirror T)
      j.rev))
      (fun T j => inverseOcc (outSigned (mirror T) j.rev))
      (fun T j => inverseRoot (outSigned (mirror T) j.rev).2.1 (outSignedRoots (mirror T)
      j.rev))
      (fun T j => FreeGroup.invRev (outSignedRight (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outSignedLeft (mirror T) j.rev)) (fun j b =>
      FreeGroup.invRev (outSideCores j.rev b))
      (fun j b => inverseRoot (outSideCores j.rev b) (outSideCoreRoots j.rev b)) (fun j l own
      q => outCost j.rev q own l)
      (fun i j => outInteracts i.rev j.rev) (fun j own => outAllowedRight j.rev own) (fun j
      own => outAllowedLeft j.rev own)
      (fun j own => ((outMinimum j.rev own).2, (outMinimum j.rev own).1)) fun j own =>
      Finset.image Fin.rev (outCorners j.rev own)),
    ∀ (anchorLeft : Fin Kc),
    ∀ (anchorRight : Fin Kc),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : Finset (Fin Ns)),
    ∀ (leftCut : ℕ),
    ∀ (_ : leftCut ≤ (↑(indices 0) : ℕ) ∨
      ∃ own',
        ∃ (ha' : (↑(newIndex anchorLeft) : ℕ) + 1 < No),
          ∃ t' g' mask' word',
            RankCertificationScanWordHypotheses m n (r + 1) No outLengths outWords outSigned
      outSignedRoots
                (↑(newIndex anchorLeft) : ℕ) t' ha' own'
                (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31
      else 0) g' mask' word' ∧
              (↑(newIndex anchorLeft) : ℕ) ≤ (↑(indices 0) : ℕ) ∧ leftCut ≤ (↑(newIndex
      anchorLeft) : ℕ) + t'),
    let inverseOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) := fun x =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseRoot : List (Fin m × Bool) → FreeGroup (Fin m) → FreeGroup (Fin m) := fun u a
      => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    let newIndexInv : Fin Kc → Fin No := fun k => (newIndex k.rev).rev
    ∀ (rightCutInv : ℕ),
    statement_count_the_common_labels_result m n r W q a N uᵢ c No outLengths outWords outOcc
      outRoots outSigned outSignedRoots outCost Kc newIndex powerPrefix powerSuffix indices
      labelPeriod anchorRight leftCut inverseOcc inverseRoot newIndexInv rightCutInv

private theorem count_the_common_labels : statement_count_the_common_labels := by
  unfold statement_count_the_common_labels
  intro m n hm hn hbound r _ triangles L R W p q a hnot N hN uᵢ c hcores Ns srcOcc srcSigned
    srcChoice No outLengths outCores outCoreRoots outWords outOcc outRoots outLeft outRight
    outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight outSideCores
    outSideCoreRoots outCost outInteracts outAllowedLeft outAllowedRight outMinimum outCorners
    outChoice outRun Kc oldIndex newIndex hNewMarginal X₀ Y₀
  classical
  intro powerPrefix powerSuffix hWholePower haPositive hSharp indices hPositions hBodies
    hRoots hFirstInside hFirstNear hLastInside labelPeriod hLabelPeriod hIndex hMove hRows
    hIndexOrder first last P Qlast hFirst hLast hOutputDataInv anchorLeft anchorRight
    leftCorrection rightCorrection bad leftCut hLeftOutcome inverseOcc inverseRoot newIndexInv
    rightCutInv hRightOutcomeInv remainingPower indicesInv hWordInv cInv hPositionsInv
    hBodiesInv hRootsInv hLeftInv hNearInv hRightInv hSharpInv labelPeriodInv hLabelPeriodInv
    hIndexInv hMoveInv hSameLabelPeriod rightCut central leftArray rightArrayInv rightArray
    hIndexOrderInv hLeftBounds hRightBoundsInv hRightSubCard hRightBounds hMiddleRows
    commonLabels hCommonLabelsCard hMiddleMap
  let middleArray := Finset.Ioo (0 : Fin 13) 12
  have hMiddleArrayCard : middleArray.card = 11 := by rw [Fin.card_Ioo]; rfl
  have hMiddleArrayMap (q : Fin 13) (hq : q ∈ middleArray) : ∃ j : Fin Kc, newIndex j =
      indices q := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hq
    have hqLow : 0 < q.val := hlo
    have hqHigh : q.val < 12 := hhi
    obtain ⟨j, hj⟩ := hMiddleMap (q.val - 1) (by omega)
    refine ⟨j, hj.trans ?_⟩
    congr 1
    apply Fin.ext
    change q.val - 1 + 1 = q.val
    omega
  have hTestCard (test : Finset (Fin 13))
      (hMaps : ∀ q ∈ test, ∃ j : Fin Kc, newIndex j = indices q) :
      test.card ≤ leftArray.card + 5 + rightArray.card := by
    let centralTest := test.filter (fun q => leftCut ≤ (indices q).val ∧ (indices q).val ≤
        rightCut)
    have hCentralTest : centralTest.card ≤ 5 := by
      apply le_trans ?_ hCommonLabelsCard
      apply Finset.card_le_card_of_injOn (fun q : Fin 13 => (indices q).val)
      · intro q hq
        obtain ⟨hqTest, hqCuts⟩ := Finset.mem_filter.mp hq
        obtain ⟨j, hj⟩ := hMaps q hqTest
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hj]; exact hqCuts⟩, congrArg Fin.val hj⟩
      · intro q _ q' _ hEq
        exact hIndexOrder.injective (Fin.ext hEq)
    have hCover : test ⊆ leftArray ∪ centralTest ∪ rightArray := by
      intro q hq
      by_cases hLeft : (indices q).val < leftCut
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hLeft⟩))
      by_cases hRight : rightCut < (indices q).val
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRight⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,
          by omega⟩))
    have hCard := Finset.card_le_card hCover
    have hUnion := Finset.card_union_le (leftArray ∪ centralTest) rightArray
    have hUnion' := Finset.card_union_le leftArray centralTest
    omega
  have hMiddleCount := hTestCard middleArray hMiddleArrayMap
  have hFirstMapped : ∃ j, newIndex j = indices 0 := by
    by_contra hnot
    obtain ⟨l, right, hSmall⟩ := hNewMarginal (indices 0) (fun j hj => hnot ⟨j, hj⟩)
    have hEmpty : leftArray = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hqLeft := (Finset.mem_filter.mp hq).2
      have hOrder := hIndexOrder.monotone (show (0 : Fin 13) ≤ q from Nat.zero_le _)
      have hFirstLeft : (0 : Fin 13) ∈ leftArray := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by omega⟩
      rcases hLeftBounds.2 0 hFirstLeft with ⟨_, hMap⟩ | hLong
      · exact hnot hMap
      · exact (not_lt_of_ge (hLong l right)) hSmall
    rw [hEmpty, Finset.card_empty] at hMiddleCount
    omega
  have hLastMapped : ∃ j, newIndex j = indices 12 := by
    by_contra hnot
    obtain ⟨l, right, hSmall⟩ := hNewMarginal (indices 12) (fun j hj => hnot ⟨j, hj⟩)
    have hEmpty : rightArray = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hqRight := (Finset.mem_filter.mp hq).2
      have hOrder := hIndexOrder.monotone (show q ≤ (12 : Fin 13) by
        change q.val ≤ 12
        have := q.isLt
        omega)
      have hLastRight : (12 : Fin 13) ∈ rightArray := Finset.mem_filter.mpr ⟨Finset.mem_univ
          _, by omega⟩
      rcases hRightBounds.2 12 hLastRight with ⟨_, hMap⟩ | hLong
      · exact hnot hMap
      · exact (not_lt_of_ge (hLong l right)) hSmall
    rw [hEmpty, Finset.card_empty] at hMiddleCount
    omega
  have hAllMaps (q : Fin 13) (_hq : q ∈ Finset.univ) : ∃ j : Fin Kc, newIndex j = indices
      q := by
    by_contra hnot
    by_cases hFirst : q = 0
    · exact hnot (hFirst.symm ▸ hFirstMapped)
    by_cases hLast : q = 12
    · exact hnot (hLast.symm ▸ hLastMapped)
    have hqLow : 0 < q.val := by
      have := q.isLt
      have h0 : q.val ≠ 0 := fun h => hFirst (Fin.ext h)
      omega
    have hqHigh : q.val < 12 := by
      have := q.isLt
      have h12 : q.val ≠ 12 := fun h => hLast (Fin.ext h)
      omega
    obtain ⟨j, hj⟩ := hMiddleArrayMap q (Finset.mem_Ioo.mpr ⟨hqLow, hqHigh⟩)
    exact hnot ⟨j, hj⟩
  have hTotal := hTestCard Finset.univ hAllMaps
  rw [Finset.card_univ, Fintype.card_fin] at hTotal
  have hLeftFour : leftArray.card = 4 := by have := hLeftBounds.1; have := hRightBounds.1; omega
  have hRightFour : rightArray.card = 4 := by
    have := hLeftBounds.1
    have := hRightBounds.1
    omega
  have hRightInvFour : rightArrayInv.card = 4 := by have := hRightBoundsInv.1; omega
  rcases hLeftOutcome with hNoLeft | ⟨ownL, haL, tL, gLeft, maskL, wordL, hScanL, hOriginL,
      hEndL⟩
  · have hEmpty : leftArray = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hOrder := hIndexOrder.monotone (show (0 : Fin 13) ≤ q from Nat.zero_le _)
      have hqLeft := (Finset.mem_filter.mp hq).2
      omega
    rw [hEmpty, Finset.card_empty] at hLeftFour
    omega
  · rcases hRightOutcomeInv with hNoRight | ⟨ownR, haR, tR, gInv, maskR, wordR, hScanR,
      hOriginR, hEndR⟩
    · have hEmpty : rightArrayInv = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        have hOrder := hIndexOrderInv.monotone (show (0 : Fin 13) ≤ q from Nat.zero_le _)
        have hqRight := (Finset.mem_filter.mp hq).2
        change rightCutInv ≤ (indicesInv 0).val at hNoRight
        omega
      rw [hEmpty, Finset.card_empty] at hRightInvFour
      omega
    · obtain ⟨_hCardL, _hNonL, hSaturationL⟩ := prepared_closed_scan_array_le_four
        hm hn hbound (by omega) hcores outRun.family outRun.original_upper outRun.signed
            outRun.tables hScanL
        a powerPrefix powerSuffix N hWholePower haPositive hN indices hPositions uᵢ hBodies c
            hRoots
        hFirstInside (by have h := hFirstNear; omega) hLastInside hSharp
        labelPeriod hLabelPeriod hIndex hMove hOriginL leftCut hEndL
      obtain ⟨_hCardR, _hNonR, hSaturationR⟩ := prepared_closed_scan_array_le_four
        hm hn hbound (by omega) hcores hOutputDataInv.family hOutputDataInv.original_upper
            hOutputDataInv.signed hOutputDataInv.tables hScanR
        a⁻¹ (FreeGroup.invRev remainingPower) (FreeGroup.invRev powerPrefix) 15 hWordInv
        (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using haPositive)
        (by omega) indicesInv hPositionsInv (FreeGroup.invRev uᵢ) hBodiesInv cInv hRootsInv
        hLeftInv hNearInv hRightInv hSharpInv labelPeriodInv hLabelPeriodInv hIndexInv hMoveInv
        hOriginR rightCutInv hEndR
      obtain ⟨hStartL, hProperL₃⟩ := hSaturationL hLeftFour
      obtain ⟨hStartR, hProperR₃⟩ := hSaturationR hRightInvFour
      change (indices 12).rev.val = (newIndexInv anchorRight.rev).val at hStartR
      change (indices 9).rev.val < (newIndexInv anchorRight.rev).val + tR at hProperR₃
      have hEndBoundL := hScanL.end_bound
      have hEndBoundR := hScanR.end_bound
      have hIndex₁ := hIndex (1 : Fin 13)
      have hIndex₃ := hIndex (3 : Fin 13)
      have hIndex₉ := hIndex (9 : Fin 13)
      have hIndex₁₁ := hIndex (11 : Fin 13)
      have hIndex₁₂ := hIndex (12 : Fin 13)
      change (indices 1).val = (indices 0).val + 1 * labelPeriod at hIndex₁
      change (indices 3).val = (indices 0).val + 3 * labelPeriod at hIndex₃
      change (indices 9).val = (indices 0).val + 9 * labelPeriod at hIndex₉
      change (indices 11).val = (indices 0).val + 11 * labelPeriod at hIndex₁₁
      change (indices 12).val = (indices 0).val + 12 * labelPeriod at hIndex₁₂
      let center₀ : Fin No := ⟨(indices 0).val + 1, by have := (indices 3).isLt; omega⟩
      let center₉ : Fin No := ⟨(indices 9).val + 1, by have := (indices 12).isLt; omega⟩
      let gRight : ℕ → Bool := fun k => gInv (No - (k + 1))
      have hProperCenterL : (newIndex anchorLeft).val < center₀.val ∧
          center₀.val < (newIndex anchorLeft).val + tL := by dsimp only [center₀]; omega
      have hProperNextL : (newIndex anchorLeft).val < (indices 1).val ∧
          (indices 1).val < (newIndex anchorLeft).val + tL := by omega
      exact compare_the_two_scan_periods m n hbound r L R W p q a N uᵢ c
        Ns srcOcc srcSigned srcChoice No outLengths
        outCores outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc
        outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight outSideCores
        outSideCoreRoots outCost outInteracts outAllowedLeft outAllowedRight outMinimum
        outCorners outChoice outRun Kc oldIndex newIndex X₀ Y₀ indices labelPeriod hRows
        first last P Qlast hOutputDataInv anchorLeft anchorRight leftCorrection
        rightCorrection bad leftCut rightCutInv labelPeriodInv hLabelPeriodInv
        hSameLabelPeriod hMiddleRows hFirstMapped hLastMapped ownL haL tL gLeft maskL
        wordL hScanL hOriginL ownR haR tR gInv maskR wordR hScanR hStartL hProperL₃
        hStartR hProperR₃ hEndBoundL hIndex₁ hIndex₃ hIndex₉ hIndex₁₁ hIndex₁₂
        hProperCenterL hProperNextL

private abbrev statement_combine_the_outer_bounds_result
    (m : ℕ)
    (n : ℕ)
    (r : ℕ)
    (W : FreeGroup (Fin m))
    (_ : FreeGroup (Fin
    m))
    (a : FreeGroup (Fin m))
    (N : ℕ)
    (uᵢ : List (Fin m × Bool))
    (c : FreeGroup (Fin m))
    (No : ℕ)
    (outLengths : Fin No → ℕ)
    (outWords : Finset (Fin No) → FreeGroup (Fin m))
    (outOcc : Finset (Fin
    No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSigned : Finset (Fin No) →
    Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outCost : Fin No → Bool → Bool → Bool → ℚ)
    (Kc : ℕ)
    (newIndex : Fin Kc → Fin No)
    (powerPrefix : List (Fin m × Bool))
    (powerSuffix : List (Fin m × Bool))
    (indices : Fin 13 → Fin No)
    (labelPeriod : ℕ)
    (anchorRight : Fin Kc)
    (leftCut : ℕ)
    : Prop :=
    let inverseOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) := fun x =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseRoot : List (Fin m × Bool) → FreeGroup (Fin m) → FreeGroup (Fin m) := fun u a
      => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    let newIndexInv : Fin Kc → Fin No := fun k => (newIndex k.rev).rev
    ∀ (rightCutInv : ℕ),
    ∀ (_ : rightCutInv ≤ (↑(indices 12).rev : ℕ) ∨
      ∃ own',
        ∃ (ha' : (↑(newIndexInv anchorRight.rev) : ℕ) + 1 < No),
          ∃ t' g' mask' word',
            RankCertificationScanWordHypotheses m n (r + 1) No (fun j => outLengths j.rev)
                (fun T => (outWords ((fun T => Finset.image Fin.rev T) T))⁻¹)
                (fun T j =>
                  (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev
      x.1))
                    (outSigned ((fun T => Finset.image Fin.rev T) T) j.rev))
                (fun T j =>
                  (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
                    (outSigned ((fun T => Finset.image Fin.rev T) T) j.rev).2.1
                    (outSignedRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
                (↑(newIndexInv anchorRight.rev) : ℕ) t' ha' own'
                (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31
      else 0) g' mask' word' ∧
              (↑(newIndexInv anchorRight.rev) : ℕ) ≤ (↑(indices 12).rev : ℕ) ∧
                rightCutInv ≤ (↑(newIndexInv anchorRight.rev) : ℕ) + t'),
    let remainingPower : List (Fin m × Bool) := (List.replicate (N - 15) a.toWord).flatten ++
      powerSuffix
    let indicesInv : Fin 13 → Fin No := fun q => (indices q.rev).rev
    ∀ (_ : W⁻¹.toWord = FreeGroup.invRev remainingPower ++ (List.replicate 15
      a⁻¹.toWord).flatten ++ FreeGroup.invRev powerPrefix),
    let cInv : FreeGroup (Fin m) := (FreeGroup.mk uᵢ)⁻¹ * c⁻¹ * FreeGroup.mk uᵢ
    ∀ (_ : ∀ (q : Fin 13),
      (inverseOcc (outOcc ∅ (indicesInv q).rev)).1.length =
        (inverseOcc (outOcc ∅ (indicesInv 0).rev)).1.length + (↑q : ℕ) * a⁻¹.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (inverseOcc (outOcc ∅ (indicesInv q).rev)).2.1 = FreeGroup.invRev
      uᵢ),
    ∀ (_ : ∀ (q : Fin 13), inverseRoot (outOcc ∅ (indicesInv q).rev).2.1 (outRoots ∅
      (indicesInv q).rev) = cInv),
    ∀ (_ : (FreeGroup.invRev remainingPower).length < (inverseOcc (outOcc ∅ (indicesInv
      0).rev)).1.length),
    ∀ (_ : (inverseOcc (outOcc ∅ (indicesInv 0).rev)).1.length ≤ (FreeGroup.invRev
      remainingPower).length + 3 * a⁻¹.toWord.length),
    ∀ (_ : (inverseOcc (outOcc ∅ (indicesInv 12).rev)).1.length + (FreeGroup.invRev uᵢ).length
      <
      (FreeGroup.invRev remainingPower).length + 15 * a⁻¹.toWord.length),
    ∀ (_ : (FreeGroup.invRev uᵢ).length < a⁻¹.toWord.length + cInv.toWord.length),
    ∀ (labelPeriodInv : ℕ),
    ∀ (_ : 0 < labelPeriodInv),
    ∀ (_ : ∀ (q : Fin 13), (↑(indicesInv q) : ℕ) = (↑(indicesInv 0) : ℕ) + (↑q : ℕ) *
      labelPeriodInv),
    ∀ (_ : ∀ (i : Fin No),
      indicesInv 0 ≤ i →
        i ≤ indicesInv 11 →
          ∃ j : Fin No,
            (↑j : ℕ) = (↑i : ℕ) + labelPeriodInv ∧
              ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev
      x.1))
                        (outOcc ((fun T => Finset.image Fin.rev T) ∅) j.rev)).2.1 =
                  ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev
      x.1))
                        (outOcc ((fun T => Finset.image Fin.rev T) ∅) i.rev)).2.1 ∧
                (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
                      (outOcc ((fun T => Finset.image Fin.rev T) ∅) j.rev).2.1
                      (outRoots ((fun T => Finset.image Fin.rev T) ∅) j.rev) =
                    (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
                      (outOcc ((fun T => Finset.image Fin.rev T) ∅) i.rev).2.1
                      (outRoots ((fun T => Finset.image Fin.rev T) ∅) i.rev) ∧
                  outLengths j.rev = outLengths i.rev ∧
                    ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1))
                            (outOcc ((fun T => Finset.image Fin.rev T) ∅) j.rev)).1.length =
                      ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1))
                              (outOcc ((fun T => Finset.image Fin.rev T) ∅) i.rev)).1.length +
                        a⁻¹.toWord.length),
    ∀ (_ : labelPeriodInv = labelPeriod),
    ∀ (_ : rightCutInv < No),
    let rightCut : ℕ := No - (rightCutInv + 1)
    ∀ (_ : rightCut = No - 1 ∨ ∃ k, (↑(newIndex k) : ℕ) = rightCut),
    let central : Finset (Fin Kc) := {k | leftCut ≤ (↑(newIndex k) : ℕ) ∧ (↑(newIndex k) : ℕ)
      ≤ rightCut}
    ∀ (_ : central.card ≤ 5),
    let leftArray : Finset (Fin 13) := {q | (↑(indices q) : ℕ) < leftCut}
    let rightArrayInv : Finset (Fin 13) := {q | (↑(indicesInv q) : ℕ) < rightCutInv}
    let rightArray : Finset (Fin 13) := {q | rightCut < (↑(indices q) : ℕ)}
    ∀ (_ : StrictMono indicesInv),
    ∀ (_ : leftArray.card ≤ 4 ∧
      ∀ q ∈ leftArray, (q = 0 ∧ ∃ k, newIndex k = indices q) ∨ ∀ (l right : Bool), 78 ≤
      outCost (indices q) l false right),
    ∀ (_ : rightArrayInv.card ≤ 4 ∧
      ∀ q ∈ rightArrayInv,
        (q = 0 ∧ ∃ k, newIndex k = indices q.rev) ∨ ∀ (l right : Bool), 78 ≤ outCost (indices
      q.rev) right false l),
    ∀ (_ : ∀ q ∈ rightArray, q.rev ∈ rightArrayInv),
    ∀ (_ : rightArray.card ≤ rightArrayInv.card),
    False

private abbrev statement_combine_the_outer_bounds : Prop :=
  ∀ (m : ℕ) (n : ℕ) (_ : 2 ≤ m) (_ : Odd n) (_ : 491 ≤ n) (r : ℕ) (_ : 1 ≤ r) (triangles : ℕ →
    FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup
    (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) (_ : FreeGroup (Fin m))
    (_ : FreeGroup (Fin m)) (W : FreeGroup (Fin m)) (p : FreeGroup (Fin m)) (q : FreeGroup (Fin
    m)) (a : FreeGroup (Fin m)) (_ : a ^ n ∉ ⋃ i, ⋃ (_ : i ≤ r + 1), relators n i) (N : ℕ) (_ :
    15 ≤ N) (uᵢ : List (Fin m × Bool)) (c : FreeGroup (Fin m)) (_ : ∀ i ≤ r + 1 - 1,
    RankCoreHypotheses m n i triangles) (Ns : ℕ) (_ : Finset (Fin Ns) → Fin Ns → List (Fin m ×
    Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (_ : Finset (Fin Ns) → Fin Ns → List (Fin
    m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcChoice : ℕ → Bool) (No : ℕ)
    (outLengths : Fin No → ℕ) (outCores : Fin No → List (Fin m × Bool)) (outCoreRoots : Fin No →
    FreeGroup (Fin m)) (outWords : Finset (Fin No) → FreeGroup (Fin m)) (outOcc : Finset (Fin
    No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (outRoots :
    Finset (Fin No) → Fin No → FreeGroup (Fin m)) (outLeft : Finset (Fin No) → Fin No → List
    (Fin m × Bool)) (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool)) (outSideOcc :
    Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)) (outSigned : Finset (Fin No) →
    Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (outSignedRoots :
    Finset (Fin No) → Fin No → FreeGroup (Fin m)) (outSignedLeft : Finset (Fin No) → Fin No →
    List (Fin m × Bool)) (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideCores : Fin No → Bool → List (Fin m × Bool)) (outSideCoreRoots : Fin No → Bool →
    FreeGroup (Fin m)) (outCost : Fin No → Bool → Bool → Bool → ℚ) (outInteracts : Fin No → Fin
    No → Prop) (outAllowedLeft : Fin No → Bool → Prop) (outAllowedRight : Fin No → Bool → Prop)
    (outMinimum : Fin No → Bool → Bool × Bool) (outCorners : Fin No → Bool → Finset (Fin No))
    (outChoice : ℕ → Bool) (_ : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores
    outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned
    outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost
    outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice) (Kc : ℕ)
    (oldIndex : Fin Kc → Fin Ns) (newIndex : Fin Kc → Fin No) (S₀ : Finset (Fin Kc)) (_ :
    StrictMono oldIndex),
    let baseNew : Finset (Fin No) := Finset.image newIndex S₀
    ∀ (_ : baseNew ⊆ Finset.image newIndex Finset.univ),
    ∀ (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndex k ≠ i) → ∃ l q, outCost i l false q <
      78),
    ∀ (_ : ∀ (j : Fin No), (∀ (k : Fin Kc), newIndex k ≠ j) → ∃ k ∈ baseNew, (↑j : ℕ) + 1 =
      (↑k : ℕ) ∨ (↑k : ℕ) + 1 = (↑j : ℕ)),
    ∀ (X₀ : List (Fin m × Bool)),
    ∀ (Y₀ : List (Fin m × Bool)),
    let powerPrefix : List (Fin m × Bool) := p.toWord ++ X₀
    let powerSuffix : List (Fin m × Bool) := Y₀ ++ q.toWord
    ∀ (_ : W.toWord = powerPrefix ++ (List.replicate N a.toWord).flatten ++ powerSuffix),
    ∀ (_ : 0 < a.toWord.length),
    ∀ (_ : uᵢ.length < a.toWord.length + c.toWord.length),
    ∀ (indices : Fin 13 → Fin No),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).1.length = (outOcc ∅ (indices 0)).1.length +
      (↑q : ℕ) * a.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).2.1 = uᵢ),
    ∀ (_ : ∀ (q : Fin 13), outRoots ∅ (indices q) = c),
    ∀ (_ : powerPrefix.length < (outOcc ∅ (indices 0)).1.length),
    ∀ (_ : (outOcc ∅ (indices 0)).1.length ≤ powerPrefix.length + a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + N *
      a.toWord.length),
    ∀ (labelPeriod : ℕ),
    ∀ (_ : 0 < labelPeriod),
    ∀ (_ : ∀ (q : Fin 13), (↑(indices q) : ℕ) = (↑(indices 0) : ℕ) + (↑q : ℕ) * labelPeriod),
    ∀ (_ : ∀ (i : Fin No),
      indices 0 ≤ i →
        i ≤ indices 11 →
          ∃ j : Fin No,
            (↑j : ℕ) = (↑i : ℕ) + labelPeriod ∧
              (outOcc ∅ j).2.1 = (outOcc ∅ i).2.1 ∧
                outRoots ∅ j = outRoots ∅ i ∧
                  outLengths j = outLengths i ∧ (outOcc ∅ j).1.length = (outOcc ∅ i).1.length
      + a.toWord.length),
    ∀ (_ : ∀ (i j : Fin No),
      (↑j : ℕ) = (↑i : ℕ) + labelPeriod →
        (↑(indices 0) : ℕ) + 1 ≤ (↑i : ℕ) →
          (↑i : ℕ) + 1 ≤ (↑(indices 11) : ℕ) → ∀ (l own right : Bool), outCost i l own right =
      outCost j l own right),
    ∀ (_ : StrictMono indices),
    ∀ (first : Fin Ns),
    ∀ (last : Fin Ns),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : first ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : last ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : have inverseOcc := fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1);
    have inverseRoot := fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u;
    have mirror := fun T => Finset.image Fin.rev T;
    RankWinnerComparisonDataHypotheses m n (r + 1) No W⁻¹ (fun j => outLengths j.rev)
      (fun j => FreeGroup.invRev (outCores j.rev)) (fun j => inverseRoot (outCores j.rev)
      (outCoreRoots j.rev))
      (fun T => (outWords (mirror T))⁻¹) (fun T j => inverseOcc (outOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outOcc (mirror T) j.rev).2.1 (outRoots (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outRight (mirror T) j.rev)) (fun T j => FreeGroup.invRev
      (outLeft (mirror T) j.rev))
      (fun T j => inverseOcc (outSideOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outSideOcc (mirror T) j.rev).2.1 (outSideRoots (mirror T)
      j.rev))
      (fun T j => inverseOcc (outSigned (mirror T) j.rev))
      (fun T j => inverseRoot (outSigned (mirror T) j.rev).2.1 (outSignedRoots (mirror T)
      j.rev))
      (fun T j => FreeGroup.invRev (outSignedRight (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outSignedLeft (mirror T) j.rev)) (fun j b =>
      FreeGroup.invRev (outSideCores j.rev b))
      (fun j b => inverseRoot (outSideCores j.rev b) (outSideCoreRoots j.rev b)) (fun j l own
      q => outCost j.rev q own l)
      (fun i j => outInteracts i.rev j.rev) (fun j own => outAllowedRight j.rev own) (fun j
      own => outAllowedLeft j.rev own)
      (fun j own => ((outMinimum j.rev own).2, (outMinimum j.rev own).1)) fun j own =>
      Finset.image Fin.rev (outCorners j.rev own)),
    ∀ (_ : ∀ (i j : Fin Ns), (↑i : ℕ) + 1 = (↑j : ℕ) ∨ (↑j : ℕ) + 1 = (↑i : ℕ) ↔ i ⋖ j ∨ j ⋖
      i),
    ∀ (anchorLeft : Fin Kc),
    ∀ (anchorRight : Fin Kc),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (bad : Finset (Fin Ns)),
    ∀ (_ : bad.card ≤ 2),
    ∀ (_ : ∀ (k : Fin Kc), oldIndex k ∉ bad → newIndex k ∈ baseNew → ∀ (l right : Bool), 78 ≤
      outCost (newIndex k) l false right),
    ∀ (leftCut : ℕ),
    ∀ (_ : leftCut = 0 ∨ ∃ endpoint, (↑(newIndex endpoint) : ℕ) = leftCut),
    ∀ (_ : leftCut ≤ (↑(indices 0) : ℕ) ∨
      ∃ own',
        ∃ (ha' : (↑(newIndex anchorLeft) : ℕ) + 1 < No),
          ∃ t' g' mask' word',
            RankCertificationScanWordHypotheses m n (r + 1) No outLengths outWords outSigned
      outSignedRoots
                (↑(newIndex anchorLeft) : ℕ) t' ha' own'
                (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31
      else 0) g' mask' word' ∧
              (↑(newIndex anchorLeft) : ℕ) ≤ (↑(indices 0) : ℕ) ∧ leftCut ≤ (↑(newIndex
      anchorLeft) : ℕ) + t'),
    statement_combine_the_outer_bounds_result m n r W q a N uᵢ c No outLengths outWords outOcc
      outRoots outSigned outSignedRoots outCost Kc newIndex powerPrefix powerSuffix indices
      labelPeriod anchorRight leftCut

private theorem combine_the_outer_bounds : statement_combine_the_outer_bounds := by
  unfold statement_combine_the_outer_bounds
  intro m n hm hn hbound r hr triangles L R W p q a hnot N hN uᵢ c hcores Ns srcOcc srcSigned
    srcChoice No outLengths outCores outCoreRoots outWords outOcc outRoots outLeft outRight
    outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight outSideCores
    outSideCoreRoots outCost outInteracts outAllowedLeft outAllowedRight outMinimum outCorners
    outChoice outRun Kc oldIndex newIndex S₀ hOldOrder
  classical
  unfold statement_combine_the_outer_bounds_result
  intro baseNew hBaseCovered hNewMarginal hMissingNeighbour X₀ Y₀ powerPrefix powerSuffix
    hWholePower haPositive hSharp indices hPositions hBodies hRoots hFirstInside hFirstNear
    hLastInside labelPeriod hLabelPeriod hIndex hMove hRows hIndexOrder first last P Qlast
    hFirst hLast hOutputDataInv hAdjacent anchorLeft anchorRight leftCorrection
    rightCorrection bad hBadCard hProcessedNonmarginal leftCut hLeftBoundary hLeftOutcome
    inverseOcc inverseRoot newIndexInv rightCutInv hRightOutcomeInv remainingPower indicesInv
    hWordInv cInv hPositionsInv hBodiesInv hRootsInv hLeftInv hNearInv hRightInv hSharpInv
    labelPeriodInv hLabelPeriodInv hIndexInv hMoveInv hSameLabelPeriod hRightCutBound rightCut
    hRightBoundary central hCentralCard leftArray rightArrayInv rightArray hIndexOrderInv
    hLeftBounds hRightBoundsInv hRightRev hRightSubCard
  have hRightBounds : rightArray.card ≤ 4 ∧ ∀ q ∈ rightArray,
      (q = 12 ∧ ∃ k, newIndex k = indices q) ∨ ∀ l right, 78 ≤ outCost (indices q) l false
          right := by
    refine ⟨hRightSubCard.trans hRightBoundsInv.1, ?_⟩
    intro q hq
    rcases hRightBoundsInv.2 q.rev (hRightRev q hq) with ⟨hzero, hMap⟩ | hLong
    · have hLast : q = 12 := by
        simpa only [Fin.rev_rev, show (0 : Fin 13).rev = 12 from rfl] using congrArg Fin.rev hzero
      exact Or.inl ⟨hLast, by simpa only [Fin.rev_rev] using hMap⟩
    · right
      intro l right
      simpa only [Fin.rev_rev] using hLong right l
  have hMiddleRows (k : ℕ) (hk : k ≤ 10) : ∀ l own right,
      outCost (indices 1) l own right = outCost (indices ⟨k + 1, by omega⟩) l own right := by
    induction k with
    | zero => intro l own right; rfl
    | succ k ih =>
      intro l own right
      have hPrevious := ih (by omega) l own right
      have hSource := hIndex ⟨k + 1, by omega⟩
      have hTarget := hIndex ⟨k + 2, by omega⟩
      have hLast := hIndex (11 : Fin 13)
      change (indices ⟨k + 1, by omega⟩).val = (indices 0).val + (k + 1) * labelPeriod at hSource
      change (indices ⟨k + 2, by omega⟩).val = (indices 0).val + (k + 2) * labelPeriod at hTarget
      change (indices 11).val = (indices 0).val + 11 * labelPeriod at hLast
      have hMul := Nat.mul_le_mul_right labelPeriod (show k + 1 ≤ 10 by omega)
      have hStep : (indices ⟨k + 2, by omega⟩).val =
          (indices ⟨k + 1, by omega⟩).val + labelPeriod := by
        have hProduct : (k + 2) * labelPeriod = (k + 1) * labelPeriod + labelPeriod := by
          rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hLow : (indices 0).val + 1 ≤ (indices ⟨k + 1, by omega⟩).val := by
        rw [Nat.add_mul, Nat.one_mul] at hSource
        omega
      have hHigh : (indices ⟨k + 1, by omega⟩).val + 1 ≤ (indices 11).val := by omega
      exact hPrevious.trans (hRows _ _ hStep hLow hHigh l own right)
  let commonLabels := central.image (fun k => (newIndex k).val)
  let processedLabels := (central.filter (fun k => newIndex k ∈ baseNew)).image (fun k =>
      (newIndex k).val)
  let globalLabels := Finset.univ.image (fun k : Fin Kc => (newIndex k).val)
  have hCommonLabelsCard : commonLabels.card ≤ 5 := (Finset.card_image_le).trans hCentralCard
  have hProcessedSubset : processedLabels ⊆ commonLabels := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨k, (Finset.mem_filter.mp hk).1, rfl⟩
  have hGlobalLeft : leftCut = 0 ∨ leftCut ∈ globalLabels := by
    rcases hLeftBoundary with h | ⟨k, hk⟩
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
  have hGlobalRight : rightCut = No - 1 ∨ rightCut ∈ globalLabels := by
    rcases hRightBoundary with h | ⟨k, hk⟩
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
  have hMissingInside (x : ℕ) (hxLow : leftCut ≤ x) (hxHigh : x ≤ rightCut)
      (hxNo : x ∉ commonLabels) :
      ∃ y ∈ processedLabels, x + 1 = y ∨ y + 1 = x := by
    have hNoGlobal : x ∉ globalLabels := by
      intro hx
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
      apply hxNo
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hk]; exact ⟨hxLow, hxHigh⟩⟩, hk⟩
    have hxBound : x < No := by dsimp only [rightCut] at hxHigh; omega
    let j : Fin No := ⟨x, hxBound⟩
    have hNoCommon (k : Fin Kc) : newIndex k ≠ j := by
      intro heq
      exact hNoGlobal (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, congrArg Fin.val heq⟩)
    obtain ⟨y, hyBase, hAdjacent⟩ := hMissingNeighbour j hNoCommon
    have hyLast : y.val ≤ No - 1 := by have := y.isLt; omega
    have hyInside := adjacent_label_mem_closed_window globalLabels leftCut rightCut (No - 1) x
        y.val
      hGlobalLeft hGlobalRight hxLow hxHigh hNoGlobal hyLast hAdjacent
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hBaseCovered hyBase)
    refine ⟨y.val, ?_, hAdjacent⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hk]; exact hyInside⟩, by rw [hk]; exact hyBase⟩,
          congrArg Fin.val hk⟩
  by_cases hMarginal : ∃ l right, outCost (indices 1) l false right < 78
  · obtain ⟨l, right, hSmall⟩ := hMarginal
    have hMiddleSmall (k : ℕ) (hk : k < 11) :
        outCost (indices ⟨k + 1, by omega⟩) l false right < 78 := by
      rw [← hMiddleRows k (by omega) l false right]
      exact hSmall
    have hMiddleInside (k : ℕ) (hk : k < 11) : leftCut ≤ (indices ⟨k + 1, by omega⟩).val ∧
        (indices ⟨k + 1, by omega⟩).val ≤ rightCut := by
      have hs := hMiddleSmall k hk
      have hk13 : k + 1 < 13 := (Nat.succ_lt_succ hk).trans (Nat.lt_succ_self 12)
      constructor
      · by_contra hnot
        rcases hLeftBounds.2 ⟨k + 1, hk13⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩) with
          ⟨hzero, _⟩ | hLong
        · have hValue := congrArg Fin.val hzero
          change k + 1 = 0 at hValue
          exact Nat.succ_ne_zero k hValue
        · exact (not_lt_of_ge (hLong l right)) hs
      · by_contra hnot
        rcases hRightBounds.2 ⟨k + 1, hk13⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hnot⟩) with
          ⟨hLast, _⟩ | hLong
        · have hValue := congrArg Fin.val hLast
          change k + 1 = 12 at hValue
          exact (Nat.ne_of_lt (Nat.succ_lt_succ hk)) hValue
        · exact (not_lt_of_ge (hLong l right)) hs
    have hFirst := hMiddleInside 0 (by omega)
    have hLast := hMiddleInside 10 (by omega)
    change leftCut ≤ (indices 1).val ∧ (indices 1).val ≤ rightCut at hFirst
    change leftCut ≤ (indices 11).val ∧ (indices 11).val ≤ rightCut at hLast
    have hIndexFirst := hIndex (1 : Fin 13)
    have hIndexLast := hIndex (11 : Fin 13)
    change (indices 1).val = (indices 0).val + 1 * labelPeriod at hIndexFirst
    change (indices 11).val = (indices 0).val + 11 * labelPeriod at hIndexLast
    have hTwo : (processedLabels ∩ (Finset.range 11).image
        (fun k => (indices 1).val + k * labelPeriod)).card ≤ 2 := by
      apply le_trans (card_le_of_mapped_membership oldIndex (fun k => (newIndex k).val)
        hOldOrder.injective _ bad ?_) hBadCard
      intro y hy
      obtain ⟨hProcessed, hTest⟩ := Finset.mem_inter.mp hy
      obtain ⟨j, hj, hPosition⟩ := Finset.mem_image.mp hProcessed
      obtain ⟨k, hk, hTranslate⟩ := Finset.mem_image.mp hTest
      have hk11 : k < 11 := Finset.mem_range.mp hk
      have hjBase := (Finset.mem_filter.mp hj).2
      have hkBound : k + 1 < 13 := (Nat.succ_lt_succ hk11).trans (Nat.lt_succ_self 12)
      have hIdx := hIndex ⟨k + 1, hkBound⟩
      change (indices ⟨k + 1, hkBound⟩).val = (indices 0).val + (k + 1) * labelPeriod at hIdx
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * labelPeriod), ← Nat.add_assoc] at hIdx
      rw [Nat.one_mul] at hIndexFirst
      have hFin : newIndex j = indices ⟨k + 1, hkBound⟩ := Fin.ext
        (hPosition.trans (hTranslate.symm.trans (by rw [hIdx, hIndexFirst])))
      refine ⟨j, hPosition, ?_⟩
      by_contra hGood
      have hNon := hProcessedNonmarginal j hGood hjBase l right
      rw [hFin] at hNon
      exact (not_lt_of_ge hNon) (hMiddleSmall k hk11)
    have hMissing (x : ℕ) (hxLow : (indices 1).val ≤ x)
        (hxHigh : x ≤ (indices 1).val + (11 - 1) * labelPeriod) (hxNo : x ∉ commonLabels) :=
      hMissingInside x (hFirst.1.trans hxLow) (by
        have hEnd : (indices 1).val + (11 - 1) * labelPeriod = (indices 11).val := by omega
        rw [hEnd] at hxHigh
        exact hxHigh.trans hLast.2) hxNo
    exact prepared_eleven_periodic_labels_impossible_of_two_processed commonLabels processedLabels
      (indices 1).val labelPeriod hLabelPeriod hCommonLabelsCard hProcessedSubset hTwo hMissing
  · have hMiddleNonmarginal (k : ℕ) (hk : k < 11) (l right : Bool) :
        78 ≤ outCost (indices ⟨k + 1, by omega⟩) l false right := by
      rw [← hMiddleRows k (by omega) l false right]
      exact le_of_not_gt (fun h => hMarginal ⟨l, right, h⟩)
    have hMiddleMap (k : ℕ) (hk : k < 11) : ∃ j : Fin Kc, newIndex j = indices ⟨k + 1,
        by omega⟩ := by
      by_contra hnot
      obtain ⟨l, right, hSmall⟩ := hNewMarginal (indices ⟨k + 1, by omega⟩) (fun j hj => hnot
          ⟨j, hj⟩)
      exact (not_lt_of_ge (hMiddleNonmarginal k hk l right)) hSmall
    exact count_the_common_labels m n hm hn hbound r hr triangles L R W p q a hnot N hN uᵢ c
      hcores Ns srcOcc srcSigned srcChoice No outLengths
      outCores outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc
      outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight outSideCores
      outSideCoreRoots outCost outInteracts outAllowedLeft outAllowedRight outMinimum
      outCorners outChoice outRun Kc oldIndex newIndex hNewMarginal X₀ Y₀ hWholePower
      haPositive hSharp indices hPositions hBodies hRoots hFirstInside hFirstNear
      hLastInside labelPeriod hLabelPeriod hIndex hMove hRows hIndexOrder first last P Qlast
      hFirst hLast hOutputDataInv anchorLeft anchorRight leftCorrection rightCorrection bad
      leftCut hLeftOutcome rightCutInv hRightOutcomeInv hWordInv hPositionsInv hBodiesInv
      hRootsInv hLeftInv hNearInv hRightInv hSharpInv labelPeriodInv hLabelPeriodInv
      hIndexInv hMoveInv hSameLabelPeriod hIndexOrderInv hLeftBounds hRightBoundsInv
      hRightSubCard hRightBounds hMiddleRows hCommonLabelsCard hMiddleMap

private abbrev statement_bound_the_common_middle_result
    (m : ℕ)
    (n : ℕ)
    (r : ℕ)
    (L : FreeGroup (Fin m))
    (R : FreeGroup (Fin m))
    (W : FreeGroup (Fin m))
    (_ : FreeGroup (Fin m))
    (a : FreeGroup (Fin m))
    (N : ℕ)
    (uᵢ : List (Fin m × Bool))
    (c : FreeGroup (Fin m))
    (Ns : ℕ)
    (srcOcc : Finset (Fin Ns) → Fin Ns → List
    (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (No : ℕ)
    (outLengths : Fin
    No → ℕ)
    (outWords : Finset (Fin No) → FreeGroup (Fin m))
    (outOcc : Finset (Fin No) → Fin No →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (outRoots : Finset (Fin No)
    → Fin No → FreeGroup (Fin m))
    (outSigned : Finset (Fin No) → Fin No → List
    (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (outSignedRoots : Finset (Fin
    No) → Fin No → FreeGroup (Fin m))
    (Kc : ℕ)
    (oldIndex : Fin Kc
    → Fin Ns)
    (newIndex : Fin Kc → Fin No)
    (powerPrefix : List (Fin m × Bool))
    (powerSuffix : List (Fin m × Bool))
    (indices : Fin 13 → Fin No)
    (labelPeriod : ℕ)
    (anchorLeft : Fin Kc)
    (anchorRight : Fin Kc)
    (leftCut : ℕ)
    : Prop :=
    ∀ (_ : leftCut = 0 ∨ ∃ endpoint, (↑(newIndex endpoint) : ℕ) = leftCut),
    ∀ (_ : leftCut ≤ (↑(indices 0) : ℕ) ∨
      ∃ own',
        ∃ (ha' : (↑(newIndex anchorLeft) : ℕ) + 1 < No),
          ∃ t' g' mask' word',
            RankCertificationScanWordHypotheses m n (r + 1) No outLengths outWords outSigned
      outSignedRoots
                (↑(newIndex anchorLeft) : ℕ) t' ha' own'
                (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31
      else 0) g' mask' word' ∧
              (↑(newIndex anchorLeft) : ℕ) ≤ (↑(indices 0) : ℕ) ∧ leftCut ≤ (↑(newIndex
      anchorLeft) : ℕ) + t'),
    let inverseOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) := fun x =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let inverseRoot : List (Fin m × Bool) → FreeGroup (Fin m) → FreeGroup (Fin m) := fun u a
      => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    let newIndexInv : Fin Kc → Fin No := fun k => (newIndex k.rev).rev
    ∀ (rightCutInv : ℕ),
    ∀ (_ : rightCutInv ≤ (↑(indices 12).rev : ℕ) ∨
      ∃ own',
        ∃ (ha' : (↑(newIndexInv anchorRight.rev) : ℕ) + 1 < No),
          ∃ t' g' mask' word',
            RankCertificationScanWordHypotheses m n (r + 1) No (fun j => outLengths j.rev)
                (fun T => (outWords ((fun T => Finset.image Fin.rev T) T))⁻¹)
                (fun T j =>
                  (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev
      x.1))
                    (outSigned ((fun T => Finset.image Fin.rev T) T) j.rev))
                (fun T j =>
                  (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
                    (outSigned ((fun T => Finset.image Fin.rev T) T) j.rev).2.1
                    (outSignedRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
                (↑(newIndexInv anchorRight.rev) : ℕ) t' ha' own'
                (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31
      else 0) g' mask' word' ∧
              (↑(newIndexInv anchorRight.rev) : ℕ) ≤ (↑(indices 12).rev : ℕ) ∧
                rightCutInv ≤ (↑(newIndexInv anchorRight.rev) : ℕ) + t'),
    let remainingPower : List (Fin m × Bool) := (List.replicate (N - 15) a.toWord).flatten ++
      powerSuffix
    let indicesInv : Fin 13 → Fin No := fun q => (indices q.rev).rev
    ∀ (_ : W⁻¹.toWord = FreeGroup.invRev remainingPower ++ (List.replicate 15
      a⁻¹.toWord).flatten ++ FreeGroup.invRev powerPrefix),
    let cInv : FreeGroup (Fin m) := (FreeGroup.mk uᵢ)⁻¹ * c⁻¹ * FreeGroup.mk uᵢ
    ∀ (_ : ∀ (q : Fin 13),
      (inverseOcc (outOcc ∅ (indicesInv q).rev)).1.length =
        (inverseOcc (outOcc ∅ (indicesInv 0).rev)).1.length + (↑q : ℕ) * a⁻¹.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (inverseOcc (outOcc ∅ (indicesInv q).rev)).2.1 = FreeGroup.invRev
      uᵢ),
    ∀ (_ : ∀ (q : Fin 13), inverseRoot (outOcc ∅ (indicesInv q).rev).2.1 (outRoots ∅
      (indicesInv q).rev) = cInv),
    ∀ (_ : (FreeGroup.invRev remainingPower).length < (inverseOcc (outOcc ∅ (indicesInv
      0).rev)).1.length),
    ∀ (_ : (inverseOcc (outOcc ∅ (indicesInv 0).rev)).1.length ≤ (FreeGroup.invRev
      remainingPower).length + 3 * a⁻¹.toWord.length),
    ∀ (_ : (inverseOcc (outOcc ∅ (indicesInv 12).rev)).1.length + (FreeGroup.invRev uᵢ).length
      <
      (FreeGroup.invRev remainingPower).length + 15 * a⁻¹.toWord.length),
    ∀ (_ : (FreeGroup.invRev uᵢ).length < a⁻¹.toWord.length + cInv.toWord.length),
    ∀ (labelPeriodInv : ℕ),
    ∀ (_ : 0 < labelPeriodInv),
    ∀ (_ : ∀ (q : Fin 13), (↑(indicesInv q) : ℕ) = (↑(indicesInv 0) : ℕ) + (↑q : ℕ) *
      labelPeriodInv),
    ∀ (_ : ∀ (i : Fin No),
      indicesInv 0 ≤ i →
        i ≤ indicesInv 11 →
          ∃ j : Fin No,
            (↑j : ℕ) = (↑i : ℕ) + labelPeriodInv ∧
              ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev
      x.1))
                        (outOcc ((fun T => Finset.image Fin.rev T) ∅) j.rev)).2.1 =
                  ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev
      x.1))
                        (outOcc ((fun T => Finset.image Fin.rev T) ∅) i.rev)).2.1 ∧
                (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
                      (outOcc ((fun T => Finset.image Fin.rev T) ∅) j.rev).2.1
                      (outRoots ((fun T => Finset.image Fin.rev T) ∅) j.rev) =
                    (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u)
                      (outOcc ((fun T => Finset.image Fin.rev T) ∅) i.rev).2.1
                      (outRoots ((fun T => Finset.image Fin.rev T) ∅) i.rev) ∧
                  outLengths j.rev = outLengths i.rev ∧
                    ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1))
                            (outOcc ((fun T => Finset.image Fin.rev T) ∅) j.rev)).1.length =
                      ((fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1))
                              (outOcc ((fun T => Finset.image Fin.rev T) ∅) i.rev)).1.length +
                        a⁻¹.toWord.length),
    ∀ (_ : labelPeriodInv = labelPeriod),
    ∀ (_ : rightCutInv < No),
    let rightCut : ℕ := No - (rightCutInv + 1)
    ∀ (_ : ∀ (j : Fin No), rightCutInv ≤ (↑j.rev : ℕ) ↔ (↑j : ℕ) ≤ rightCut),
    ∀ (_ : rightCut = No - 1 ∨ ∃ k, (↑(newIndex k) : ℕ) = rightCut),
    let central : Finset (Fin Kc) := {k | leftCut ≤ (↑(newIndex k) : ℕ) ∧ (↑(newIndex k) : ℕ)
      ≤ rightCut}
    let leftOutside : Finset (Fin Kc) := {k ∈ central | (srcOcc ∅ (oldIndex k)).1.length +
      (srcOcc ∅ (oldIndex k)).2.1.length ≤ L.toWord.length}
    let rightOutside : Finset (Fin Kc) := {k ∈ central | (srcOcc ∅ (oldIndex k)).2.2.length +
      (srcOcc ∅ (oldIndex k)).2.1.length ≤ R.toWord.length}
    ∀ (_ : leftOutside.card ≤ 1),
    ∀ (_ : rightOutside.card ≤ 1),
    False

private abbrev statement_bound_the_common_middle : Prop :=
  ∀ (m : ℕ) (n : ℕ) (_ : 2 ≤ m) (_ : Odd n) (_ : 491 ≤ n) (r : ℕ) (_ : 1 ≤ r) (triangles : ℕ →
    FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup
    (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) (C : FreeGroup (Fin m))
    (L : FreeGroup (Fin m)) (R : FreeGroup (Fin m)) (W : FreeGroup (Fin m)) (p : FreeGroup (Fin
    m)) (q : FreeGroup (Fin m)) (a : FreeGroup (Fin m)) (_ : a ^ n ∉ ⋃ i, ⋃ (_ : i ≤ r + 1),
    relators n i) (N : ℕ) (_ : 15 ≤ N) (uᵢ : List (Fin m × Bool)) (c : FreeGroup (Fin m)) (_ : ℕ)
        (_ : ∀ i ≤ r + 1 - 1, RankCoreHypotheses m n i triangles) (Ns : ℕ) (srcLengths : Fin Ns →
    ℕ) (srcCores : Fin Ns → List (Fin m × Bool)) (srcCoreRoots : Fin Ns → FreeGroup (Fin m))
    (srcWords : Finset (Fin Ns) → FreeGroup (Fin m)) (srcOcc : Finset (Fin Ns) → Fin Ns → List
    (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcRoots : Finset (Fin Ns) →
    Fin Ns → FreeGroup (Fin m)) (srcLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (srcRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSideOcc : Finset (Fin Ns) →
    Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcSideRoots :
    Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)) (srcSigned : Finset (Fin Ns) → Fin Ns → List
    (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcSignedRoots : Finset (Fin
    Ns) → Fin Ns → FreeGroup (Fin m)) (srcSignedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m ×
    Bool)) (srcSignedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSideCores : Fin
    Ns → Bool → List (Fin m × Bool)) (srcSideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m))
    (srcCost : Fin Ns → Bool → Bool → Bool → ℚ) (srcInteracts : Fin Ns → Fin Ns → Prop)
    (srcAllowedLeft : Fin Ns → Bool → Prop) (srcAllowedRight : Fin Ns → Bool → Prop) (srcMinimum
    : Fin Ns → Bool → Bool × Bool) (srcCorners : Fin Ns → Bool → Finset (Fin Ns)) (srcChoice : ℕ
    → Bool) (_ : RankWinnerRunHypotheses m n (r + 1) Ns C srcLengths srcCores srcCoreRoots
    srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice) (No : ℕ) (outLengths : Fin
    No → ℕ) (outCores : Fin No → List (Fin m × Bool)) (outCoreRoots : Fin No → FreeGroup (Fin
    m)) (outWords : Finset (Fin No) → FreeGroup (Fin m)) (outOcc : Finset (Fin No) → Fin No →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (outRoots : Finset (Fin No)
    → Fin No → FreeGroup (Fin m)) (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool)) (outSideOcc : Finset (Fin No) →
    Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (outSideRoots :
    Finset (Fin No) → Fin No → FreeGroup (Fin m)) (outSigned : Finset (Fin No) → Fin No → List
    (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (outSignedRoots : Finset (Fin
    No) → Fin No → FreeGroup (Fin m)) (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m ×
    Bool)) (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool)) (outSideCores : Fin
    No → Bool → List (Fin m × Bool)) (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m))
    (outCost : Fin No → Bool → Bool → Bool → ℚ) (outInteracts : Fin No → Fin No → Prop)
    (outAllowedLeft : Fin No → Bool → Prop) (outAllowedRight : Fin No → Bool → Prop) (outMinimum
    : Fin No → Bool → Bool × Bool) (outCorners : Fin No → Bool → Finset (Fin No)) (outChoice : ℕ
    → Bool) (_ : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores outCoreRoots
    outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned outSignedRoots
    outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost outInteracts
    outAllowedLeft outAllowedRight outMinimum outCorners outChoice) (Kc : ℕ) (oldIndex : Fin Kc
    → Fin Ns) (newIndex : Fin Kc → Fin No) (S₀ : Finset (Fin Kc)) (_ : StrictMono oldIndex),
    let baseNew : Finset (Fin No) := Finset.image newIndex S₀
    ∀ (_ : baseNew ⊆ Finset.image newIndex Finset.univ),
    ∀ (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndex k ≠ i) → ∃ l q, outCost i l false q <
      78),
    ∀ (_ : ∀ (j : Fin No), (∀ (k : Fin Kc), newIndex k ≠ j) → ∃ k ∈ baseNew, (↑j : ℕ) + 1 =
      (↑k : ℕ) ∨ (↑k : ℕ) + 1 = (↑j : ℕ)),
    ∀ (X₀ : List (Fin m × Bool)),
    ∀ (Y₀ : List (Fin m × Bool)),
    let powerPrefix : List (Fin m × Bool) := p.toWord ++ X₀
    let powerSuffix : List (Fin m × Bool) := Y₀ ++ q.toWord
    ∀ (_ : W.toWord = powerPrefix ++ (List.replicate N a.toWord).flatten ++ powerSuffix),
    ∀ (_ : 0 < a.toWord.length),
    ∀ (_ : uᵢ.length < a.toWord.length + c.toWord.length),
    ∀ (indices : Fin 13 → Fin No),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).1.length = (outOcc ∅ (indices 0)).1.length +
      (↑q : ℕ) * a.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).2.1 = uᵢ),
    ∀ (_ : ∀ (q : Fin 13), outRoots ∅ (indices q) = c),
    ∀ (_ : powerPrefix.length < (outOcc ∅ (indices 0)).1.length),
    ∀ (_ : (outOcc ∅ (indices 0)).1.length ≤ powerPrefix.length + a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + N *
      a.toWord.length),
    ∀ (labelPeriod : ℕ),
    ∀ (_ : 0 < labelPeriod),
    ∀ (_ : ∀ (q : Fin 13), (↑(indices q) : ℕ) = (↑(indices 0) : ℕ) + (↑q : ℕ) * labelPeriod),
    ∀ (_ : ∀ (i : Fin No),
      indices 0 ≤ i →
        i ≤ indices 11 →
          ∃ j : Fin No,
            (↑j : ℕ) = (↑i : ℕ) + labelPeriod ∧
              (outOcc ∅ j).2.1 = (outOcc ∅ i).2.1 ∧
                outRoots ∅ j = outRoots ∅ i ∧
                  outLengths j = outLengths i ∧ (outOcc ∅ j).1.length = (outOcc ∅ i).1.length
      + a.toWord.length),
    ∀ (_ : ∀ (i j : Fin No),
      (↑j : ℕ) = (↑i : ℕ) + labelPeriod →
        (↑(indices 0) : ℕ) + 1 ≤ (↑i : ℕ) →
          (↑i : ℕ) + 1 ≤ (↑(indices 11) : ℕ) → ∀ (l own right : Bool), outCost i l own right =
      outCost j l own right),
    ∀ (_ : StrictMono indices),
    ∀ (D₀ : FreeGroup (Fin m)),
    ∀ (E₀ : FreeGroup (Fin m)),
    ∀ (z₀ : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D₀.toWord),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E₀.toWord),
    ∀ (_ : z₀ = [] ∨ ∃ (b : FreeGroup (Fin m)) (count : ℕ),
      b ^ n ∈ relators n (r + 1) ∧ z₀ <+: (List.replicate count b.toWord).flatten),
    ∀ (_ : C.toWord = L.toWord ++ D₀.toWord ++ z₀ ++ E₀.toWord ++ R.toWord),
    ∀ (first : Fin Ns),
    ∀ (last : Fin Ns),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : first ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : last ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : have inverseOcc := fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1);
    have inverseRoot := fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u;
    have mirror := fun T => Finset.image Fin.rev T;
    RankWinnerComparisonDataHypotheses m n (r + 1) No W⁻¹ (fun j => outLengths j.rev)
      (fun j => FreeGroup.invRev (outCores j.rev)) (fun j => inverseRoot (outCores j.rev)
      (outCoreRoots j.rev))
      (fun T => (outWords (mirror T))⁻¹) (fun T j => inverseOcc (outOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outOcc (mirror T) j.rev).2.1 (outRoots (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outRight (mirror T) j.rev)) (fun T j => FreeGroup.invRev
      (outLeft (mirror T) j.rev))
      (fun T j => inverseOcc (outSideOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outSideOcc (mirror T) j.rev).2.1 (outSideRoots (mirror T)
      j.rev))
      (fun T j => inverseOcc (outSigned (mirror T) j.rev))
      (fun T j => inverseRoot (outSigned (mirror T) j.rev).2.1 (outSignedRoots (mirror T)
      j.rev))
      (fun T j => FreeGroup.invRev (outSignedRight (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outSignedLeft (mirror T) j.rev)) (fun j b =>
      FreeGroup.invRev (outSideCores j.rev b))
      (fun j b => inverseRoot (outSideCores j.rev b) (outSideCoreRoots j.rev b)) (fun j l own
      q => outCost j.rev q own l)
      (fun i j => outInteracts i.rev j.rev) (fun j own => outAllowedRight j.rev own) (fun j
      own => outAllowedLeft j.rev own)
      (fun j own => ((outMinimum j.rev own).2, (outMinimum j.rev own).1)) fun j own =>
      Finset.image Fin.rev (outCorners j.rev own)),
    ∀ (_ : ∀ (i j : Fin Ns), (↑i : ℕ) + 1 = (↑j : ℕ) ∨ (↑j : ℕ) + 1 = (↑i : ℕ) ↔ i ⋖ j ∨ j ⋖
      i),
    ∀ (anchorLeft : Fin Kc),
    ∀ (anchorRight : Fin Kc),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (bad : Finset (Fin Ns)),
    ∀ (_ : bad.card ≤ 2),
    ∀ (_ : ∀ (k : Fin Kc), oldIndex k ∉ bad → newIndex k ∈ baseNew → ∀ (l right : Bool), 78 ≤
      outCost (newIndex k) l false right),
    ∀ (leftCut : ℕ),
    statement_bound_the_common_middle_result m n r L R W q a N uᵢ c Ns srcOcc No outLengths
      outWords outOcc outRoots outSigned outSignedRoots Kc oldIndex newIndex powerPrefix
      powerSuffix indices labelPeriod anchorLeft anchorRight leftCut

private theorem bound_the_common_middle : statement_bound_the_common_middle := by
  unfold statement_bound_the_common_middle
  intro m n hm hn hbound r hr triangles C L R W p q a hnot N hN uᵢ c K hcores Ns srcLengths
    srcCores srcCoreRoots srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots
    srcSigned srcSignedRoots srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost
    srcInteracts srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice srcRun No
    outLengths outCores outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc
    outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight outSideCores
    outSideCoreRoots outCost outInteracts outAllowedLeft outAllowedRight outMinimum outCorners
    outChoice outRun Kc oldIndex newIndex S₀ hOldOrder
  classical
  intro baseNew hBaseCovered hNewMarginal hMissingNeighbour X₀ Y₀ powerPrefix powerSuffix
    hWholePower haPositive hSharp indices hPositions hBodies hRoots hFirstInside hFirstNear
    hLastInside labelPeriod hLabelPeriod hIndex hMove hRows hIndexOrder D₀ E₀ z₀ hD₀Free
    hE₀Free hz₀ hShapeWord first last P Qlast hFirst hLast hOutputDataInv hAdjacent anchorLeft
    anchorRight leftCorrection rightCorrection bad hBadCard hProcessedNonmarginal leftCut
    hLeftBoundary hLeftOutcome inverseOcc inverseRoot newIndexInv rightCutInv hRightOutcomeInv
    remainingPower indicesInv hWordInv cInv hPositionsInv hBodiesInv hRootsInv hLeftInv
    hNearInv hRightInv hSharpInv labelPeriodInv hLabelPeriodInv hIndexInv hMoveInv
    hSameLabelPeriod hRightCutBound rightCut hRightCutLaw hRightBoundary central leftOutside
    rightOutside hLeftOutsideCard hRightOutsideCard
  let middleCommon : Finset (Fin Kc) := {k ∈ central |
    ¬(srcOcc ∅ (oldIndex k)).1.length + (srcOcc ∅ (oldIndex k)).2.1.length ≤ L.toWord.length ∧
      ¬(srcOcc ∅ (oldIndex k)).2.2.length + (srcOcc ∅ (oldIndex k)).2.1.length ≤
    R.toWord.length}
  have hMiddleCommonCard : middleCommon.card ≤ 3 := by
    let rooted := middleCommon.image (fun k => (srcOcc ∅ (oldIndex k), srcRoots ∅ (oldIndex k)))
    have hActive (k : Fin Ns) : k ∈ Finset.univ \ (∅ : Finset (Fin Ns)) := by simp
    have hData : ∀ x ∈ rooted,
        IsMaximalRankOccurrence n (r + 1) C x.1.1 x.1.2.1 x.1.2.2 ∧
        x.2 ^ n ∈ relators n (r + 1) ∧ ∃ K : ℕ,
          x.1.2.1 <+: (List.replicate K x.2.toWord).flatten ∧
          78 * x.2.toWord.length ≤ x.1.2.1.length := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨K, hPeriod⟩ := (srcRun.family.stage ∅).fractional (oldIndex k) (hActive _)
      refine ⟨?_, (srcRun.family.stage ∅).relator (oldIndex k) (hActive _), K, hPeriod, ?_⟩
      · simpa only [srcRun.family.source] using (srcRun.family.stage ∅).maximal (oldIndex k)
          (hActive _)
      · rw [(srcRun.family.stage ∅).period_length (oldIndex k) (hActive _)]
        exact (srcRun.family.original_bounds (oldIndex k)).1
    have hPosition : ∀ x ∈ rooted, L.toWord.length ≤ x.1.1.length + x.1.2.1.length ∧
        x.1.1.length ≤ L.toWord.length + (D₀.toWord ++ z₀ ++ E₀.toWord).length := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hNotLeft, hNotRight⟩ := Finset.mem_filter.mp hk
      have hMarkWord := ((isMaximalRankOccurrence_iff n (r + 1) C _ _ _).mp (by
        simpa only [srcRun.family.source] using (srcRun.family.stage ∅).maximal (oldIndex k)
            (hActive _))).2.1
      have hLength := congrArg List.length hMarkWord
      have hSourceLength := congrArg List.length hShapeWord
      simp only [List.length_append] at hLength hSourceLength ⊢
      omega
    have h := rank_free_periodic_middle_crossing_card_le_three m n hm hn hbound (r + 1)
      (by omega) hcores C L.toWord D₀.toWord z₀ E₀.toWord R.toWord hShapeWord
      hD₀Free hE₀Free hz₀ rooted hData hPosition
    have hInjective : Function.Injective (fun k : Fin Kc => (srcOcc ∅ (oldIndex k), srcRoots ∅
        (oldIndex k))) := by
      intro x y hxy
      apply hOldOrder.injective
      apply srcRun.family.ordered.injective
      exact congrArg (fun z => z.1.1.length) hxy
    dsimp only [rooted] at h
    rwa [Finset.card_image_of_injective _ hInjective] at h
  have hCentralCard : central.card ≤ 5 := by
    have hCover : central ⊆ leftOutside ∪ rightOutside ∪ middleCommon := by
      intro k hk
      by_cases hLeft : (srcOcc ∅ (oldIndex k)).1.length + (srcOcc ∅ (oldIndex k)).2.1.length ≤
          L.toWord.length
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,
          hLeft⟩))
      by_cases hRight : (srcOcc ∅ (oldIndex k)).2.2.length + (srcOcc ∅ (oldIndex k)).2.1.length
          ≤ R.toWord.length
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk,
          hRight⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hLeft, hRight⟩)
    have h := Finset.card_le_card hCover
    have hUnion := Finset.card_union_le (leftOutside ∪ rightOutside) middleCommon
    have hOuter := Finset.card_union_le leftOutside rightOutside
    omega
  let leftArray := Finset.univ.filter (fun q : Fin 13 => (indices q).val < leftCut)
  let rightArrayInv := Finset.univ.filter (fun q : Fin 13 => (indicesInv q).val < rightCutInv)
  let rightArray := Finset.univ.filter (fun q : Fin 13 => rightCut < (indices q).val)
  have hIndexOrderInv : StrictMono indicesInv := by
    intro x y hxy
    change (indicesInv x).val < (indicesInv y).val
    rw [hIndexInv x, hIndexInv y]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hxy hLabelPeriodInv) _
  have hLeftBounds : leftArray.card ≤ 4 ∧ ∀ q ∈ leftArray,
      (q = 0 ∧ ∃ k, newIndex k = indices q) ∨ ∀ l right, 78 ≤ outCost (indices q) l false
          right := by
    rcases hLeftOutcome with hNoScan | ⟨own', ha', t', g', mask', word', hScan, hOrigin, hEnd⟩
    · have hEmpty : leftArray = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        have hqStart := (Finset.mem_filter.mp hq).2
        have hOrder := hIndexOrder.monotone (show (0 : Fin 13) ≤ q from Nat.zero_le _)
        omega
      refine ⟨?_, ?_⟩
      · rw [hEmpty, Finset.card_empty]
        omega
      · intro q hq
        rw [hEmpty] at hq
        exact False.elim (Finset.notMem_empty q hq)
    · obtain ⟨hCard, hNon, _hSaturation⟩ := prepared_closed_scan_array_le_four
        hm hn hbound (by omega) hcores outRun.family outRun.original_upper outRun.signed
            outRun.tables hScan
        a powerPrefix powerSuffix N hWholePower haPositive hN indices hPositions uᵢ hBodies c
            hRoots
        hFirstInside (by have h := hFirstNear; omega) hLastInside hSharp
        labelPeriod hLabelPeriod hIndex hMove hOrigin leftCut hEnd
      refine ⟨hCard, ?_⟩
      intro q hq
      rcases hNon q (Finset.mem_filter.mp hq).2 with ⟨hzero, hstart⟩ | hLong
      · exact Or.inl ⟨hzero, anchorLeft, Fin.ext hstart.symm⟩
      · exact Or.inr hLong
  have hRightBoundsInv : rightArrayInv.card ≤ 4 ∧ ∀ q ∈ rightArrayInv,
      (q = 0 ∧ ∃ k, newIndex k = indices q.rev) ∨
        ∀ l right, 78 ≤ outCost (indices q.rev) right false l := by
    rcases hRightOutcomeInv with hNoScan | ⟨own', ha', t', g', mask', word', hScan, hOrigin, hEnd⟩
    · have hEmpty : rightArrayInv = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        have hqStart := (Finset.mem_filter.mp hq).2
        have hOrder := hIndexOrderInv.monotone (show (0 : Fin 13) ≤ q from Nat.zero_le _)
        change rightCutInv ≤ (indicesInv 0).val at hNoScan
        omega
      refine ⟨?_, ?_⟩
      · rw [hEmpty, Finset.card_empty]
        omega
      · intro q hq
        rw [hEmpty] at hq
        exact False.elim (Finset.notMem_empty q hq)
    · obtain ⟨hCard, hNon, _hSaturation⟩ := prepared_closed_scan_array_le_four
        hm hn hbound (by omega) hcores hOutputDataInv.family hOutputDataInv.original_upper
            hOutputDataInv.signed hOutputDataInv.tables hScan
        a⁻¹ (FreeGroup.invRev remainingPower) (FreeGroup.invRev powerPrefix) 15 hWordInv
        (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using haPositive)
        (by omega) indicesInv hPositionsInv (FreeGroup.invRev uᵢ) hBodiesInv cInv hRootsInv
        hLeftInv hNearInv hRightInv hSharpInv labelPeriodInv hLabelPeriodInv hIndexInv hMoveInv
        hOrigin rightCutInv hEnd
      refine ⟨hCard, ?_⟩
      intro q hq
      rcases hNon q (Finset.mem_filter.mp hq).2 with ⟨hzero, hstart⟩ | hLong
      · have hEq : indicesInv q = newIndexInv anchorRight.rev := Fin.ext hstart
        have hMap : newIndex anchorRight = indices q.rev := by
          simpa only [indicesInv, newIndexInv, Fin.rev_rev] using congrArg Fin.rev hEq.symm
        exact Or.inl ⟨hzero, anchorRight, hMap⟩
      · right
        intro l right
        simpa only [indicesInv, Fin.rev_rev] using hLong l right
  have hRightRev (q : Fin 13) (hq : q ∈ rightArray) : q.rev ∈ rightArrayInv := by
    have hqCut := (Finset.mem_filter.mp hq).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [indicesInv, Fin.rev_rev]
    have hLaw := hRightCutLaw (indices q)
    omega
  have hRightSubCard : rightArray.card ≤ rightArrayInv.card := by
    apply Finset.card_le_card_of_injOn (fun q : Fin 13 => q.rev)
    · exact hRightRev
    · intro x _ y _ hxy
      simpa only [Fin.rev_rev] using congrArg Fin.rev hxy
  exact combine_the_outer_bounds m n hm hn hbound r hr triangles L R W p q a hnot N hN uᵢ c
    hcores Ns srcOcc srcSigned srcChoice No outLengths outCores
    outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned
    outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost
    outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun Kc
    oldIndex newIndex S₀ hOldOrder hBaseCovered hNewMarginal hMissingNeighbour X₀ Y₀
    hWholePower haPositive hSharp indices hPositions hBodies hRoots hFirstInside hFirstNear
    hLastInside labelPeriod hLabelPeriod hIndex hMove hRows hIndexOrder first last P Qlast
    hFirst hLast hOutputDataInv hAdjacent anchorLeft anchorRight leftCorrection
    rightCorrection bad hBadCard hProcessedNonmarginal leftCut hLeftBoundary hLeftOutcome
    rightCutInv hRightOutcomeInv hWordInv hPositionsInv hBodiesInv hRootsInv hLeftInv
    hNearInv hRightInv hSharpInv labelPeriodInv hLabelPeriodInv hIndexInv hMoveInv
    hSameLabelPeriod hRightCutBound hRightBoundary hCentralCard hIndexOrderInv hLeftBounds
    hRightBoundsInv hRightRev hRightSubCard

private abbrev statement_locate_reflected_scan_result
    (m n : ℕ)
    (hm : 2 ≤ m)
    (hn : Odd n)
    (hbound : 491 ≤ n)
    (r : ℕ)
    (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) × FreeGroup (Fin m) ×
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (B L W q : FreeGroup (Fin m)) (_ : FreeGroup (Fin m))
    (hprev' : ∀ i ≤ r
    + 1 - 1, RankConstructionHypotheses m n i triangles)
    (Ns : ℕ)
    (srcLengths : Fin Ns → ℕ)
    (srcOcc srcSigned : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m
    × Bool) × List (Fin m × Bool))
    (srcCost : Fin Ns → Bool →
    Bool → Bool → ℚ)
    (srcChoice : ℕ → Bool)
    (winnerMask : Finset (Fin Ns))
    (No : ℕ)
    (outLengths : Fin No → ℕ)
    (outCores : Fin No → List (Fin m × Bool))
    (outCoreRoots : Fin No → FreeGroup (Fin m))
    (outWords : Finset (Fin No) → FreeGroup (Fin m))
    (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outLeft outRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool))
    (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSignedLeft outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideCores : Fin No → Bool → List (Fin m × Bool))
    (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m))
    (outCost : Fin No → Bool → Bool → Bool → ℚ)
    (outInteracts : Fin No → Fin No → Prop)
    (outAllowedLeft outAllowedRight : Fin No → Bool → Prop)
    (outMinimum : Fin No → Bool → Bool × Bool)
    (outCorners : Fin No → Bool → Finset (Fin No))
    (outChoice : ℕ → Bool)
    (Kc : ℕ)
    (oldIndex : Fin Kc → Fin Ns)
    (newIndex : Fin Kc → Fin No)
    (frozen : Finset (Fin Ns))
    (mid : RankRephasedScanSource m n (r + 1) Ns)
    (hMidSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) mid.source)
    (baseNew : Finset (Fin No))
    (indices : Fin 13 → Fin No)
    (last : Fin Ns)
    (Qlast : FreeGroup (Fin m))
    : Prop :=
    ∀ (_ : have inverseOcc := fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1);
    have inverseRoot := fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u;
    have mirror := fun T => Finset.image Fin.rev T;
    RankWinnerComparisonDataHypotheses m n (r + 1) No W⁻¹ (fun j => outLengths j.rev)
      (fun j => FreeGroup.invRev (outCores j.rev)) (fun j => inverseRoot (outCores j.rev)
      (outCoreRoots j.rev))
      (fun T => (outWords (mirror T))⁻¹) (fun T j => inverseOcc (outOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outOcc (mirror T) j.rev).2.1 (outRoots (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outRight (mirror T) j.rev)) (fun T j => FreeGroup.invRev
      (outLeft (mirror T) j.rev))
      (fun T j => inverseOcc (outSideOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outSideOcc (mirror T) j.rev).2.1 (outSideRoots (mirror T)
      j.rev))
      (fun T j => inverseOcc (outSigned (mirror T) j.rev))
      (fun T j => inverseRoot (outSigned (mirror T) j.rev).2.1 (outSignedRoots (mirror T)
      j.rev))
      (fun T j => FreeGroup.invRev (outSignedRight (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outSignedLeft (mirror T) j.rev)) (fun j b =>
      FreeGroup.invRev (outSideCores j.rev b))
      (fun j b => inverseRoot (outSideCores j.rev b) (outSideCoreRoots j.rev b)) (fun j l own
      q => outCost j.rev q own l)
      (fun i j => outInteracts i.rev j.rev) (fun j own => outAllowedRight j.rev own) (fun j
      own => outAllowedLeft j.rev own)
      (fun j own => ((outMinimum j.rev own).2, (outMinimum j.rev own).1)) fun j own =>
      Finset.image Fin.rev (outCorners j.rev own)),
    ∀ (_ : ∀ (i j : Fin Ns), (↑i : ℕ) + 1 = (↑j : ℕ) ∨ (↑j : ℕ) + 1 = (↑i : ℕ) ↔ i ⋖ j ∨ j ⋖
      i),
    ∀ (anchorLeft : Fin Kc),
    ∀ (anchorRight : Fin Kc),
    ∀ (_ : oldIndex anchorRight = last),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : B⁻¹ ∈ canonicalWords n (r + 1)),
    ∀ (bad : Finset (Fin Ns)),
    ∀ (_ : bad.card ≤ 2),
    ∀ (_ : ∀ (k : Fin Kc), oldIndex k ∉ bad → newIndex k ∈ baseNew → ∀ (l right : Bool), 78 ≤
      outCost (newIndex k) l false right),
    ∀ (leftCut : ℕ),
    ∀ (_ : leftCut = 0 ∨ ∃ endpoint, (↑(newIndex endpoint) : ℕ) = leftCut),
    ∀ (_ : (Finset.univ.filter (fun k : Fin Kc =>
        leftCut ≤ (newIndex k).val ∧
          (srcOcc ∅ (oldIndex k)).1.length + (srcOcc ∅ (oldIndex k)).2.1.length ≤
            L.toWord.length)).card ≤ 1),
    ∀ (_ : leftCut ≤ (↑(indices 0) : ℕ) ∨
      ∃ own',
        ∃ (ha' : (↑(newIndex anchorLeft) : ℕ) + 1 < No),
          ∃ t' g' mask' word',
            RankCertificationScanWordHypotheses m n (r + 1) No outLengths outWords outSigned
      outSignedRoots
                (↑(newIndex anchorLeft) : ℕ) t' ha' own'
                (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31
      else 0) g' mask' word' ∧
              (↑(newIndex anchorLeft) : ℕ) ≤ (↑(indices 0) : ℕ) ∧ leftCut ≤ (↑(newIndex
      anchorLeft) : ℕ) + t'),
    let inverseOcc : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) := fun x =>
      (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
    let oldIndexInv : Fin Kc → Fin Ns := fun k => (oldIndex k.rev).rev
    let newIndexInv : Fin Kc → Fin No := fun k => (newIndex k.rev).rev
    let winnerMaskInv : Finset (Fin Ns) := Finset.image Fin.rev winnerMask
    let baseNewInv : Finset (Fin No) := Finset.image Fin.rev baseNew
    let frozenInv : Finset (Fin Ns) := Finset.image Fin.rev frozen
    let midInv : RankRephasedScanSource m n (r + 1) Ns := mid.inv hm hn hbound
      (Nat.succ_le_succ hr) hprev' hMidSmall
    ∀ (_ : StrictMono oldIndexInv),
    ∀ (_ : StrictMono newIndexInv),
    ∀ (_ : ∀ (T : Finset (Fin Kc)) (k : Fin Kc),
      inverseOcc (srcSigned (Finset.image Fin.rev (frozenInv ∪ Finset.image oldIndexInv T))
      (oldIndexInv k).rev) =
        inverseOcc (outSigned (Finset.image Fin.rev (baseNewInv ∆ Finset.image newIndexInv T))
      (newIndexInv k).rev)),
    ∀ (_ : ∀ (k : Fin Kc),
      inverseOcc (srcSigned (Finset.image Fin.rev winnerMaskInv) (oldIndexInv k).rev) =
        inverseOcc (outOcc ∅ (newIndexInv k).rev)),
    ∀ (_ : ∀ (k : Fin Kc), oldIndexInv k ∉ frozenInv),
    ∀ (_ : ∀ (j : Fin Ns), srcLengths j.rev = midInv.lengths j),
    ∀ (_ : ∀ (T : Finset (Fin Ns)) (j : Fin Ns),
      inverseOcc (srcSigned (Finset.image Fin.rev T) j.rev) = midInv.signedOcc (frozenInv ∆ T)
      j),
    ∀ (_ : ∀ (i : Fin Ns),
      (∀ (k : Fin Kc), oldIndexInv k ≠ i) → ∃ l q, srcCost i.rev q (if i ∈ frozenInv then true
      else false) l < 78),
    ∀ (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndexInv k ≠ i) → ∃ l q, outCost i.rev q false
      l < 78),
    ∀ (_ : baseNewInv ⊆ Finset.image newIndexInv Finset.univ),
    ∀ (_ : ∀ (i : Fin Ns),
      i ∈ Set.range oldIndexInv ↔
        78 * srcLengths i.rev ≤ (inverseOcc (srcSigned (Finset.image Fin.rev winnerMaskInv)
      i.rev)).2.1.length),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) No W⁻¹ (fun j => outLengths j.rev) (fun j =>
      FreeGroup.invRev (outCores j.rev))
      (fun j => (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (outCores j.rev)
      (outCoreRoots j.rev))
      (fun T => (outWords ((fun T => Finset.image Fin.rev T) T))⁻¹)
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (outOcc ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (outOcc ((fun T => Finset.image
      Fin.rev T) T) j.rev).2.1
          (outRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j => FreeGroup.invRev (outRight ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j => FreeGroup.invRev (outLeft ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (outSideOcc ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (outSideOcc ((fun T =>
      Finset.image Fin.rev T) T) j.rev).2.1
          (outSideRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (outSigned ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (outSigned ((fun T =>
      Finset.image Fin.rev T) T) j.rev).2.1
          (outSignedRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j => FreeGroup.invRev (outSignedRight ((fun T => Finset.image Fin.rev T) T)
      j.rev))
      (fun T j => FreeGroup.invRev (outSignedLeft ((fun T => Finset.image Fin.rev T) T)
      j.rev))
      (fun j b => FreeGroup.invRev (outSideCores j.rev b))
      (fun j b => (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (outSideCores j.rev
      b) (outSideCoreRoots j.rev b))
      (fun j l own q => outCost j.rev q own l) (fun i j => outInteracts i.rev j.rev)
      (fun j own => outAllowedRight j.rev own) (fun j own => outAllowedLeft j.rev own)
      (fun j own => ((outMinimum j.rev own).2, (outMinimum j.rev own).1))
      (fun j own => Finset.image Fin.rev (outCorners j.rev own)) fun k => if k < No then
      outChoice (No - (k + 1)) else false),
    ∀ (_ : (if (↑last.rev : ℕ) < Ns then srcChoice (Ns - ((↑last.rev : ℕ) + 1)) else false) =
      true),
    ∀ (_ : last.rev ∈ winnerMaskInv),
    ∀ (_ : ∀ i ∈ winnerMaskInv, last.rev ≤ i),
    ∀ (_ : Qlast.toWord.length ≤ (srcOcc ∅ last).2.2.length),
    ∀ (_ : q.toWord.length < (outOcc ∅ (indices 12)).2.2.length),
    ∀ (_ : FreeGroup.invRev q.toWord = FreeGroup.invRev Qlast.toWord →
      (↑(newIndexInv anchorRight.rev) : ℕ) ≤ (↑(indices 12).rev : ℕ)),
    False

private abbrev statement_locate_reflected_scan : Prop :=
  ∀ (m : ℕ) (n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r) (triangles
    : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) × FreeGroup (Fin m) ×
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) (_ : ∀ i ≤ r,
    RankConstructionHypotheses m n i triangles) (A : FreeGroup (Fin m)) (B : FreeGroup (Fin m))
    (p₀ : FreeGroup (Fin m)) (q₀ : FreeGroup (Fin m)) (X : FreeGroup (Fin m)) (C : FreeGroup
    (Fin m)) (L : FreeGroup (Fin m)) (Q : FreeGroup (Fin m)) (R : FreeGroup (Fin m)) (U :
    FreeGroup (Fin m)) (V : FreeGroup (Fin m)) (W : FreeGroup (Fin m)) (p : FreeGroup (Fin m))
    (q : FreeGroup (Fin m)) (_ : RankPreparedProductHypotheses m n (r + 1) ((↑n : ℚ) / 2 + 46) A
    B p₀ q₀ X C L Q R U V) (a : FreeGroup (Fin m)) (_ : a ^ n ∉ ⋃ i, ⋃ (_ : i ≤ r + 1), relators
    n i) (N : ℕ) (_ : 15 ≤ N) (uᵢ : List (Fin m × Bool)) (c : FreeGroup (Fin m)) (K : ℕ) (_ : c
    ^ n ∈ relators n (r + 1)) (_ : uᵢ <+: (List.replicate K c.toWord).flatten) (hprev' : ∀ i ≤ r
    + 1 - 1, RankConstructionHypotheses m n i triangles) (_ : ∀ i ≤ r + 1 - 1,
    RankCoreHypotheses m n i triangles) (Ns : ℕ) (srcLengths : Fin Ns → ℕ) (srcCores : Fin Ns →
    List (Fin m × Bool)) (srcCoreRoots : Fin Ns → FreeGroup (Fin m)) (srcWords : Finset (Fin Ns)
    → FreeGroup (Fin m)) (srcOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m
    × Bool) × List (Fin m × Bool)) (srcRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (srcLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcRight : Finset (Fin Ns) → Fin
    Ns → List (Fin m × Bool)) (srcSideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) ×
    List (Fin m × Bool) × List (Fin m × Bool)) (srcSideRoots : Finset (Fin Ns) → Fin Ns →
    FreeGroup (Fin m)) (srcSigned : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m
    × Bool) × List (Fin m × Bool)) (srcSignedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin
    m)) (srcSignedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSignedRight :
    Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSideCores : Fin Ns → Bool → List (Fin m
    × Bool)) (srcSideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (srcCost : Fin Ns → Bool →
    Bool → Bool → ℚ) (srcInteracts : Fin Ns → Fin Ns → Prop) (srcAllowedLeft : Fin Ns → Bool →
    Prop) (srcAllowedRight : Fin Ns → Bool → Prop) (srcMinimum : Fin Ns → Bool → Bool × Bool)
    (srcCorners : Fin Ns → Bool → Finset (Fin Ns)) (srcChoice : ℕ → Bool) (_ :
    RankWinnerRunHypotheses m n (r + 1) Ns C srcLengths srcCores srcCoreRoots srcWords srcOcc
    srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft
    srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts srcAllowedLeft
    srcAllowedRight srcMinimum srcCorners srcChoice),
    let winnerMask : Finset (Fin Ns) := {j | srcChoice (↑j : ℕ) = true}
    ∀ (No : ℕ),
    ∀ (outLengths : Fin No → ℕ),
    ∀ (outCores : Fin No → List (Fin m × Bool)),
    ∀ (outCoreRoots : Fin No → FreeGroup (Fin m)),
    ∀ (outWords : Finset (Fin No) → FreeGroup (Fin m)),
    ∀ (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideCores : Fin No → Bool → List (Fin m × Bool)),
    ∀ (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m)),
    ∀ (outCost : Fin No → Bool → Bool → Bool → ℚ),
    ∀ (outInteracts : Fin No → Fin No → Prop),
    ∀ (outAllowedLeft : Fin No → Bool → Prop),
    ∀ (outAllowedRight : Fin No → Bool → Prop),
    ∀ (outMinimum : Fin No → Bool → Bool × Bool),
    ∀ (outCorners : Fin No → Bool → Finset (Fin No)),
    ∀ (outChoice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores outCoreRoots outWords
      outOcc outRoots outLeft outRight
      outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight
      outSideCores outSideCoreRoots outCost
      outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice),
    ∀ (Kc : ℕ),
    ∀ (oldIndex : Fin Kc → Fin Ns),
    ∀ (newIndex : Fin Kc → Fin No),
    ∀ (frozen : Finset (Fin Ns)),
    ∀ (S₀ : Finset (Fin Kc)),
    ∀ (_ : StrictMono oldIndex),
    ∀ (_ : ∀ (k : Fin Kc), srcLengths (oldIndex k) = outLengths (newIndex k)),
    ∀ (mid : RankRephasedScanSource m n (r + 1) Ns),
    ∀ (hMidSmall : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) mid.source),
    let baseNew : Finset (Fin No) := Finset.image newIndex S₀
    ∀ (_ : baseNew ⊆ Finset.image newIndex Finset.univ),
    ∀ (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndex k ≠ i) → ∃ l q, outCost i l false q <
      78),
    ∀ (_ : ∀ (j : Fin No), (∀ (k : Fin Kc), newIndex k ≠ j) → ∃ k ∈ baseNew, (↑j : ℕ) + 1 =
      (↑k : ℕ) ∨ (↑k : ℕ) + 1 = (↑j : ℕ)),
    ∀ (X₀ : List (Fin m × Bool)),
    ∀ (Y₀ : List (Fin m × Bool)),
    let powerPrefix : List (Fin m × Bool) := p.toWord ++ X₀
    let powerSuffix : List (Fin m × Bool) := Y₀ ++ q.toWord
    ∀ (_ : W.toWord = powerPrefix ++ (List.replicate N a.toWord).flatten ++ powerSuffix),
    ∀ (_ : 0 < a.toWord.length),
    ∀ (_ : uᵢ.length < a.toWord.length + c.toWord.length),
    ∀ (indices : Fin 13 → Fin No),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).1.length = (outOcc ∅ (indices 0)).1.length +
      (↑q : ℕ) * a.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).2.1 = uᵢ),
    ∀ (_ : ∀ (q : Fin 13), outRoots ∅ (indices q) = c),
    ∀ (_ : powerPrefix.length < (outOcc ∅ (indices 0)).1.length),
    ∀ (_ : (outOcc ∅ (indices 0)).1.length ≤ powerPrefix.length + a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + 15 *
      a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + N *
      a.toWord.length),
    ∀ (labelPeriod : ℕ),
    ∀ (_ : 0 < labelPeriod),
    ∀ (_ : ∀ (q : Fin 13), (↑(indices q) : ℕ) = (↑(indices 0) : ℕ) + (↑q : ℕ) * labelPeriod),
    ∀ (_ : ∀ (i : Fin No),
      indices 0 ≤ i →
        i ≤ indices 11 →
          ∃ j : Fin No,
            (↑j : ℕ) = (↑i : ℕ) + labelPeriod ∧
              (outOcc ∅ j).2.1 = (outOcc ∅ i).2.1 ∧
                outRoots ∅ j = outRoots ∅ i ∧
                  outLengths j = outLengths i ∧ (outOcc ∅ j).1.length = (outOcc ∅ i).1.length
      + a.toWord.length),
    ∀ (_ : ∀ (i j : Fin No),
      (↑j : ℕ) = (↑i : ℕ) + labelPeriod →
        (↑(indices 0) : ℕ) + 1 ≤ (↑i : ℕ) →
          (↑i : ℕ) + 1 ≤ (↑(indices 11) : ℕ) → ∀ (l own right : Bool), outCost i l own right =
      outCost j l own right),
    ∀ (_ : StrictMono indices),
    ∀ (D₀ : FreeGroup (Fin m)),
    ∀ (E₀ : FreeGroup (Fin m)),
    ∀ (z₀ : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D₀.toWord),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E₀.toWord),
    ∀ (_ : z₀ = [] ∨ ∃ (b : FreeGroup (Fin m)) (count : ℕ),
      b ^ n ∈ relators n (r + 1) ∧ z₀ <+: (List.replicate count b.toWord).flatten),
    ∀ (_ : C.toWord = L.toWord ++ D₀.toWord ++ z₀ ++ E₀.toWord ++ R.toWord),
    ∀ (first : Fin Ns),
    ∀ (last : Fin Ns),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (Qlast : FreeGroup (Fin m)),
    ∀ (_ : first ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : last ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : q.toWord <:+ Qlast.toWord),
    ∀ (_ : q = R ∨ q = Qlast),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) Ns C⁻¹ (fun j => srcLengths j.rev) (fun j =>
      FreeGroup.invRev (srcCores j.rev))
      (fun j => (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcCores j.rev)
      (srcCoreRoots j.rev))
      (fun T => (srcWords ((fun T => Finset.image Fin.rev T) T))⁻¹)
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (srcOcc ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcOcc ((fun T => Finset.image
      Fin.rev T) T) j.rev).2.1
          (srcRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j => FreeGroup.invRev (srcRight ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j => FreeGroup.invRev (srcLeft ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (srcSideOcc ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcSideOcc ((fun T =>
      Finset.image Fin.rev T) T) j.rev).2.1
          (srcSideRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (srcSigned ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcSigned ((fun T =>
      Finset.image Fin.rev T) T) j.rev).2.1
          (srcSignedRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j => FreeGroup.invRev (srcSignedRight ((fun T => Finset.image Fin.rev T) T)
      j.rev))
      (fun T j => FreeGroup.invRev (srcSignedLeft ((fun T => Finset.image Fin.rev T) T)
      j.rev))
      (fun j b => FreeGroup.invRev (srcSideCores j.rev b))
      (fun j b => (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcSideCores j.rev
      b) (srcSideCoreRoots j.rev b))
      (fun j l own q => srcCost j.rev q own l) (fun i j => srcInteracts i.rev j.rev)
      (fun j own => srcAllowedRight j.rev own) (fun j own => srcAllowedLeft j.rev own)
      (fun j own => ((srcMinimum j.rev own).2, (srcMinimum j.rev own).1))
      (fun j own => Finset.image Fin.rev (srcCorners j.rev own)) fun k => if k < Ns then
      srcChoice (Ns - (k + 1)) else false),
    statement_locate_reflected_scan_result m n hm hn hbound r hr triangles B L W q a hprev' Ns
      srcLengths srcOcc srcSigned srcCost srcChoice winnerMask No outLengths outCores
      outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned
      outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost
      outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice Kc oldIndex
      newIndex frozen mid hMidSmall baseNew indices last Qlast

private theorem locate_reflected_scan : statement_locate_reflected_scan := by
  unfold statement_locate_reflected_scan
  intro m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V W p q hprepared a hnot N
    hN uᵢ c K hrel hperiod hprev' hcores Ns srcLengths srcCores srcCoreRoots srcWords srcOcc
    srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft
    srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts srcAllowedLeft
    srcAllowedRight srcMinimum srcCorners srcChoice srcRun
  classical
  intro winnerMask No outLengths outCores outCoreRoots outWords outOcc outRoots outLeft
    outRight outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight
    outSideCores outSideCoreRoots outCost outInteracts outAllowedLeft outAllowedRight
    outMinimum outCorners outChoice outRun Kc oldIndex newIndex frozen S₀ hOldOrder hPeriods
    mid hMidSmall baseNew hBaseCovered hNewMarginal hMissingNeighbour X₀ Y₀ powerPrefix
    powerSuffix hWholePower haPositive hSharp indices hPositions hBodies hRoots hFirstInside
    hFirstNear hLastFifteen hLastInside labelPeriod hLabelPeriod hIndex hMove hRows
    hIndexOrder D₀ E₀ z₀ hD₀Free hE₀Free hz₀ hShapeWord first last P Qlast hFirst hLast hqQ
    hqCases srcRunInv hOutputDataInv hAdjacent anchorLeft anchorRight hAnchorRight
    leftCorrection rightCorrection hBInv bad hBadCard hProcessedNonmarginal leftCut
    hLeftBoundary hLeftWholeCard hLeftOutcome inverseOcc oldIndexInv newIndexInv winnerMaskInv
    baseNewInv frozenInv midInv hOldOrderInv hNewOrderInv hCubeInv hAtBaseInv hFrozenRangeInv
    hMidLengthsInv hMidMarksInv hOldMarginalInv hNewMarginalInv hBaseCoveredInv hRangeInv
    outRunInv hChoiceLastInv hLastMemInv hLastMinInv hQSourceEnd hRightObserved hOriginIfQ
  let inverseRoot : List (Fin m × Bool) → FreeGroup (Fin m) → FreeGroup (Fin m) := fun u a =>
    (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
  have hAnchorRightInv : oldIndexInv anchorRight.rev = last.rev := by
    simp only [oldIndexInv, Fin.rev_rev, hAnchorRight]
  have hSourceWordInv : C⁻¹.toWord = FreeGroup.invRev R.toWord ++
      (FreeGroup.invRev Q.toWord ++ FreeGroup.invRev L.toWord) := by
    simp only [FreeGroup.toWord_inv, hprepared.word, FreeGroup.invRev_append, List.append_assoc]
  have hInputWordInv : B⁻¹.toWord = FreeGroup.invRev R.toWord ++ (FreeGroup.invRev V.toWord ++
      X.toWord) := by
    simp only [FreeGroup.toWord_inv, hprepared.right, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc]
  obtain ⟨rightCutInv, hRightBoundaryInv, hRightWholeCardInv,
      hRightOutcomeInv⟩ := prepared_actual_left_scan_cut
    (hRun := srcRunInv) (hOtherRun := outRunInv) hm hn hbound hr hprev B⁻¹ hBInv
    (FreeGroup.invRev R.toWord) (FreeGroup.invRev Q.toWord ++ FreeGroup.invRev L.toWord)
    (FreeGroup.invRev V.toWord ++ X.toWord) (FreeGroup.invRev q.toWord) (FreeGroup.invRev
        Qlast.toWord)
    hSourceWordInv hInputWordInv (invRev_isSuffix hqQ)
    (by
      rcases hqCases with h | h
      · exact Or.inl (congrArg (fun x : FreeGroup (Fin m) => FreeGroup.invRev x.toWord) h)
      · exact Or.inr (congrArg (fun x : FreeGroup (Fin m) => FreeGroup.invRev x.toWord) h))
    winnerMaskInv last.rev hLastMemInv hChoiceLastInv hLastMinInv
    (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using hQSourceEnd)
    oldIndexInv newIndexInv baseNewInv hOldOrderInv hNewOrderInv frozenInv hFrozenRangeInv
        hCubeInv
    (fun k => by simpa only [oldIndexInv, newIndexInv, Fin.rev_rev] using hPeriods k.rev)
    hOldMarginalInv hNewMarginalInv hBaseCoveredInv hRangeInv hAtBaseInv midInv hMidLengthsInv
        hMidMarksInv
    anchorRight.rev hAnchorRightInv (indices 12).rev
    (by simpa only [Finset.image_empty, Fin.rev_rev, FreeGroup.invRev_length] using
        hRightObserved)
    hOriginIfQ
  let remainingPower := (List.replicate (N - 15) a.toWord).flatten ++ powerSuffix
  have hPowerSplit : (List.replicate N a.toWord).flatten =
      (List.replicate 15 a.toWord).flatten ++ (List.replicate (N - 15) a.toWord).flatten := by
    conv_lhs => rw [← Nat.add_sub_of_le hN]
    rw [List.replicate_add, List.flatten_append]
  have hWordFifteen : W.toWord = powerPrefix ++ (List.replicate 15 a.toWord).flatten ++
      remainingPower := by
    rw [hWholePower, hPowerSplit]
    simp only [remainingPower, List.append_assoc]
  have hMarksWord (q : Fin 13) : W.toWord =
      (outOcc ∅ (indices q)).1 ++ (outOcc ∅ (indices q)).2.1 ++ (outOcc ∅ (indices q)).2.2 := by
    have hi : indices q ∈ Finset.univ \ (∅ : Finset (Fin No)) := by simp
    exact ((isMaximalRankOccurrence_iff n (r + 1) W _ _ _).mp (by
      simpa only [outRun.family.source] using (outRun.family.stage ∅).maximal (indices q) hi)).2.1
  obtain ⟨hInversePositions, hInverseLeft, hInverseNear, hInverseRight⟩ :=
    prepared_inverse_thirteen_positions W.toWord powerPrefix a.toWord remainingPower uᵢ
      (fun q => outOcc ∅ (indices q)) hWordFifteen hMarksWord hBodies hPositions hFirstInside
          hLastFifteen
  let indicesInv : Fin 13 → Fin No := fun q => (indices q.rev).rev
  have hWordInv : W⁻¹.toWord = FreeGroup.invRev remainingPower ++
      (List.replicate 15 a⁻¹.toWord).flatten ++ FreeGroup.invRev powerPrefix := by
    simp only [FreeGroup.toWord_inv, hWordFifteen, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  obtain ⟨hCInv, hCInvLength, ⟨KInv, hFractionInv⟩, _⟩ :=
    inverse_rank_fractional_period_properties m n hm hn hbound (r + 1) (by omega) hcores
      c hrel uᵢ K hperiod
  let cInv := (FreeGroup.mk uᵢ)⁻¹ * c⁻¹ * FreeGroup.mk uᵢ
  have hZeroRev : (0 : Fin 13).rev = 12 := by apply Fin.ext; rfl
  have hTwelveRev : (12 : Fin 13).rev = 0 := by apply Fin.ext; rfl
  have hPositionsInv (q : Fin 13) :
      (inverseOcc (outOcc ∅ (indicesInv q).rev)).1.length =
        (inverseOcc (outOcc ∅ (indicesInv 0).rev)).1.length + q.val * a⁻¹.toWord.length := by
    simpa only [indicesInv, Fin.rev_rev, hZeroRev, inverseOcc,
      FreeGroup.toWord_inv, FreeGroup.invRev_length] using hInversePositions q
  have hBodiesInv (q : Fin 13) : (inverseOcc (outOcc ∅ (indicesInv q).rev)).2.1 =
      FreeGroup.invRev uᵢ := by
    simp only [indicesInv, Fin.rev_rev, inverseOcc, hBodies q.rev]
  have hRootsInv (q : Fin 13) :
      inverseRoot (outOcc ∅ (indicesInv q).rev).2.1 (outRoots ∅ (indicesInv q).rev) = cInv := by
    simp only [indicesInv, Fin.rev_rev, inverseRoot, hBodies q.rev, hRoots q.rev, cInv]
  have hLeftInv : (FreeGroup.invRev remainingPower).length <
      (inverseOcc (outOcc ∅ (indicesInv 0).rev)).1.length := by
    simpa only [indicesInv, Fin.rev_rev, hZeroRev, inverseOcc, FreeGroup.invRev_length] using
        hInverseLeft
  have hNearInv : (inverseOcc (outOcc ∅ (indicesInv 0).rev)).1.length ≤
      (FreeGroup.invRev remainingPower).length + 3 * a⁻¹.toWord.length := by
    simpa only [indicesInv, Fin.rev_rev, hZeroRev, inverseOcc,
      FreeGroup.toWord_inv, FreeGroup.invRev_length] using hInverseNear
  have hRightInv : (inverseOcc (outOcc ∅ (indicesInv 12).rev)).1.length + (FreeGroup.invRev
      uᵢ).length <
      (FreeGroup.invRev remainingPower).length + 15 * a⁻¹.toWord.length := by
    simpa only [indicesInv, Fin.rev_rev, hTwelveRev, inverseOcc,
      FreeGroup.toWord_inv, FreeGroup.invRev_length] using hInverseRight
  have hSharpInv : (FreeGroup.invRev uᵢ).length < a⁻¹.toWord.length + cInv.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, cInv, hCInvLength] using hSharp
  obtain ⟨labelPeriodInv, hLabelPeriodInv, hIndexInv, hMoveInv, hRowsInv⟩ :=
    prepared_middle_cost_rows_of_thirteen_originals hm hn hbound (by omega) hcores
      hOutputDataInv.family hOutputDataInv.original_upper hOutputDataInv.signed
          hOutputDataInv.tables
      a⁻¹ (FreeGroup.invRev remainingPower) (FreeGroup.invRev powerPrefix) 15 hWordInv
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using haPositive)
      indicesInv hPositionsInv (FreeGroup.invRev uᵢ) hBodiesInv hLeftInv hRightInv
  have hSameLabelPeriod : labelPeriodInv = labelPeriod := by
    have h := hIndexInv (1 : Fin 13)
    have h₁₁ := hIndex (11 : Fin 13)
    have h₁₂ := hIndex (12 : Fin 13)
    change No - ((indices 11).val + 1) = No - ((indices 12).val + 1) + 1 * labelPeriodInv at h
    change (indices 11).val = (indices 0).val + 11 * labelPeriod at h₁₁
    change (indices 12).val = (indices 0).val + 12 * labelPeriod at h₁₂
    have := (indices 12).isLt
    omega
  have hRightCutBound : rightCutInv < No := by
    rcases hRightOutcomeInv with h | ⟨own', ha', t', g', mask', word', hScan, _hOrigin, hEnd⟩
    · have := (indices 12).rev.isLt
      omega
    · have := hScan.end_bound
      omega
  let rightCut := No - (rightCutInv + 1)
  have hRightCutLaw (j : Fin No) : rightCutInv ≤ j.rev.val ↔ j.val ≤ rightCut := by
    change rightCutInv ≤ No - (j.val + 1) ↔ j.val ≤ No - (rightCutInv + 1)
    have := j.isLt
    omega
  have hRightBoundary : rightCut = No - 1 ∨ ∃ k : Fin Kc, (newIndex k).val = rightCut := by
    rcases hRightBoundaryInv with hz | ⟨k, hk⟩
    · exact Or.inl (by simp only [rightCut, hz])
    · apply Or.inr
      refine ⟨k.rev, ?_⟩
      change No - ((newIndex k.rev).val + 1) = rightCutInv at hk
      dsimp only [rightCut]
      have := (newIndex k.rev).isLt
      omega
  let central := Finset.univ.filter (fun k : Fin Kc =>
    leftCut ≤ (newIndex k).val ∧ (newIndex k).val ≤ rightCut)
  let leftOutside := central.filter (fun k =>
    (srcOcc ∅ (oldIndex k)).1.length + (srcOcc ∅ (oldIndex k)).2.1.length ≤ L.toWord.length)
  let rightOutside := central.filter (fun k =>
    (srcOcc ∅ (oldIndex k)).2.2.length + (srcOcc ∅ (oldIndex k)).2.1.length ≤ R.toWord.length)
  let middleCommon := central.filter (fun k =>
    ¬((srcOcc ∅ (oldIndex k)).1.length + (srcOcc ∅ (oldIndex k)).2.1.length ≤ L.toWord.length) ∧
    ¬((srcOcc ∅ (oldIndex k)).2.2.length + (srcOcc ∅ (oldIndex k)).2.1.length ≤ R.toWord.length))
  have hLeftOutsideCard : leftOutside.card ≤ 1 :=
    (Finset.card_le_card (show leftOutside ⊆ _ from by
      intro k hk
      obtain ⟨hk, hWhole⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1,
          hWhole⟩)).trans hLeftWholeCard
  have hRightOutsideCard : rightOutside.card ≤ 1 := by
    let inverseRight := Finset.univ.filter (fun k : Fin Kc =>
      rightCutInv ≤ (newIndexInv k).val ∧
      (srcOcc ∅ (oldIndex k.rev)).2.2.length + (srcOcc ∅ (oldIndex k.rev)).2.1.length ≤
          R.toWord.length)
    have hCard : inverseRight.card ≤ 1 := by
      simpa only [inverseRight, oldIndexInv, Fin.rev_rev, Finset.image_empty,
        FreeGroup.invRev_length] using hRightWholeCardInv
    have hSub : rightOutside.image Fin.rev ⊆ inverseRight := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hj, hWhole⟩ := Finset.mem_filter.mp hj
      have hCut := (Finset.mem_filter.mp hj).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [newIndexInv, Fin.rev_rev] using (hRightCutLaw (newIndex j)).mpr hCut,
        by simpa only [Fin.rev_rev] using hWhole⟩
    have h := (Finset.card_le_card hSub).trans hCard
    rw [Finset.card_image_of_injective _ (by
      intro x y hxy
      simpa only [Fin.rev_rev] using congrArg Fin.rev hxy)] at h
    exact h
  exact bound_the_common_middle m n hm hn hbound r hr triangles C L R W p q a hnot N hN uᵢ c K
    hcores Ns srcLengths srcCores srcCoreRoots srcWords srcOcc
    srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft
    srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts srcAllowedLeft
    srcAllowedRight srcMinimum srcCorners srcChoice srcRun No outLengths outCores
    outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned
    outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost
    outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun Kc
    oldIndex newIndex S₀ hOldOrder hBaseCovered hNewMarginal hMissingNeighbour X₀ Y₀
    hWholePower haPositive hSharp indices hPositions hBodies hRoots hFirstInside hFirstNear
    hLastInside labelPeriod hLabelPeriod hIndex hMove hRows hIndexOrder D₀ E₀ z₀ hD₀Free
    hE₀Free hz₀ hShapeWord first last P Qlast hFirst hLast hOutputDataInv hAdjacent
    anchorLeft anchorRight leftCorrection rightCorrection bad hBadCard hProcessedNonmarginal
    leftCut hLeftBoundary hLeftOutcome rightCutInv hRightOutcomeInv hWordInv hPositionsInv
    hBodiesInv hRootsInv hLeftInv hNearInv hRightInv hSharpInv labelPeriodInv
    hLabelPeriodInv hIndexInv hMoveInv hSameLabelPeriod hRightCutBound hRightCutLaw
    hRightBoundary hLeftOutsideCard hRightOutsideCard

private abbrev statement_align_right_scan_result
    (m : ℕ)
    (n : ℕ)
    (r : ℕ)
    (B : FreeGroup (Fin m))
    (C : FreeGroup
    (Fin m))
    (L : FreeGroup (Fin m))
    (_ : FreeGroup (Fin m))
    (W : FreeGroup (Fin m))
    (_ : FreeGroup (Fin m))
    (_ : FreeGroup (Fin m))
    (_ : FreeGroup (Fin m))
    (_ : ℕ)
    (Ns : ℕ)
    (srcLengths : Fin Ns → ℕ)
    (srcCores : Fin Ns → List (Fin m × Bool))
    (srcCoreRoots : Fin Ns → FreeGroup
    (Fin m))
    (srcWords : Finset (Fin Ns) → FreeGroup (Fin m))
    (srcOcc : Finset (Fin Ns) → Fin Ns
    → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (srcRoots : Finset (Fin
    Ns) → Fin Ns → FreeGroup (Fin m))
    (srcLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (srcRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (srcSideOcc : Finset (Fin Ns) →
    Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (srcSideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m))
    (srcSigned : Finset (Fin Ns) → Fin Ns → List
    (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (srcSignedRoots : Finset (Fin
    Ns) → Fin Ns → FreeGroup (Fin m))
    (srcSignedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m ×
    Bool))
    (srcSignedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (srcSideCores : Fin
    Ns → Bool → List (Fin m × Bool))
    (srcSideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m))
    (srcCost : Fin Ns → Bool → Bool → Bool → ℚ)
    (srcInteracts : Fin Ns → Fin Ns → Prop)
    (srcAllowedLeft : Fin Ns → Bool → Prop)
    (srcAllowedRight : Fin Ns → Bool → Prop)
    (srcMinimum : Fin Ns → Bool → Bool × Bool)
    (srcCorners : Fin Ns → Bool → Finset (Fin Ns))
    (srcChoice : ℕ
    → Bool)
    (winnerMask : Finset (Fin Ns))
    (No : ℕ)
    (outLengths : Fin No → ℕ)
    (outCores : Fin No → List (Fin m × Bool))
    (outCoreRoots : Fin No → FreeGroup (Fin m))
    (outWords : Finset (Fin No) → FreeGroup (Fin m))
    (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool))
    (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool))
    (outSideCores : Fin No → Bool → List (Fin m × Bool))
    (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m))
    (outCost : Fin No → Bool → Bool → Bool → ℚ)
    (outInteracts : Fin No → Fin No → Prop)
    (outAllowedLeft : Fin No → Bool → Prop)
    (outAllowedRight : Fin No → Bool → Prop)
    (outMinimum : Fin No → Bool → Bool × Bool)
    (outCorners : Fin No → Bool → Finset (Fin No))
    (Kc : ℕ)
    (oldIndex : Fin Kc → Fin Ns)
    (newIndex : Fin Kc → Fin No)
    (baseNew : Finset (Fin No))
    (indices : Fin 13 → Fin No)
    (last : Fin Ns)
    (Qlast : FreeGroup (Fin m))
    : Prop :=
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) Ns C⁻¹ (fun j => srcLengths j.rev) (fun j =>
      FreeGroup.invRev (srcCores j.rev))
      (fun j => (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcCores j.rev)
      (srcCoreRoots j.rev))
      (fun T => (srcWords ((fun T => Finset.image Fin.rev T) T))⁻¹)
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (srcOcc ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcOcc ((fun T => Finset.image
      Fin.rev T) T) j.rev).2.1
          (srcRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j => FreeGroup.invRev (srcRight ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j => FreeGroup.invRev (srcLeft ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (srcSideOcc ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcSideOcc ((fun T =>
      Finset.image Fin.rev T) T) j.rev).2.1
          (srcSideRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1))
          (srcSigned ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j =>
        (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcSigned ((fun T =>
      Finset.image Fin.rev T) T) j.rev).2.1
          (srcSignedRoots ((fun T => Finset.image Fin.rev T) T) j.rev))
      (fun T j => FreeGroup.invRev (srcSignedRight ((fun T => Finset.image Fin.rev T) T)
      j.rev))
      (fun T j => FreeGroup.invRev (srcSignedLeft ((fun T => Finset.image Fin.rev T) T)
      j.rev))
      (fun j b => FreeGroup.invRev (srcSideCores j.rev b))
      (fun j b => (fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (srcSideCores j.rev
      b) (srcSideCoreRoots j.rev b))
      (fun j l own q => srcCost j.rev q own l) (fun i j => srcInteracts i.rev j.rev)
      (fun j own => srcAllowedRight j.rev own) (fun j own => srcAllowedLeft j.rev own)
      (fun j own => ((srcMinimum j.rev own).2, (srcMinimum j.rev own).1))
      (fun j own => Finset.image Fin.rev (srcCorners j.rev own)) fun k => if k < Ns then
      srcChoice (Ns - (k + 1)) else false),
    ∀ (_ : have inverseOcc := fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1);
    have inverseRoot := fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u;
    have mirror := fun T => Finset.image Fin.rev T;
    RankWinnerComparisonDataHypotheses m n (r + 1) No W⁻¹ (fun j => outLengths j.rev)
      (fun j => FreeGroup.invRev (outCores j.rev)) (fun j => inverseRoot (outCores j.rev)
      (outCoreRoots j.rev))
      (fun T => (outWords (mirror T))⁻¹) (fun T j => inverseOcc (outOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outOcc (mirror T) j.rev).2.1 (outRoots (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outRight (mirror T) j.rev)) (fun T j => FreeGroup.invRev
      (outLeft (mirror T) j.rev))
      (fun T j => inverseOcc (outSideOcc (mirror T) j.rev))
      (fun T j => inverseRoot (outSideOcc (mirror T) j.rev).2.1 (outSideRoots (mirror T)
      j.rev))
      (fun T j => inverseOcc (outSigned (mirror T) j.rev))
      (fun T j => inverseRoot (outSigned (mirror T) j.rev).2.1 (outSignedRoots (mirror T)
      j.rev))
      (fun T j => FreeGroup.invRev (outSignedRight (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (outSignedLeft (mirror T) j.rev)) (fun j b =>
      FreeGroup.invRev (outSideCores j.rev b))
      (fun j b => inverseRoot (outSideCores j.rev b) (outSideCoreRoots j.rev b)) (fun j l own
      q => outCost j.rev q own l)
      (fun i j => outInteracts i.rev j.rev) (fun j own => outAllowedRight j.rev own) (fun j
      own => outAllowedLeft j.rev own)
      (fun j own => ((outMinimum j.rev own).2, (outMinimum j.rev own).1)) fun j own =>
      Finset.image Fin.rev (outCorners j.rev own)),
    ∀ (_ : ∀ j ∈ winnerMask, j ≤ last),
    ∀ (_ : ∀ (i j : Fin Ns), (↑i : ℕ) + 1 = (↑j : ℕ) ∨ (↑j : ℕ) + 1 = (↑i : ℕ) ↔ i ⋖ j ∨ j ⋖
      i),
    ∀ (anchorLeft : Fin Kc),
    ∀ (anchorRight : Fin Kc),
    ∀ (_ : oldIndex anchorRight = last),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : ∀ (L u R : List (Fin m × Bool)),
      IsMaximalRankOccurrence n (r + 1) (srcWords winnerMask) L u R →
        ∀ (c : FreeGroup (Fin m)) (K : ℕ),
          c ^ n ∈ relators n (r + 1) →
            u <+: (List.replicate K c.toWord).flatten →
              78 * c.toWord.length ≤ u.length →
                Qlast.toWord.length ≤ R.length → (srcSigned winnerMask last).2.2.length ≤
      R.length),
    ∀ (_ : B⁻¹ ∈ canonicalWords n (r + 1)),
    ∀ (_ : ∀ (q : Fin 13),
      IsMaximalRankOccurrence n (r + 1) (srcWords winnerMask) (outOcc ∅ (indices q)).1 (outOcc
      ∅ (indices q)).2.1
        (outOcc ∅ (indices q)).2.2),
    ∀ (bad : Finset (Fin Ns)),
    ∀ (_ : bad.card ≤ 2),
    ∀ (_ : ∀ (k : Fin Kc), oldIndex k ∉ bad → newIndex k ∈ baseNew → ∀ (l right : Bool), 78 ≤
      outCost (newIndex k) l false right),
    ∀ (leftCut : ℕ),
    ∀ (_ : leftCut = 0 ∨ ∃ endpoint, (↑(newIndex endpoint) : ℕ) = leftCut),
    ∀ (_ : (Finset.univ.filter (fun k : Fin Kc =>
        leftCut ≤ (newIndex k).val ∧
          (srcOcc ∅ (oldIndex k)).1.length + (srcOcc ∅ (oldIndex k)).2.1.length ≤
            L.toWord.length)).card ≤ 1),
    ∀ (_ : leftCut ≤ (↑(indices 0) : ℕ) ∨
      ∃ own',
        ∃ (ha' : (↑(newIndex anchorLeft) : ℕ) + 1 < No),
          ∃ t' g' mask' word',
            RankCertificationScanWordHypotheses m n (r + 1) No outLengths outWords outSigned
      outSignedRoots
                (↑(newIndex anchorLeft) : ℕ) t' ha' own'
                (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31
      else 0) g' mask' word' ∧
              (↑(newIndex anchorLeft) : ℕ) ≤ (↑(indices 0) : ℕ) ∧ leftCut ≤ (↑(newIndex
      anchorLeft) : ℕ) + t'),
    False

private abbrev statement_align_right_scan : Prop :=
  ∀ (m : ℕ) (n : ℕ) (_ : 2 ≤ m) (_ : Odd n) (_ : 491 ≤ n) (r : ℕ) (_ : 1 ≤ r) (triangles : ℕ →
    FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup
    (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) (_ : ∀ i ≤ r,
    RankConstructionHypotheses m n i triangles) (A : FreeGroup (Fin m)) (B : FreeGroup (Fin m))
    (p₀ : FreeGroup (Fin m)) (q₀ : FreeGroup (Fin m)) (X : FreeGroup (Fin m)) (C : FreeGroup
    (Fin m)) (L : FreeGroup (Fin m)) (Q : FreeGroup (Fin m)) (R : FreeGroup (Fin m)) (U :
    FreeGroup (Fin m)) (V : FreeGroup (Fin m)) (W : FreeGroup (Fin m)) (p : FreeGroup (Fin m))
    (q : FreeGroup (Fin m)) (_ : RankPreparedProductHypotheses m n (r + 1) ((↑n : ℚ) / 2 + 46) A
    B p₀ q₀ X C L Q R U V) (a : FreeGroup (Fin m)) (_ : a ^ n ∉ ⋃ i, ⋃ (_ : i ≤ r + 1), relators
    n i) (N : ℕ) (_ : 15 ≤ N) (uᵢ : List (Fin m × Bool)) (c : FreeGroup (Fin m)) (K : ℕ) (_ : c
    ^ n ∈ relators n (r + 1)) (_ : uᵢ <+: (List.replicate K c.toWord).flatten) (_ : 78 *
    c.toWord.length ≤ uᵢ.length) (_ : ∀ i ≤ r + 1 - 1, RankConstructionHypotheses m n i
    triangles) (_ : ∀ i ≤ r + 1 - 1, RankCoreHypotheses m n i triangles) (Ns : ℕ) (srcLengths :
    Fin Ns → ℕ) (srcCores : Fin Ns → List (Fin m × Bool)) (srcCoreRoots : Fin Ns → FreeGroup
    (Fin m)) (srcWords : Finset (Fin Ns) → FreeGroup (Fin m)) (srcOcc : Finset (Fin Ns) → Fin Ns
    → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcRoots : Finset (Fin
    Ns) → Fin Ns → FreeGroup (Fin m)) (srcLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (srcRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSideOcc : Finset (Fin Ns) →
    Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcSideRoots :
    Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)) (srcSigned : Finset (Fin Ns) → Fin Ns → List
    (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcSignedRoots : Finset (Fin
    Ns) → Fin Ns → FreeGroup (Fin m)) (srcSignedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m ×
    Bool)) (srcSignedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSideCores : Fin
    Ns → Bool → List (Fin m × Bool)) (srcSideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m))
    (srcCost : Fin Ns → Bool → Bool → Bool → ℚ) (srcInteracts : Fin Ns → Fin Ns → Prop)
    (srcAllowedLeft : Fin Ns → Bool → Prop) (srcAllowedRight : Fin Ns → Bool → Prop) (srcMinimum
    : Fin Ns → Bool → Bool × Bool) (srcCorners : Fin Ns → Bool → Finset (Fin Ns)) (srcChoice : ℕ
    → Bool) (_ : RankWinnerRunHypotheses m n (r + 1) Ns C srcLengths srcCores srcCoreRoots
    srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice),
    let winnerMask : Finset (Fin Ns) := {j | srcChoice (↑j : ℕ) = true}
    ∀ (_ : W ∈ canonicalWords n (r + 1 - 1)),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) W),
    ∀ (No : ℕ),
    ∀ (outLengths : Fin No → ℕ),
    ∀ (outCores : Fin No → List (Fin m × Bool)),
    ∀ (outCoreRoots : Fin No → FreeGroup (Fin m)),
    ∀ (outWords : Finset (Fin No) → FreeGroup (Fin m)),
    ∀ (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideCores : Fin No → Bool → List (Fin m × Bool)),
    ∀ (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m)),
    ∀ (outCost : Fin No → Bool → Bool → Bool → ℚ),
    ∀ (outInteracts : Fin No → Fin No → Prop),
    ∀ (outAllowedLeft : Fin No → Bool → Prop),
    ∀ (outAllowedRight : Fin No → Bool → Prop),
    ∀ (outMinimum : Fin No → Bool → Bool × Bool),
    ∀ (outCorners : Fin No → Bool → Finset (Fin No)),
    ∀ (outChoice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores outCoreRoots outWords
      outOcc outRoots outLeft outRight
      outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight
      outSideCores outSideCoreRoots outCost
      outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice),
    ∀ (Kc : ℕ),
    ∀ (oldIndex : Fin Kc → Fin Ns),
    ∀ (newIndex : Fin Kc → Fin No),
    ∀ (frozen : Finset (Fin Ns)),
    ∀ (S₀ : Finset (Fin Kc)),
    ∀ (_ : StrictMono oldIndex),
    ∀ (_ : StrictMono newIndex),
    ∀ (_ : ∀ (T : Finset (Fin Kc)),
      srcWords (frozen ∪ Finset.image oldIndex T) = outWords (Finset.image newIndex S₀ ∆
      Finset.image newIndex T) ∧
        ∀ (k : Fin Kc),
          srcSigned (frozen ∪ Finset.image oldIndex T) (oldIndex k) =
              outSigned (Finset.image newIndex S₀ ∆ Finset.image newIndex T) (newIndex k) ∧
            srcSignedRoots (frozen ∪ Finset.image oldIndex T) (oldIndex k) =
              outSignedRoots (Finset.image newIndex S₀ ∆ Finset.image newIndex T) (newIndex
      k)),
    ∀ (_ : ∀ (k : Fin Kc), srcLengths (oldIndex k) = outLengths (newIndex k)),
    ∀ (_ : ∀ (i : Fin Ns), i ∈ Set.range oldIndex ↔ 78 * srcLengths i ≤ (srcSigned winnerMask
      i).2.1.length),
    ∀ (mid : RankRephasedScanSource m n (r + 1) Ns),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) mid.source),
    ∀ (_ : ∀ (j : Fin Ns), srcLengths j = mid.lengths j),
    ∀ (_ : ∀ (T : Finset (Fin Ns)),
      srcWords T = mid.words (frozen ∆ T) ∧
        ∀ (j : Fin Ns), srcSigned T j = mid.signedOcc (frozen ∆ T) j ∧ srcSignedRoots T j =
      mid.signedRoots (frozen ∆ T) j),
    let baseNew : Finset (Fin No) := Finset.image newIndex S₀
    ∀ (_ : ∀ (k : Fin Kc), oldIndex k ∉ frozen),
    ∀ (_ : baseNew ⊆ Finset.image newIndex Finset.univ),
    ∀ (_ : ∀ (k : Fin Kc), srcSigned winnerMask (oldIndex k) = outOcc ∅ (newIndex k)),
    ∀ (_ : ∀ (i : Fin Ns), (∀ (k : Fin Kc), oldIndex k ≠ i) → ∃ l q, srcCost i l (if i ∈
      frozen then true else false) q < 78),
    ∀ (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndex k ≠ i) → ∃ l q, outCost i l false q <
      78),
    ∀ (_ : ∀ (j : Fin No), (∀ (k : Fin Kc), newIndex k ≠ j) → ∃ k ∈ baseNew, (↑j : ℕ) + 1 =
      (↑k : ℕ) ∨ (↑k : ℕ) + 1 = (↑j : ℕ)),
    ∀ (X₀ : List (Fin m × Bool)),
    ∀ (Y₀ : List (Fin m × Bool)),
    let powerPrefix : List (Fin m × Bool) := p.toWord ++ X₀
    let powerSuffix : List (Fin m × Bool) := Y₀ ++ q.toWord
    ∀ (_ : W.toWord = powerPrefix ++ (List.replicate N a.toWord).flatten ++ powerSuffix),
    ∀ (_ : 0 < a.toWord.length),
    ∀ (_ : uᵢ.length < a.toWord.length + c.toWord.length),
    ∀ (indices : Fin 13 → Fin No),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).1.length = (outOcc ∅ (indices 0)).1.length +
      (↑q : ℕ) * a.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).2.1 = uᵢ),
    ∀ (_ : ∀ (q : Fin 13), outRoots ∅ (indices q) = c),
    ∀ (_ : powerPrefix.length < (outOcc ∅ (indices 0)).1.length),
    ∀ (_ : (outOcc ∅ (indices 0)).1.length ≤ powerPrefix.length + a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + 15 *
      a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + N *
      a.toWord.length),
    ∀ (labelPeriod : ℕ),
    ∀ (_ : 0 < labelPeriod),
    ∀ (_ : ∀ (q : Fin 13), (↑(indices q) : ℕ) = (↑(indices 0) : ℕ) + (↑q : ℕ) * labelPeriod),
    ∀ (_ : ∀ (i : Fin No),
      indices 0 ≤ i →
        i ≤ indices 11 →
          ∃ j : Fin No,
            (↑j : ℕ) = (↑i : ℕ) + labelPeriod ∧
              (outOcc ∅ j).2.1 = (outOcc ∅ i).2.1 ∧
                outRoots ∅ j = outRoots ∅ i ∧
                  outLengths j = outLengths i ∧ (outOcc ∅ j).1.length = (outOcc ∅ i).1.length
      + a.toWord.length),
    ∀ (_ : ∀ (i j : Fin No),
      (↑j : ℕ) = (↑i : ℕ) + labelPeriod →
        (↑(indices 0) : ℕ) + 1 ≤ (↑i : ℕ) →
          (↑i : ℕ) + 1 ≤ (↑(indices 11) : ℕ) → ∀ (l own right : Bool), outCost i l own right =
      outCost j l own right),
    ∀ (_ : StrictMono indices),
    ∀ (D₀ : FreeGroup (Fin m)),
    ∀ (E₀ : FreeGroup (Fin m)),
    ∀ (z₀ : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D₀.toWord),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E₀.toWord),
    ∀ (_ : z₀ = [] ∨ ∃ (b : FreeGroup (Fin m)) (count : ℕ),
      b ^ n ∈ relators n (r + 1) ∧ z₀ <+: (List.replicate count b.toWord).flatten),
    ∀ (_ : C.toWord = L.toWord ++ D₀.toWord ++ z₀ ++ E₀.toWord ++ R.toWord),
    ∀ (first : Fin Ns),
    ∀ (last : Fin Ns),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (Plast : FreeGroup (Fin m)),
    ∀ (Qlast : FreeGroup (Fin m)),
    ∀ (_ : first ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : last ∈ Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)),
    ∀ (_ : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (srcWords {last})
        (srcOcc ∅ last).1
      (srcOcc ∅ last).2.1 (srcOcc ∅ last).2.2
      (srcRoots ∅ last) Plast Qlast),
    ∀ (_ : q.toWord <:+ Qlast.toWord),
    ∀ (_ : q = R ∨ q = Qlast),
    statement_align_right_scan_result m n r B C L R W q a c K Ns srcLengths srcCores
      srcCoreRoots srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned
      srcSignedRoots srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost
      srcInteracts srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice winnerMask No
      outLengths outCores outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc
      outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight outSideCores
      outSideCoreRoots outCost outInteracts outAllowedLeft outAllowedRight outMinimum outCorners
      Kc oldIndex newIndex baseNew indices last Qlast

private theorem align_right_scan : statement_align_right_scan := by
  unfold statement_align_right_scan
  intro m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V W p q hprepared a hnot N
    hN uᵢ c K hrel hperiod hlong hprev' hcores Ns srcLengths srcCores srcCoreRoots srcWords
    srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice srcRun
  classical
  intro winnerMask hWOld hWMu No outLengths outCores outCoreRoots outWords outOcc outRoots
    outLeft outRight outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft
    outSignedRight outSideCores outSideCoreRoots outCost outInteracts outAllowedLeft
    outAllowedRight outMinimum outCorners outChoice outRun Kc oldIndex newIndex frozen S₀
    hOldOrder hNewOrder hCube hPeriods hRange mid hMidSmall hMidLengths hMidCube baseNew
    hFrozenRange hBaseCovered hAtBase hOldMarginal hNewMarginal hMissingNeighbour X₀ Y₀
    powerPrefix powerSuffix hWholePower haPositive hSharp indices hPositions hBodies hRoots
    hFirstInside hFirstNear hLastFifteen hLastInside labelPeriod hLabelPeriod hIndex hMove
    hRows hIndexOrder D₀ E₀ z₀ hD₀Free hE₀Free hz₀ hShapeWord first last P Plast Qlast hFirst
    hLast hLastBoundary hqQ hqCases srcRunInv hOutputDataInv hLastMax hAdjacent anchorLeft
    anchorRight hAnchorRight leftCorrection rightCorrection hNoAfterLast hBInv hArrayMax bad
    hBadCard hProcessedNonmarginal leftCut hLeftBoundary hLeftWholeCard hLeftOutcome
  let inverseOcc := fun x : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) =>
    (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1, FreeGroup.invRev x.1)
  let inverseRoot := fun (u : List (Fin m × Bool)) (a : FreeGroup (Fin m)) =>
    (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
  let oldIndexInv : Fin Kc → Fin Ns := fun k => (oldIndex k.rev).rev
  let newIndexInv : Fin Kc → Fin No := fun k => (newIndex k.rev).rev
  let winnerMaskInv := winnerMask.image Fin.rev
  let baseNewInv := baseNew.image Fin.rev
  let frozenInv := frozen.image Fin.rev
  let midInv := mid.inv hm hn hbound (Nat.succ_le_succ hr) hprev' hMidSmall
  have hMirror {J : ℕ} (T : Finset (Fin J)) : (T.image Fin.rev).image Fin.rev = T := by
    rw [Finset.image_image]
    simp only [Function.comp_def, Fin.rev_rev, Finset.image_id']
  have hImage {J K : ℕ} (f : Fin J → Fin K) (T : Finset (Fin J)) :
      (T.image (fun k => (f k.rev).rev)).image Fin.rev = (T.image Fin.rev).image f := by
    simp only [Finset.image_image, Function.comp_def, Fin.rev_rev]
  have hOldOrderInv : StrictMono oldIndexInv := by
    intro i j hij
    exact Fin.rev_lt_rev.mpr (hOldOrder (Fin.rev_lt_rev.mpr hij))
  have hNewOrderInv : StrictMono newIndexInv := by
    intro i j hij
    exact Fin.rev_lt_rev.mpr (hNewOrder (Fin.rev_lt_rev.mpr hij))
  have hNewMaskInv (T : Finset (Fin Kc)) :
      (baseNewInv ∆ T.image newIndexInv).image Fin.rev = baseNew ∆ (T.image Fin.rev).image
          newIndex := by
    dsimp only [baseNewInv, newIndexInv]
    rw [Finset.image_symmDiff _ _ Fin.rev_injective, hMirror, hImage]
  have hCubeInv (T : Finset (Fin Kc)) (k : Fin Kc) :
      inverseOcc (srcSigned ((frozenInv ∪ T.image oldIndexInv).image Fin.rev) (oldIndexInv
          k).rev) =
        inverseOcc (outSigned ((baseNewInv ∆ T.image newIndexInv).image Fin.rev) (newIndexInv
            k).rev) := by
    rw [hNewMaskInv T]
    simpa only [oldIndexInv, newIndexInv, frozenInv, Finset.image_union, hMirror, hImage,
        Fin.rev_rev] using
      congrArg inverseOcc (((hCube (T.image Fin.rev)).2 k.rev).1)
  have hAtBaseInv (k : Fin Kc) :
      inverseOcc (srcSigned (winnerMaskInv.image Fin.rev) (oldIndexInv k).rev) =
        inverseOcc (outOcc ∅ (newIndexInv k).rev) := by
    simpa only [winnerMaskInv, hMirror, oldIndexInv, newIndexInv, Fin.rev_rev] using
      congrArg inverseOcc (hAtBase k.rev)
  have hFrozenRangeInv (k : Fin Kc) : oldIndexInv k ∉ frozenInv := by
    intro h
    apply hFrozenRange k.rev
    have hBack := Finset.mem_image_of_mem Fin.rev h
    simpa only [frozenInv, hMirror, oldIndexInv, Fin.rev_rev] using hBack
  have hMidLengthsInv (j : Fin Ns) : srcLengths j.rev = midInv.lengths j := hMidLengths j.rev
  have hMidMarksInv (T : Finset (Fin Ns)) (j : Fin Ns) :
      inverseOcc (srcSigned (T.image Fin.rev) j.rev) = midInv.signedOcc (frozenInv ∆ T) j := by
    change inverseOcc (srcSigned (T.image Fin.rev) j.rev) =
      inverseOcc (mid.signedOcc ((frozenInv ∆ T).image Fin.rev) j.rev)
    rw [Finset.image_symmDiff _ _ Fin.rev_injective]
    simp only [frozenInv, hMirror]
    exact congrArg inverseOcc (((hMidCube (T.image Fin.rev)).2 j.rev).1)
  have hOldMarginalInv (i : Fin Ns) (hi : ∀ k, oldIndexInv k ≠ i) :
      ∃ l q, srcCost i.rev q (if i ∈ frozenInv then true else false) l < 78 := by
    have hMissing (k : Fin Kc) : oldIndex k ≠ i.rev := by
      intro heq
      apply hi k.rev
      simp only [oldIndexInv, Fin.rev_rev, heq, Fin.rev_rev]
    obtain ⟨l, q, h⟩ := hOldMarginal i.rev hMissing
    have hMem : i ∈ frozenInv ↔ i.rev ∈ frozen := by
      calc
        i ∈ frozenInv ↔ i.rev ∈ frozenInv.image Fin.rev :=
          (Fin.rev_injective.mem_finset_image).symm
        _ ↔ i.rev ∈ frozen := by
          change i.rev ∈ (frozen.image Fin.rev).image Fin.rev ↔ i.rev ∈ frozen
          rw [hMirror]
    exact ⟨q, l, by simpa only [hMem] using h⟩
  have hNewMarginalInv (i : Fin No) (hi : ∀ k, newIndexInv k ≠ i) :
      ∃ l q, outCost i.rev q false l < 78 := by
    have hMissing (k : Fin Kc) : newIndex k ≠ i.rev := by
      intro heq
      apply hi k.rev
      simp only [newIndexInv, Fin.rev_rev, heq, Fin.rev_rev]
    obtain ⟨l, q, h⟩ := hNewMarginal i.rev hMissing
    exact ⟨q, l, h⟩
  have hBaseCoveredInv : baseNewInv ⊆ Finset.univ.image newIndexInv := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hBaseCovered hj)
    exact Finset.mem_image.mpr ⟨k.rev, Finset.mem_univ _, by simp only [newIndexInv,
        Fin.rev_rev, hk]⟩
  have hRangeInv (i : Fin Ns) : i ∈ Set.range oldIndexInv ↔
      78 * srcLengths i.rev ≤ (inverseOcc (srcSigned (winnerMaskInv.image Fin.rev)
          i.rev)).2.1.length := by
    have hRangeEq : i ∈ Set.range oldIndexInv ↔ i.rev ∈ Set.range oldIndex := by
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k.rev, by simpa only [oldIndexInv, Fin.rev_rev] using congrArg Fin.rev hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k.rev, by simp only [oldIndexInv, Fin.rev_rev, hk, Fin.rev_rev]⟩
    simpa only [hRangeEq, winnerMaskInv, hMirror, inverseOcc, FreeGroup.invRev_length] using
        hRange i.rev
  have hOutputDecisionInv := rank_winner_profile_decision_inv m n hm hn hbound (r + 1)
    (by omega) triangles hprev' W hWOld hWMu No outLengths outCores outCoreRoots
    outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned outSignedRoots
    outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost outInteracts
    outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun
  have outRunInv := RankWinnerRunHypotheses.mk hOutputDataInv hOutputDecisionInv
  have hChoiceLastInv : (if last.rev.val < Ns then srcChoice (Ns - (last.rev.val + 1)) else
      false) = true := by
    rw [ite_eq_left last.rev.isLt]
    have hRev : Ns - (last.rev.val + 1) = last.val := by
      simpa only [Fin.rev_rev] using (Fin.val_rev last.rev).symm
    rw [hRev]
    exact (Finset.mem_filter.mp hLast).2
  have hLastMemInv : last.rev ∈ winnerMaskInv := Finset.mem_image.mpr ⟨last, hLast, rfl⟩
  have hLastMinInv (i : Fin Ns) (hi : i ∈ winnerMaskInv) : last.rev ≤ i := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Fin.rev_le_rev.mpr (hLastMax j hj)
  have hQSourceEnd : Qlast.toWord.length ≤ (srcOcc ∅ last).2.2.length := by
    obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, _, _, _, _hLeft, hRight, _⟩ := hLastBoundary.diagram
    have h := congrArg List.length hRight
    simp only [List.length_append] at h
    omega
  have hAnchorRightOcc : outOcc ∅ (newIndex anchorRight) = srcSigned winnerMask last := by
    rw [← hAnchorRight]
    exact (hAtBase anchorRight).symm
  have hRightObserved : q.toWord.length < (outOcc ∅ (indices 12)).2.2.length := by
    have hi : indices 12 ∈ Finset.univ \ (∅ : Finset (Fin No)) := by simp
    have hMarkWord := ((isMaximalRankOccurrence_iff n (r + 1) W _ _ _).mp (by
      simpa only [outRun.family.source] using (outRun.family.stage ∅).maximal (indices 12)
          hi)).2.1
    have hMarkLength := congrArg List.length hMarkWord
    have hPowerLength := congrArg List.length hWholePower
    simp only [List.length_append, PowerRemainder.length_flatten_replicate,
      powerSuffix, hBodies 12] at hMarkLength hPowerLength
    omega
  have hOriginIfQ (hqWord : FreeGroup.invRev q.toWord = FreeGroup.invRev Qlast.toWord) :
      (newIndexInv anchorRight.rev).val ≤ (indices 12).rev.val := by
    apply hOutputDataInv.family.ordered.le_iff_le.mp
    simp only [newIndexInv, Finset.image_empty, Fin.rev_rev]
    change (FreeGroup.invRev (outOcc ∅ (newIndex anchorRight)).2.2).length ≤
      (FreeGroup.invRev (outOcc ∅ (indices 12)).2.2).length
    simp only [FreeGroup.invRev_length, hAnchorRightOcc]
    apply hNoAfterLast (outOcc ∅ (indices 12)).1 (outOcc ∅ (indices 12)).2.1
      (outOcc ∅ (indices 12)).2.2 (hArrayMax 12) c K hrel
      (by rw [hBodies 12]; exact hperiod) (by rw [hBodies 12]; exact hlong)
    have hqLength := congrArg List.length hqWord
    simp only [FreeGroup.invRev_length] at hqLength
    omega
  exact locate_reflected_scan m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V W p
    q hprepared a hnot N hN uᵢ c K hrel hperiod
    hprev' hcores Ns srcLengths srcCores srcCoreRoots srcWords
    srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice srcRun No outLengths
    outCores outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots
    outSigned outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots
    outCost outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice
    outRun Kc oldIndex newIndex frozen S₀ hOldOrder hPeriods mid hMidSmall hBaseCovered
    hNewMarginal hMissingNeighbour X₀ Y₀ hWholePower haPositive hSharp indices hPositions
    hBodies hRoots hFirstInside hFirstNear hLastFifteen hLastInside labelPeriod hLabelPeriod
    hIndex hMove hRows hIndexOrder D₀ E₀ z₀ hD₀Free hE₀Free hz₀ hShapeWord first last P
    Qlast hFirst hLast hqQ hqCases srcRunInv hOutputDataInv hAdjacent anchorLeft anchorRight
    hAnchorRight leftCorrection rightCorrection hBInv bad hBadCard hProcessedNonmarginal
    leftCut hLeftBoundary hLeftWholeCard hLeftOutcome hOldOrderInv hNewOrderInv hCubeInv
    hAtBaseInv hFrozenRangeInv hMidLengthsInv hMidMarksInv hOldMarginalInv hNewMarginalInv
    hBaseCoveredInv hRangeInv outRunInv hChoiceLastInv hLastMemInv hLastMinInv hQSourceEnd
    hRightObserved hOriginIfQ

private abbrev statement_contradiction_of_nonempty_winner_boundaries_result
    (m : ℕ)
    (n : ℕ)
    (r : ℕ)
    (triangles : ℕ →
    FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup
    (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (C : FreeGroup
    (Fin m))
    (L : FreeGroup (Fin m))
    (R : FreeGroup (Fin m))
    (p : FreeGroup (Fin m))
    (q : FreeGroup (Fin m))
    (a : FreeGroup (Fin m))
    (Ns : ℕ)
    (srcLengths : Fin Ns → ℕ)
    (srcCores : Fin Ns → List (Fin m × Bool))
    (srcCoreRoots : Fin Ns → FreeGroup (Fin m))
    (srcWords : Finset
    (Fin Ns) → FreeGroup (Fin m))
    (srcOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) ×
    List (Fin m × Bool) × List (Fin m × Bool))
    (srcRoots : Finset (Fin Ns) → Fin Ns → FreeGroup
    (Fin m))
    (srcLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (srcRight : Finset (Fin
    Ns) → Fin Ns → List (Fin m × Bool))
    (srcSideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m ×
    Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (srcSideRoots : Finset (Fin Ns) → Fin Ns
    → FreeGroup (Fin m))
    (srcSigned : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin
    m × Bool) × List (Fin m × Bool))
    (srcSignedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin
    m))
    (srcSignedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (srcSignedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool))
    (srcSideCores : Fin Ns → Bool → List (Fin m
    × Bool))
    (srcSideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m))
    (srcCost : Fin Ns → Bool →
    Bool → Bool → ℚ)
    (srcInteracts : Fin Ns → Fin Ns → Prop)
    (srcAllowedLeft : Fin Ns → Bool →
    Prop)
    (srcAllowedRight : Fin Ns → Bool → Prop)
    (srcMinimum : Fin Ns → Bool → Bool × Bool)
    (srcCorners : Fin Ns → Bool → Finset (Fin Ns))
    (srcChoice : ℕ → Bool)
    (No : ℕ)
    (outLengths : Fin No → ℕ)
    (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool))
    (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m))
    (outCost : Fin No → Bool → Bool → Bool → ℚ)
    (indices : Fin 13 → Fin No)
    : Prop :=
    ∀ (labelPeriod : ℕ),
    ∀ (_ : 0 < labelPeriod),
    ∀ (_ : ∀ (q : Fin 13), (↑(indices q) : ℕ) = (↑(indices 0) : ℕ) + (↑q : ℕ) * labelPeriod),
    ∀ (_ : ∀ (i : Fin No),
      indices 0 ≤ i →
        i ≤ indices 11 →
          ∃ j : Fin No,
            (↑j : ℕ) = (↑i : ℕ) + labelPeriod ∧
              (outOcc ∅ j).2.1 = (outOcc ∅ i).2.1 ∧
                outRoots ∅ j = outRoots ∅ i ∧
                  outLengths j = outLengths i ∧ (outOcc ∅ j).1.length = (outOcc ∅ i).1.length
      + a.toWord.length),
    ∀ (_ : ∀ (i j : Fin No),
      (↑j : ℕ) = (↑i : ℕ) + labelPeriod →
        (↑(indices 0) : ℕ) + 1 ≤ (↑i : ℕ) →
          (↑i : ℕ) + 1 ≤ (↑(indices 11) : ℕ) → ∀ (l own right : Bool), outCost i l own right =
      outCost j l own right),
    ∀ (_ : StrictMono indices),
    ∀ (D₀ : FreeGroup (Fin m)),
    ∀ (E₀ : FreeGroup (Fin m)),
    ∀ (z₀ : List (Fin m × Bool)),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: D₀.toWord),
    ∀ (_ : ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n (r + 1) → ¬(List.replicate 15
      b.toWord).flatten <:+: E₀.toWord),
    ∀ (_ : z₀ = [] ∨ ∃ (b : FreeGroup (Fin m)) (count : ℕ), b ^ n ∈ relators n (r + 1) ∧ z₀
      <+: (List.replicate count b.toWord).flatten),
    ∀ (_ : C.toWord = L.toWord ++ D₀.toWord ++ z₀ ++ E₀.toWord ++ R.toWord),
    ∀ (first : Fin Ns),
    ∀ (last : Fin Ns),
    ∀ (P : FreeGroup (Fin m)),
    ∀ (Qfirst : FreeGroup (Fin m)),
    ∀ (Plast : FreeGroup (Fin m)),
    ∀ (Qlast : FreeGroup (Fin m)),
    ∀ (_ : first ∈ (Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true))),
    ∀ (_ : last ∈ (Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true))),
    ∀ (_ : ∀ k ∈ (Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)), first ≤ k ∧
      k ≤ last),
    ∀ (_ : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (srcWords
      {first}) (srcOcc ∅ first).1 (srcOcc ∅ first).2.1
      (srcOcc ∅ first).2.2 (srcRoots ∅ first) P Qfirst),
    ∀ (_ : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (srcWords
      {last}) (srcOcc ∅ last).1 (srcOcc ∅ last).2.1 (srcOcc ∅ last).2.2
      (srcRoots ∅ last) Plast Qlast),
    ∀ (_ : p.toWord <+: P.toWord),
    ∀ (_ : p = L ∨ p = P),
    ∀ (_ : q.toWord <:+ Qlast.toWord),
    ∀ (_ : q = R ∨ q = Qlast),
    ∀ (_ : have inverseOcc := fun x => (FreeGroup.invRev x.2.2, FreeGroup.invRev x.2.1,
      FreeGroup.invRev x.1);
    have inverseRoot := fun u a => (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u;
    have mirror := fun T => Finset.image Fin.rev T;
    RankWinnerComparisonDataHypotheses m n (r + 1) Ns C⁻¹ (fun j => srcLengths j.rev)
      (fun j => FreeGroup.invRev (srcCores j.rev)) (fun j => inverseRoot (srcCores j.rev)
      (srcCoreRoots j.rev))
      (fun T => (srcWords (mirror T))⁻¹) (fun T j => inverseOcc (srcOcc (mirror T) j.rev))
      (fun T j => inverseRoot (srcOcc (mirror T) j.rev).2.1 (srcRoots (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (srcRight (mirror T) j.rev)) (fun T j => FreeGroup.invRev
      (srcLeft (mirror T) j.rev))
      (fun T j => inverseOcc (srcSideOcc (mirror T) j.rev))
      (fun T j => inverseRoot (srcSideOcc (mirror T) j.rev).2.1 (srcSideRoots (mirror T)
      j.rev))
      (fun T j => inverseOcc (srcSigned (mirror T) j.rev))
      (fun T j => inverseRoot (srcSigned (mirror T) j.rev).2.1 (srcSignedRoots (mirror T)
      j.rev))
      (fun T j => FreeGroup.invRev (srcSignedRight (mirror T) j.rev))
      (fun T j => FreeGroup.invRev (srcSignedLeft (mirror T) j.rev)) (fun j b =>
      FreeGroup.invRev (srcSideCores j.rev b))
      (fun j b => inverseRoot (srcSideCores j.rev b) (srcSideCoreRoots j.rev b)) (fun j l own
      q => srcCost j.rev q own l)
      (fun i j => srcInteracts i.rev j.rev) (fun j own => srcAllowedRight j.rev own) (fun j
      own => srcAllowedLeft j.rev own)
      (fun j own => ((srcMinimum j.rev own).2, (srcMinimum j.rev own).1)) fun j own =>
      Finset.image Fin.rev (srcCorners j.rev own)),
    False

private abbrev statement_contradiction_of_nonempty_winner_boundaries : Prop :=
  ∀ (m : ℕ) (n : ℕ) (_ : 2 ≤ m) (_ : Odd n) (_ : 491 ≤ n) (r : ℕ) (_ : 1 ≤ r) (triangles : ℕ →
    FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup
    (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) (_ : ∀ i ≤ r,
    RankConstructionHypotheses m n i triangles) (A : FreeGroup (Fin m)) (B : FreeGroup (Fin m))
    (p₀ : FreeGroup (Fin m)) (q₀ : FreeGroup (Fin m)) (X : FreeGroup (Fin m)) (C : FreeGroup
    (Fin m)) (L : FreeGroup (Fin m)) (Q : FreeGroup (Fin m)) (R : FreeGroup (Fin m)) (U :
    FreeGroup (Fin m)) (V : FreeGroup (Fin m)) (W : FreeGroup (Fin m)) (p : FreeGroup (Fin m))
    (q : FreeGroup (Fin m)) (_ : A ∈ canonicalWords n (r + 1)) (_ : B ∈ canonicalWords n (r +
    1)) (_ : RankPreparedProductHypotheses m n (r + 1) ((↑n : ℚ) / 2 + 46) A B p₀ q₀ X C L Q R U
    V) (a : FreeGroup (Fin m)) (_ : a ^ n ∉ ⋃ i, ⋃ (_ : i ≤ r + 1), relators n i) (N : ℕ) (_ :
    15 ≤ N) (uᵢ : List (Fin m × Bool)) (c : FreeGroup (Fin m)) (K : ℕ) (_ : c ^ n ∈ relators n
    (r + 1)) (_ : uᵢ <+: (List.replicate K c.toWord).flatten) (_ : 78 * c.toWord.length ≤
    uᵢ.length) (_ : ∀ i ≤ r + 1 - 1, RankConstructionHypotheses m n i triangles) (_ : ∀ i ≤ r +
    1 - 1, RankCoreHypotheses m n i triangles) (Ns : ℕ) (srcLengths : Fin Ns → ℕ) (srcCores :
    Fin Ns → List (Fin m × Bool)) (srcCoreRoots : Fin Ns → FreeGroup (Fin m)) (srcWords : Finset
    (Fin Ns) → FreeGroup (Fin m)) (srcOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) ×
    List (Fin m × Bool) × List (Fin m × Bool)) (srcRoots : Finset (Fin Ns) → Fin Ns → FreeGroup
    (Fin m)) (srcLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcRight : Finset (Fin
    Ns) → Fin Ns → List (Fin m × Bool)) (srcSideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m ×
    Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcSideRoots : Finset (Fin Ns) → Fin Ns
    → FreeGroup (Fin m)) (srcSigned : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin
    m × Bool) × List (Fin m × Bool)) (srcSignedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin
    m)) (srcSignedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSignedRight :
    Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSideCores : Fin Ns → Bool → List (Fin m
    × Bool)) (srcSideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (srcCost : Fin Ns → Bool →
    Bool → Bool → ℚ) (srcInteracts : Fin Ns → Fin Ns → Prop) (srcAllowedLeft : Fin Ns → Bool →
    Prop) (srcAllowedRight : Fin Ns → Bool → Prop) (srcMinimum : Fin Ns → Bool → Bool × Bool)
    (srcCorners : Fin Ns → Bool → Finset (Fin Ns)) (srcChoice : ℕ → Bool) (_ :
    RankWinnerRunHypotheses m n (r + 1) Ns C srcLengths srcCores srcCoreRoots srcWords srcOcc
    srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft
    srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts srcAllowedLeft
    srcAllowedRight srcMinimum srcCorners srcChoice),
    let winnerMask : Finset (Fin Ns) := {j | srcChoice (↑j : ℕ) = true}
    ∀ (_ : W = srcWords winnerMask),
    ∀ (_ : ∀ (j : Fin Ns), srcCost j false false false ≤ (↑n : ℚ) / 2 + 92),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C),
    ∀ (_ : W ∈ canonicalWords n (r + 1 - 1)),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) W),
    ∀ (No : ℕ),
    ∀ (outLengths : Fin No → ℕ),
    ∀ (outCores : Fin No → List (Fin m × Bool)),
    ∀ (outCoreRoots : Fin No → FreeGroup (Fin m)),
    ∀ (outWords : Finset (Fin No) → FreeGroup (Fin m)),
    ∀ (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideCores : Fin No → Bool → List (Fin m × Bool)),
    ∀ (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m)),
    ∀ (outCost : Fin No → Bool → Bool → Bool → ℚ),
    ∀ (outInteracts : Fin No → Fin No → Prop),
    ∀ (outAllowedLeft : Fin No → Bool → Prop),
    ∀ (outAllowedRight : Fin No → Bool → Prop),
    ∀ (outMinimum : Fin No → Bool → Bool × Bool),
    ∀ (outCorners : Fin No → Bool → Finset (Fin No)),
    ∀ (outChoice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores outCoreRoots outWords
      outOcc outRoots outLeft outRight
      outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight
      outSideCores outSideCoreRoots outCost
      outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice),
    ∀ (_ : ∀ (j : Fin Ns), (↑(srcOcc ∅ j).2.1.length : ℚ) / (↑(srcLengths j) : ℚ) = srcCost j
      false false false),
    ∀ (_ : ∀ (i j : Fin Ns), (↑n : ℚ) - 169 < srcCost i false false false → (↑n : ℚ) - 169 <
      srcCost j false false false → i = j),
    ∀ (Kc : ℕ),
    ∀ (oldIndex : Fin Kc → Fin Ns),
    ∀ (newIndex : Fin Kc → Fin No),
    ∀ (frozen : Finset (Fin Ns)),
    ∀ (S₀ : Finset (Fin Kc)),
    ∀ (_ : StrictMono oldIndex),
    ∀ (_ : StrictMono newIndex),
    ∀ (_ : frozen = winnerMask \ Finset.image oldIndex Finset.univ),
    ∀ (_ : ∀ (T : Finset (Fin Kc)),
      srcWords (frozen ∪ Finset.image oldIndex T) = outWords (Finset.image newIndex S₀ ∆
      Finset.image newIndex T) ∧
        ∀ (k : Fin Kc),
          srcSigned (frozen ∪ Finset.image oldIndex T) (oldIndex k) =
              outSigned (Finset.image newIndex S₀ ∆ Finset.image newIndex T) (newIndex k) ∧
            srcSignedRoots (frozen ∪ Finset.image oldIndex T) (oldIndex k) =
              outSignedRoots (Finset.image newIndex S₀ ∆ Finset.image newIndex T) (newIndex
      k)),
    ∀ (_ : ∀ (k : Fin Kc), srcLengths (oldIndex k) = outLengths (newIndex k)),
    ∀ (_ : ∀ (i : Fin Ns), i ∈ Set.range oldIndex ↔ 78 * srcLengths i ≤ (srcSigned winnerMask
      i).2.1.length),
    ∀ (_ : frozen = ∅ ∨ ∃ e, frozen = {e}),
    ∀ (mid : RankRephasedScanSource m n (r + 1) Ns),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) mid.source),
    ∀ (_ : ∀ (j : Fin Ns), srcLengths j = mid.lengths j),
    ∀ (_ : ∀ (T : Finset (Fin Ns)),
      srcWords T = mid.words (frozen ∆ T) ∧
        ∀ (j : Fin Ns), srcSigned T j = mid.signedOcc (frozen ∆ T) j ∧ srcSignedRoots T j =
      mid.signedRoots (frozen ∆ T) j),
    let baseNew : Finset (Fin No) := Finset.image newIndex S₀
    ∀ (_ : ∀ (k : Fin Kc), oldIndex k ∉ frozen),
    ∀ (_ : baseNew ⊆ Finset.image newIndex Finset.univ),
    ∀ (_ : ∀ (k : Fin Kc), srcSigned winnerMask (oldIndex k) = outOcc ∅ (newIndex k)),
    ∀ (_ : ∀ (i : Fin Ns), (∀ (k : Fin Kc), oldIndex k ≠ i) → ∃ l q, srcCost i l (if i ∈
      frozen then true else false) q < 78),
    ∀ (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndex k ≠ i) → ∃ l q, outCost i l false q <
      78),
    ∀ (_ : ∀ (j : Fin No), (∀ (k : Fin Kc), newIndex k ≠ j) → ∃ k ∈ baseNew, (↑j : ℕ) + 1 =
      (↑k : ℕ) ∨ (↑k : ℕ) + 1 = (↑j : ℕ)),
    ∀ (X₀ : List (Fin m × Bool)),
    ∀ (Y₀ : List (Fin m × Bool)),
    let powerPrefix : List (Fin m × Bool) := p.toWord ++ X₀
    let powerSuffix : List (Fin m × Bool) := Y₀ ++ q.toWord
    ∀ (_ : W.toWord = powerPrefix ++ (List.replicate N a.toWord).flatten ++ powerSuffix),
    ∀ (_ : 0 < a.toWord.length),
    ∀ (_ : uᵢ.length < a.toWord.length + c.toWord.length),
    ∀ (indices : Fin 13 → Fin No),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).1.length = (outOcc ∅ (indices 0)).1.length +
      (↑q : ℕ) * a.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).2.1 = uᵢ),
    ∀ (_ : ∀ (q : Fin 13), outRoots ∅ (indices q) = c),
    ∀ (_ : powerPrefix.length < (outOcc ∅ (indices 0)).1.length),
    ∀ (_ : (outOcc ∅ (indices 0)).1.length ≤ powerPrefix.length + a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + 15 *
      a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + N *
      a.toWord.length),
    statement_contradiction_of_nonempty_winner_boundaries_result m n r triangles C L R p q a Ns
      srcLengths srcCores srcCoreRoots srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc
      srcSideRoots srcSigned srcSignedRoots srcSignedLeft srcSignedRight srcSideCores
      srcSideCoreRoots srcCost srcInteracts srcAllowedLeft srcAllowedRight srcMinimum srcCorners
      srcChoice No outLengths outOcc outRoots outCost indices

private theorem contradiction_of_nonempty_winner_boundaries :
    statement_contradiction_of_nonempty_winner_boundaries := by
  unfold statement_contradiction_of_nonempty_winner_boundaries
  intro m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V W p q hA hB hprepared a
    hnot N hN uᵢ c K hrel hperiod hlong hprev' hcores Ns srcLengths srcCores srcCoreRoots
    srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice srcRun
  classical
  intro winnerMask hW hSourceCost hCMu hWOld hWMu No outLengths outCores outCoreRoots outWords
    outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned outSignedRoots
    outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost outInteracts
    outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun hOriginalRow
    hUniqueLarge Kc oldIndex newIndex frozen S₀ hOldOrder hNewOrder hFrozen hCube hPeriods
    hRange hFrozenShape mid hMidSmall hMidLengths hMidCube baseNew hFrozenRange hBaseCovered
    hAtBase hOldMarginal hNewMarginal hMissingNeighbour X₀ Y₀ powerPrefix powerSuffix
    hWholePower haPositive hSharp indices hPositions hBodies hRoots hFirstInside hFirstNear
    hLastFifteen hLastInside labelPeriod hLabelPeriod hIndex hMove hRows hIndexOrder D₀ E₀ z₀
    hD₀Free hE₀Free hz₀ hShapeWord first last P Qfirst Plast Qlast hFirst hLast hExtremes
    hFirstBoundary hLastBoundary hpP hpCases hqQ hqCases hSourceDataInv
  have hSourceDecisionInv := rank_winner_profile_decision_inv m n hm hn hbound (r + 1)
    (by omega) triangles hprev' C hprepared.canonical hCMu Ns srcLengths srcCores srcCoreRoots
    srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice srcRun
  have srcRunInv := RankWinnerRunHypotheses.mk hSourceDataInv hSourceDecisionInv
  have hOutputDataInv := rank_winner_comparison_data_inv m n hm hn hbound (r + 1)
    (by omega) triangles hprev' W hWOld hWMu No outLengths outCores outCoreRoots
    outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned outSignedRoots
    outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost outInteracts
    outAllowedLeft outAllowedRight outMinimum outCorners
        outRun.toRankWinnerComparisonDataHypotheses
  have hFirstMin (j : Fin Ns) (hj : j ∈ winnerMask) : first ≤ j := (hExtremes j hj).1
  have hLastMax (j : Fin Ns) (hj : j ∈ winnerMask) : j ≤ last := (hExtremes j hj).2
  have hAdjacent (i j : Fin Ns) : (i.val + 1 = j.val ∨ j.val + 1 = i.val) ↔ i ⋖ j ∨ j ⋖ i := by
    simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  have hExtreme (j : Fin Ns) (hj : j ∈ winnerMask)
      (hEnd : (∀ i ∈ winnerMask, j ≤ i) ∨ (∀ i ∈ winnerMask, i ≤ j)) :
      78 * srcLengths j ≤ (srcSigned winnerMask j).2.1.length := by
    apply le_of_not_gt
    intro hSmall
    obtain ⟨l, hl, q, hq, hLeft, hRight, _, _⟩ :=
      prepared_ineligible_processed_has_two_effective_neighbours srcRun.signed srcRun.tables
          hAdjacent
        hbound j (hSourceCost j) winnerMask hj hSmall
    rcases hEnd with hMin | hMax
    · exact hLeft.lt.not_ge (hMin l hl)
    · exact hRight.lt.not_ge (hMax q hq)
  obtain ⟨anchorLeft, hAnchorLeft⟩ := (hRange first).mpr (hExtreme first hFirst
      (Or.inl hFirstMin))
  obtain ⟨anchorRight, hAnchorRight⟩ := (hRange last).mpr (hExtreme last hLast (Or.inr
      hLastMax))
  have hAnchorOrder : anchorLeft ≤ anchorRight :=
    hOldOrder.le_iff_le.mp (by rw [hAnchorLeft, hAnchorRight]; exact hFirstMin last hLast)
  obtain ⟨leftCorrection, hLeftCorrection, hLeftFree, hLeftOwnerCut, hNoBeforeFirst⟩ :=
    prepared_first_processed_free_cap hm hn hbound (by omega) hprev'
      srcRun.family srcRun.signed first winnerMask hFirst hFirstMin P Qfirst hFirstBoundary
  obtain ⟨rightCorrection, hRightCorrection, hRightFree, hRightOwnerCut, hNoAfterLast⟩ :=
    prepared_last_processed_free_cap hm hn hbound (by omega) hprev'
      srcRun.family srcRun.signed last winnerMask hLast hLastMax Plast Qlast hLastBoundary
  have hset := rank_canonical_set_succ m n hm hn hbound r hr triangles hprev
  have hBInv : B⁻¹ ∈ canonicalWords n (r + 1) := hset.inv B hB
  have hArrayMax (q : Fin 13) : IsMaximalRankOccurrence n (r + 1) (srcWords winnerMask)
      (outOcc ∅ (indices q)).1 (outOcc ∅ (indices q)).2.1 (outOcc ∅ (indices q)).2.2 := by
    have hi : indices q ∈ Finset.univ \ (∅ : Finset (Fin No)) := by simp
    simpa only [outRun.family.source, hW] using (outRun.family.stage ∅).maximal (indices q) hi
  have hPSourceStart : P.toWord.length ≤ (srcOcc ∅ first).1.length := by
    obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, _, _, _, hLeft, _⟩ := hFirstBoundary.diagram
    have h := congrArg List.length hLeft
    simp only [List.length_append] at h
    omega
  have hAnchorOcc : outOcc ∅ (newIndex anchorLeft) = srcSigned winnerMask first := by
    rw [← hAnchorLeft]
    exact (hAtBase anchorLeft).symm
  obtain ⟨bad, hBadCard, hOutsideBad⟩ : ∃ bad : Finset (Fin Ns), bad.card ≤ 2 ∧
      ∀ k : Fin Kc, oldIndex k ∉ bad →
        ((srcSigned frozen (oldIndex k)).2.1.length : ℚ) / srcLengths (oldIndex k) ≤ (n : ℚ) -
            169 := by
    rcases hFrozenShape with hEmpty | ⟨e, hSingleton⟩
    · let bad := Finset.univ.filter (fun j : Fin Ns => (n : ℚ) - 169 < srcCost j false false
        false)
      have hCard : bad.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro i hi j hj
        exact hUniqueLarge i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      refine ⟨bad, hCard.trans (Nat.le_succ 1), ?_⟩
      intro k hk
      rw [hEmpty, ((srcRun.signed.side ∅ (oldIndex k)).unprocessed (Finset.notMem_empty _)).1,
          hOriginalRow]
      exact le_of_not_gt (fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · let left := Finset.univ.filter (fun j : Fin Ns => j ⋖ e)
      let right := Finset.univ.filter (fun j : Fin Ns => e ⋖ j)
      have hLC : left.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro i hi j hj
        exact (Finset.mem_filter.mp hi).2.unique_left (Finset.mem_filter.mp hj).2
      have hRC : right.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro i hi j hj
        exact (Finset.mem_filter.mp hi).2.unique_right (Finset.mem_filter.mp hj).2
      refine ⟨left ∪ right, (Finset.card_union_le _ _).trans (Nat.add_le_add hLC hRC), ?_⟩
      intro k hk
      have hNE : oldIndex k ≠ e := fun h => hFrozenRange k (hSingleton.symm ▸
          Finset.mem_singleton.mpr h)
      have heFrozen : e ∈ frozen := hSingleton.symm ▸ Finset.mem_singleton_self e
      have heMem := Finset.mem_sdiff.mp (hFrozen ▸ heFrozen)
      have heShort : (srcSigned winnerMask e).2.1.length < 78 * srcLengths e := by
        apply lt_of_not_ge
        intro hLong
        obtain ⟨j, hj⟩ := (hRange e).mpr hLong
        exact heMem.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
      have heLarge := rank_ineligible_processed_original_gt srcRun.tables winnerMask e heMem.1
          heShort false false
      have hFar : ¬(e.val + 1 = (oldIndex k).val ∨ (oldIndex k).val + 1 = e.val) := by
        intro hCover
        rcases (hAdjacent e (oldIndex k)).mp hCover with hRight | hLeft
        · exact hk (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hRight⟩))
        · exact hk (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLeft⟩))
      have hSame := ((srcRun.signed.face ∅ e (Finset.notMem_empty _) (oldIndex k)
          hNE).noninteracting hFar).1
      simp only [Finset.insert_empty] at hSame
      rw [hSingleton, hSame, ((srcRun.signed.side ∅ (oldIndex k)).unprocessed
          (Finset.notMem_empty _)).1,
        hOriginalRow]
      exact le_of_not_gt (fun h => hNE (hUniqueLarge _ _ h heLarge))
  have hProcessedNonmarginal (k : Fin Kc) (hk : oldIndex k ∉ bad) (hj : newIndex k ∈ baseNew) :
      ∀ l right, 78 ≤ outCost (newIndex k) l false right := by
    have hMatch := ((hCube ∅).2 k).1
    simp only [Finset.image_empty, Finset.union_empty, Finset.symmDiff_def, Finset.sdiff_empty,
      Finset.empty_sdiff] at hMatch
    apply rank_certification_original_rows_ge_seventyeight_of_inverse_measure_le outRun.tables
        baseNew (newIndex k) hj
    rw [← hMatch, ← hPeriods k]
    exact hOutsideBad k hk
  have hOriginIfP (hpWord : p.toWord = P.toWord) : (newIndex anchorLeft).val ≤
      (indices 0).val := by
    apply outRun.family.ordered.le_iff_le.mp
    rw [hAnchorOcc]
    apply hNoBeforeFirst (outOcc ∅ (indices 0)).1 (outOcc ∅ (indices 0)).2.1
      (outOcc ∅ (indices 0)).2.2 (hArrayMax 0) c K hrel
      (by rw [hBodies 0]; exact hperiod) (by rw [hBodies 0]; exact hlong)
    have h := hFirstInside
    simp only [powerPrefix, List.length_append, hpWord] at h
    omega
  obtain ⟨leftCut, hLeftBoundary, hLeftWholeCard, hLeftOutcome⟩ := prepared_actual_left_scan_cut
    (hRun := srcRun) (hOtherRun := outRun) hm hn hbound hr hprev
    A hA L.toWord (Q.toWord ++ R.toWord) (U.toWord ++ X.toWord) p.toWord P.toWord
    (by simpa only [List.append_assoc] using hprepared.word)
    (by simpa only [List.append_assoc] using hprepared.left)
    hpP (by rcases hpCases with h | h <;> simp only [h, or_true, true_or])
    winnerMask first hFirst (Finset.mem_filter.mp hFirst).2 hFirstMin hPSourceStart
    oldIndex newIndex baseNew hOldOrder hNewOrder frozen hFrozenRange (fun T k => ((hCube T).2
        k).1)
    hPeriods hOldMarginal hNewMarginal hBaseCovered hRange hAtBase mid hMidLengths
    (fun T k => ((hMidCube T).2 k).1) anchorLeft hAnchorLeft
    (indices 0) (by
      have h := hFirstInside
      simp only [powerPrefix, List.length_append] at h
      omega)
    hOriginIfP
  exact align_right_scan m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V W p q
    hprepared a hnot N hN uᵢ c K hrel hperiod hlong
    hprev' hcores Ns srcLengths srcCores srcCoreRoots srcWords srcOcc
    srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft
    srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts srcAllowedLeft
    srcAllowedRight srcMinimum srcCorners srcChoice srcRun hWOld hWMu No outLengths outCores
    outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned
    outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost
    outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun Kc
    oldIndex newIndex frozen S₀ hOldOrder hNewOrder hCube hPeriods hRange mid hMidSmall
    hMidLengths hMidCube hFrozenRange hBaseCovered hAtBase hOldMarginal hNewMarginal
    hMissingNeighbour X₀ Y₀ hWholePower haPositive hSharp indices hPositions hBodies hRoots
    hFirstInside hFirstNear hLastFifteen hLastInside labelPeriod hLabelPeriod hIndex hMove
    hRows hIndexOrder D₀ E₀ z₀ hD₀Free hE₀Free hz₀ hShapeWord first last P Plast Qlast
    hFirst hLast hLastBoundary hqQ hqCases srcRunInv hOutputDataInv hLastMax hAdjacent
    anchorLeft anchorRight hAnchorRight leftCorrection rightCorrection hNoAfterLast hBInv
    hArrayMax bad hBadCard hProcessedNonmarginal leftCut hLeftBoundary hLeftWholeCard
    hLeftOutcome

private abbrev statement_contradiction_of_label_period : Prop :=
  ∀ (m : ℕ) (n : ℕ) (_ : 2 ≤ m) (_ : Odd n) (_ : 491 ≤ n) (r : ℕ) (_ : 1 ≤ r) (triangles : ℕ →
    FreeGroup (Fin m) → FreeGroup (Fin m) → FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup
    (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) (_ : ∀ i ≤ r,
    RankConstructionHypotheses m n i triangles) (A : FreeGroup (Fin m)) (B : FreeGroup (Fin m))
    (p₀ : FreeGroup (Fin m)) (q₀ : FreeGroup (Fin m)) (X : FreeGroup (Fin m)) (C : FreeGroup
    (Fin m)) (L : FreeGroup (Fin m)) (Q : FreeGroup (Fin m)) (R : FreeGroup (Fin m)) (U :
    FreeGroup (Fin m)) (V : FreeGroup (Fin m)) (W : FreeGroup (Fin m)) (p : FreeGroup (Fin m))
    (q : FreeGroup (Fin m)) (_ : A ∈ canonicalWords n (r + 1)) (_ : B ∈ canonicalWords n (r +
    1)) (_ : RankPreparedProductHypotheses m n (r + 1) ((↑n : ℚ) / 2 + 46) A B p₀ q₀ X C L Q R U
    V) (a : FreeGroup (Fin m)) (_ : a ^ n ∉ ⋃ i, ⋃ (_ : i ≤ r + 1), relators n i) (N : ℕ) (_ :
    15 ≤ N) (uᵢ : List (Fin m × Bool)) (c : FreeGroup (Fin m)) (K : ℕ) (_ : c ^ n ∈ relators n
    (r + 1)) (_ : uᵢ <+: (List.replicate K c.toWord).flatten) (_ : 78 * c.toWord.length ≤
    uᵢ.length) (_ : ∀ i ≤ r + 1 - 1, RankConstructionHypotheses m n i triangles) (_ : ∀ i ≤ r +
    1 - 1, RankCoreHypotheses m n i triangles) (Ns : ℕ) (srcLengths : Fin Ns → ℕ) (srcCores :
    Fin Ns → List (Fin m × Bool)) (srcCoreRoots : Fin Ns → FreeGroup (Fin m)) (srcWords : Finset
    (Fin Ns) → FreeGroup (Fin m)) (srcOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) ×
    List (Fin m × Bool) × List (Fin m × Bool)) (srcRoots : Finset (Fin Ns) → Fin Ns → FreeGroup
    (Fin m)) (srcLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcRight : Finset (Fin
    Ns) → Fin Ns → List (Fin m × Bool)) (srcSideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m ×
    Bool) × List (Fin m × Bool) × List (Fin m × Bool)) (srcSideRoots : Finset (Fin Ns) → Fin Ns
    → FreeGroup (Fin m)) (srcSigned : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin
    m × Bool) × List (Fin m × Bool)) (srcSignedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin
    m)) (srcSignedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSignedRight :
    Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)) (srcSideCores : Fin Ns → Bool → List (Fin m
    × Bool)) (srcSideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)) (srcCost : Fin Ns → Bool →
    Bool → Bool → ℚ) (srcInteracts : Fin Ns → Fin Ns → Prop) (srcAllowedLeft : Fin Ns → Bool →
    Prop) (srcAllowedRight : Fin Ns → Bool → Prop) (srcMinimum : Fin Ns → Bool → Bool × Bool)
    (srcCorners : Fin Ns → Bool → Finset (Fin Ns)) (srcChoice : ℕ → Bool) (_ :
    RankWinnerRunHypotheses m n (r + 1) Ns C srcLengths srcCores srcCoreRoots srcWords srcOcc
    srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft
    srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts srcAllowedLeft
    srcAllowedRight srcMinimum srcCorners srcChoice),
    let winnerMask : Finset (Fin Ns) := {j | srcChoice (↑j : ℕ) = true}
    ∀ (_ : W = srcWords winnerMask),
    ∀ (_ : winnerMask = ∅ ∧ p = L ∧ q = R ∨
      ∃ (i j : Fin Ns) (P Qᵢ Pⱼ Q : FreeGroup (Fin m)),
        i ∈ (Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)) ∧
          j ∈ (Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)) ∧
            (∀ k ∈ (Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)), i ≤ k ∧ k ≤ j) ∧
              RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (srcWords {i})
                  (srcOcc ∅ i).1
      (srcOcc ∅ i).2.1 (srcOcc ∅ i).2.2
                  (srcRoots ∅ i) P Qᵢ ∧
                RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (srcWords
                    {j}) (srcOcc ∅ j).1
      (srcOcc ∅ j).2.1 (srcOcc ∅ j).2.2
                    (srcRoots ∅ j) Pⱼ Q ∧
                  (∀ T ⊆ (Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)), i ∈ T →
                      P.toWord <+: (srcWords
      T).toWord) ∧
                    (∀ T ⊆ (Finset.univ.filter (fun i : Fin Ns => srcChoice i.val = true)), j ∈ T →
                        Q.toWord <:+ (srcWords
      T).toWord) ∧
                      p.toWord <+: L.toWord ∧
                        p.toWord <+: P.toWord ∧
                          (p = L ∨ p = P) ∧ q.toWord <:+ R.toWord ∧ q.toWord <:+ Q.toWord ∧ (q
      = R ∨ q = Q)),
    ∀ (_ : ∀ (j : Fin Ns), srcCost j false false false ≤ (↑n : ℚ) / 2 + 92),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) C),
    ∀ (_ : W ∈ canonicalWords n (r + 1 - 1)),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) W),
    ∀ (No : ℕ),
    ∀ (outLengths : Fin No → ℕ),
    ∀ (outCores : Fin No → List (Fin m × Bool)),
    ∀ (outCoreRoots : Fin No → FreeGroup (Fin m)),
    ∀ (outWords : Finset (Fin No) → FreeGroup (Fin m)),
    ∀ (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideCores : Fin No → Bool → List (Fin m × Bool)),
    ∀ (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m)),
    ∀ (outCost : Fin No → Bool → Bool → Bool → ℚ),
    ∀ (outInteracts : Fin No → Fin No → Prop),
    ∀ (outAllowedLeft : Fin No → Bool → Prop),
    ∀ (outAllowedRight : Fin No → Bool → Prop),
    ∀ (outMinimum : Fin No → Bool → Bool × Bool),
    ∀ (outCorners : Fin No → Bool → Finset (Fin No)),
    ∀ (outChoice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores outCoreRoots outWords
      outOcc outRoots outLeft outRight
      outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight
      outSideCores outSideCoreRoots outCost
      outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice),
    ∀ (_ : ∀ (j : Fin Ns), (↑(srcOcc ∅ j).2.1.length : ℚ) / (↑(srcLengths j) : ℚ) = srcCost j
      false false false),
    ∀ (_ : ∀ (i j : Fin Ns), (↑n : ℚ) - 169 < srcCost i false false false → (↑n : ℚ) - 169 <
      srcCost j false false false → i = j),
    ∀ (Kc : ℕ),
    ∀ (oldIndex : Fin Kc → Fin Ns),
    ∀ (newIndex : Fin Kc → Fin No),
    ∀ (frozen : Finset (Fin Ns)),
    ∀ (S₀ : Finset (Fin Kc)),
    ∀ (_ : StrictMono oldIndex),
    ∀ (_ : StrictMono newIndex),
    ∀ (_ : frozen = winnerMask \ Finset.image oldIndex Finset.univ),
    ∀ (_ : ∀ (T : Finset (Fin Kc)),
      srcWords (frozen ∪ Finset.image oldIndex T) = outWords (Finset.image newIndex S₀ ∆
      Finset.image newIndex T) ∧
        ∀ (k : Fin Kc),
          srcSigned (frozen ∪ Finset.image oldIndex T) (oldIndex k) =
              outSigned (Finset.image newIndex S₀ ∆ Finset.image newIndex T) (newIndex k) ∧
            srcSignedRoots (frozen ∪ Finset.image oldIndex T) (oldIndex k) =
              outSignedRoots (Finset.image newIndex S₀ ∆ Finset.image newIndex T) (newIndex
      k)),
    ∀ (_ : ∀ (k : Fin Kc), srcLengths (oldIndex k) = outLengths (newIndex k)),
    ∀ (_ : ∀ (i : Fin Ns), i ∈ Set.range oldIndex ↔ 78 * srcLengths i ≤ (srcSigned winnerMask
      i).2.1.length),
    ∀ (_ : frozen = ∅ ∨ ∃ e, frozen = {e}),
    ∀ (mid : RankRephasedScanSource m n (r + 1) Ns),
    ∀ (_ : ¬HasLargeRankPower n (r + 1) ((↑n : ℚ) - 123) mid.source),
    ∀ (_ : ∀ (j : Fin Ns), srcLengths j = mid.lengths j),
    ∀ (_ : ∀ (T : Finset (Fin Ns)),
      srcWords T = mid.words (frozen ∆ T) ∧
        ∀ (j : Fin Ns), srcSigned T j = mid.signedOcc (frozen ∆ T) j ∧ srcSignedRoots T j =
      mid.signedRoots (frozen ∆ T) j),
    let baseNew : Finset (Fin No) := Finset.image newIndex S₀
    ∀ (_ : ∀ (k : Fin Kc), oldIndex k ∉ frozen),
    ∀ (_ : baseNew ⊆ Finset.image newIndex Finset.univ),
    ∀ (_ : ∀ (k : Fin Kc), srcSigned winnerMask (oldIndex k) = outOcc ∅ (newIndex k)),
    ∀ (_ : ∀ (i : Fin Ns), (∀ (k : Fin Kc), oldIndex k ≠ i) → ∃ l q, srcCost i l (if i ∈
      frozen then true else false) q < 78),
    ∀ (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndex k ≠ i) → ∃ l q, outCost i l false q <
      78),
    ∀ (_ : ∀ (j : Fin No), (∀ (k : Fin Kc), newIndex k ≠ j) → ∃ k ∈ baseNew, (↑j : ℕ) + 1 =
      (↑k : ℕ) ∨ (↑k : ℕ) + 1 = (↑j : ℕ)),
    ∀ (X₀ : List (Fin m × Bool)),
    ∀ (Y₀ : List (Fin m × Bool)),
    let powerPrefix : List (Fin m × Bool) := p.toWord ++ X₀
    let powerSuffix : List (Fin m × Bool) := Y₀ ++ q.toWord
    ∀ (_ : W.toWord = powerPrefix ++ (List.replicate N a.toWord).flatten ++ powerSuffix),
    ∀ (_ : 0 < a.toWord.length),
    ∀ (_ : uᵢ.length < a.toWord.length + c.toWord.length),
    ∀ (indices : Fin 13 → Fin No),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).1.length = (outOcc ∅ (indices 0)).1.length +
      (↑q : ℕ) * a.toWord.length),
    ∀ (_ : ∀ (q : Fin 13), (outOcc ∅ (indices q)).2.1 = uᵢ),
    ∀ (_ : ∀ (q : Fin 13), outRoots ∅ (indices q) = c),
    ∀ (_ : powerPrefix.length < (outOcc ∅ (indices 0)).1.length),
    ∀ (_ : (outOcc ∅ (indices 0)).1.length ≤ powerPrefix.length + a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + 15 *
      a.toWord.length),
    ∀ (_ : (outOcc ∅ (indices 12)).1.length + uᵢ.length < powerPrefix.length + N *
      a.toWord.length),
    False

private theorem contradiction_of_label_period : statement_contradiction_of_label_period := by
  unfold statement_contradiction_of_label_period
  intro m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R U V W p q hA hB hprepared a
    hnot N hN uᵢ c K hrel hperiod hlong hprev' hcores Ns srcLengths srcCores srcCoreRoots
    srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice srcRun
  classical
  intro winnerMask hW hBoundary hSourceCost hCMu hWOld hWMu No outLengths outCores
    outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned
    outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost
    outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun
    hOriginalRow hUniqueLarge Kc oldIndex newIndex frozen S₀ hOldOrder hNewOrder hFrozen hCube
    hPeriods hRange hFrozenShape mid hMidSmall hMidLengths hMidCube baseNew hFrozenRange
    hBaseCovered hAtBase hOldMarginal hNewMarginal hMissingNeighbour X₀ Y₀ powerPrefix
    powerSuffix hWholePower haPositive hSharp indices hPositions hBodies hRoots hFirstInside
    hFirstNear hLastFifteen hLastInside
  obtain ⟨labelPeriod, hLabelPeriod, hIndex, hMove, hRows⟩ :=
    prepared_middle_cost_rows_of_thirteen_originals hm hn hbound (by omega : 0 < r + 1)
      hcores outRun.family outRun.original_upper outRun.signed outRun.tables a powerPrefix
          powerSuffix N hWholePower
      haPositive indices hPositions uᵢ hBodies hFirstInside hLastInside
  have hIndexOrder : StrictMono indices := by
    intro x y hxy
    change (indices x).val < (indices y).val
    rw [hIndex x, hIndex y]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hxy hLabelPeriod) _
  obtain ⟨D₀, E₀, z₀, hQShape, hD₀Free, hE₀Free, hz₀⟩ := hprepared.middle
  have hShapeWord : C.toWord = L.toWord ++ D₀.toWord ++ z₀ ++ E₀.toWord ++ R.toWord := by
    simpa only [hQShape, List.append_assoc] using hprepared.word
  rcases hBoundary with ⟨hMaskEmpty, hp, hq⟩ | ⟨first, last, P, Qfirst, Plast, Qlast,
      hFirst, hLast, hExtremes, hFirstBoundary, hLastBoundary,
      hPrefixRetained, hSuffixRetained, hpL, hpP, hpCases, hqR, hqQ, hqCases⟩
  · have hWC : W = C := by simpa only [hMaskEmpty, srcRun.family.source] using hW
    let rooted := Finset.univ.image (fun i : Fin 13 => (outOcc ∅ (indices i), outRoots ∅
        (indices i)))
    have hRooted : ∀ x ∈ rooted,
        IsMaximalRankOccurrence n (r + 1) W x.1.1 x.1.2.1 x.1.2.2 ∧
        x.2 ^ n ∈ relators n (r + 1) ∧ ∃ K : ℕ,
          x.1.2.1 <+: (List.replicate K x.2.toWord).flatten ∧
          78 * x.2.toWord.length ≤ x.1.2.1.length := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hi : indices i ∈ Finset.univ \ (∅ : Finset (Fin No)) := by simp
      obtain ⟨Ki, hKi⟩ := (outRun.family.stage ∅).fractional (indices i) hi
      refine ⟨?_, (outRun.family.stage ∅).relator (indices i) hi, Ki, hKi, ?_⟩
      · simpa only [outRun.family.source] using (outRun.family.stage ∅).maximal (indices i) hi
      · rw [(outRun.family.stage ∅).period_length (indices i) hi]
        exact (outRun.family.original_bounds (indices i)).1
    have hPowerLength := congrArg List.length hWholePower
    have hSourceLength := congrArg List.length hprepared.word
    have hQShapeLength := congrArg List.length hQShape
    simp only [List.length_append, PowerRemainder.length_flatten_replicate,
      powerPrefix, powerSuffix, hp, hq] at hPowerLength hSourceLength hQShapeLength
    rw [hWC] at hPowerLength
    have hPositionsInMiddle : ∀ x ∈ rooted,
        L.toWord.length ≤ x.1.1.length + x.1.2.1.length ∧
          x.1.1.length ≤ L.toWord.length + (D₀.toWord ++ z₀ ++ E₀.toWord).length := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hi := i.isLt
      have hPos := hPositions i
      have hPosLast := hPositions (12 : Fin 13)
      have hMul := Nat.mul_le_mul_right a.toWord.length (show i.val ≤ 12 by omega)
      have hBefore := hFirstInside
      have hAfter := hLastInside
      simp only [powerPrefix, List.length_append, hp] at hBefore hAfter
      rw [hBodies i]
      simp only [List.length_append]
      constructor <;> omega
    have hCard := rank_free_periodic_middle_crossing_card_le_three m n hm hn hbound (r + 1)
      (by omega) hcores W L.toWord D₀.toWord z₀ E₀.toWord R.toWord
      (by simpa only [hWC] using hShapeWord) hD₀Free hE₀Free hz₀ rooted hRooted hPositionsInMiddle
    have hInjective : Function.Injective (fun i : Fin 13 => (outOcc ∅ (indices i), outRoots ∅
        (indices i))) := by
      intro i j hij
      apply hIndexOrder.injective
      apply outRun.family.ordered.injective
      exact congrArg (fun x => x.1.1.length) hij
    dsimp only [rooted] at hCard
    rw [Finset.card_image_of_injective _ hInjective, Finset.card_univ, Fintype.card_fin] at hCard
    omega
  · have hSourceDataInv := rank_winner_comparison_data_inv m n hm hn hbound (r + 1)
      (by omega) triangles hprev' C hprepared.canonical hCMu Ns srcLengths srcCores srcCoreRoots
      srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
      srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
      srcAllowedLeft srcAllowedRight srcMinimum srcCorners
          srcRun.toRankWinnerComparisonDataHypotheses
    exact contradiction_of_nonempty_winner_boundaries m n hm hn hbound r hr triangles hprev A
      B p₀ q₀ X C L Q R U V W p q hA hB hprepared a hnot N hN uᵢ c K hrel hperiod hlong hprev'
      hcores Ns srcLengths srcCores srcCoreRoots srcWords srcOcc srcRoots srcLeft srcRight
      srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft srcSignedRight
      srcSideCores srcSideCoreRoots srcCost srcInteracts srcAllowedLeft srcAllowedRight
      srcMinimum srcCorners srcChoice srcRun hW hSourceCost hCMu hWOld hWMu No outLengths
      outCores outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots
      outSigned outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots
      outCost outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice
      outRun hOriginalRow hUniqueLarge Kc oldIndex newIndex frozen S₀ hOldOrder hNewOrder
      hFrozen hCube hPeriods hRange hFrozenShape mid hMidSmall hMidLengths hMidCube
      hFrozenRange hBaseCovered hAtBase hOldMarginal hNewMarginal hMissingNeighbour X₀ Y₀
      hWholePower haPositive hSharp indices hPositions hBodies hRoots hFirstInside hFirstNear
      hLastFifteen hLastInside labelPeriod hLabelPeriod hIndex hMove hRows hIndexOrder D₀ E₀
      z₀ hD₀Free hE₀Free hz₀ hShapeWord first last P Qfirst Plast Qlast hFirst hLast hExtremes
      hFirstBoundary hLastBoundary hpP hpCases hqQ hqCases hSourceDataInv


variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

include hm hn hbound hr hprev in
/-- Direct count from the same prepared source, actual stopping scans, and actual births. -/
theorem rank_product_winner_middle_periodic_shift_count_le_eleven_via_actual_scans
    (_hnormal : RankNormalizationHypotheses m n (r + 1))
    (_hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V W p q M₁ M₂ M₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hwinner : IsRankWinnerOutput n (r + 1) C W)
    (hframe : RankAffectedProductFrameHypotheses (triangles := triangles) m n (r + 1) A B p₀ q₀ X
        C L R W p q M₁ M₂ M₃)
    (_hselected_old : ∃ e₁ e₂ e₃ : FreeGroup (Fin m),
      triangles r A B = (p₀, q₀, X, e₁, e₂, e₃))
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i)) (N : ℕ)
    (hpower : (List.replicate N a.toWord).flatten <:+: M₃.toWord)
    (hcyclic : IsCyclicallyCanonical n r a) (hN : 15 ≤ N)
    (Lᵢ uᵢ Rᵢ : List (Fin m × Bool)) (hL : Lᵢ ≠ []) (hR : Rᵢ ≠ [])
    (hmax : IsMaximalRankOccurrence n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ)
    (c : FreeGroup (Fin m)) (K : ℕ) (hrel : c ^ n ∈ relators n (r + 1))
    (hperiod : uᵢ <+: (List.replicate K c.toWord).flatten)
    (hlong : 78 * c.toWord.length ≤ uᵢ.length)
    (S : Finset ℕ) (_hS : S = ((Finset.range N).filter (fun k =>
      0 < Lᵢ.length % a.toWord.length + k * a.toWord.length ∧
        Lᵢ.length % a.toWord.length + k * a.toWord.length + uᵢ.length <
          N * a.toWord.length))) : S.card ≤ 11 := by
  classical
  exfalso
  have hprev' : ∀ i, i ≤ (r + 1) - 1 → RankConstructionHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hcores : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev' i hi).toRankCoreHypotheses
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  obtain ⟨Ns, srcLengths, srcCores, srcCoreRoots, srcWords, srcOcc, srcRoots,
    srcLeft, srcRight, srcSideOcc, srcSideRoots, srcSigned, srcSignedRoots,
    srcSignedLeft, srcSignedRight, srcSideCores, srcSideCoreRoots, srcCost, srcInteracts,
    srcAllowedLeft, srcAllowedRight, srcMinimum, srcCorners, srcChoice, srcRun, hW, hBoundary⟩ :=
      hframe.affected.run
  let winnerMask := Finset.univ.filter (fun j : Fin Ns => srcChoice j.val = true)
  change W = srcWords winnerMask at hW
  change (winnerMask = ∅ ∧ p = L ∧ q = R) ∨ _ at hBoundary
  have hSourceWide : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 92) (srcWords ∅) := by
    rw [srcRun.family.source]
    have h92 : (46 : ℚ) + 46 = 92 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using congrArg (fun k : ℕ => (k : ℚ))
        (show 46 + 46 = 92 from rfl)
    simpa only [add_assoc, h92] using hprepared.bounded
  have hSourceCost (j : Fin Ns) : srcCost j false false false ≤ (n : ℚ) / 2 + 92 := by
    have hLength := (srcRun.signed.side ∅ j).length_le_of_no_large_rank_power
      (by omega) (by omega) ((n : ℚ) / 2 + 92) hSourceWide
    have hRow : ((srcSigned ∅ j).2.1.length : ℚ) / (srcLengths j : ℚ) = srcCost j false false
        false := by
      simpa using rank_certification_measure_of_choice srcRun.tables (fun _ => false) j
    rw [← hRow]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (srcRun.tables.period_pos j))).mpr hLength
  have hLaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  have hCMu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) C := by
    intro hlarge
    exact hprepared.bounded (hlarge.mono_threshold (by linarith only [hnQ]))
  obtain ⟨hWOld, hWBound, _⟩ := hLaws.output_properties C W hprepared.canonical hCMu hwinner
  have hWMu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) W :=
    fun h => hWBound (h.mono_threshold (by linarith only [hnQ]))
  obtain ⟨Z, hWZ⟩ := hLaws.exists_output W hWOld hWMu
  obtain ⟨_, _, No, outLengths, outCores, outCoreRoots, outWords, outOcc, outRoots,
    outLeft, outRight, outSideOcc, outSideRoots, outSigned, outSignedRoots,
    outSignedLeft, outSignedRight, outSideCores, outSideCoreRoots, outCost, outInteracts,
    outAllowedLeft, outAllowedRight, outMinimum, outCorners, outChoice, outRun, _⟩ :=
      (isRankWinnerOutput_iff n (r + 1) W Z).mp hWZ
  have hStage (j : Fin Ns) : j ∈ Finset.univ \ (∅ : Finset (Fin Ns)) := by
    simp only [Finset.sdiff_empty, Finset.mem_univ]
  have hOriginalRow (j : Fin Ns) :
      ((srcOcc ∅ j).2.1.length : ℚ) / srcLengths j = srcCost j false false false := by
    have hRow := rank_certification_measure_of_mask srcRun.tables ∅ j false false false
      (by simp only [Finset.notMem_empty, Bool.false_eq_true])
      (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
      (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
    rw [((srcRun.signed.side ∅ j).unprocessed (Finset.notMem_empty j)).1] at hRow
    exact hRow
  have hLarge (j : Fin Ns) (hj : (n : ℚ) - 169 < srcCost j false false false) :
      ((n : ℚ) - 169) * (srcRoots ∅ j).toWord.length < ((srcOcc ∅ j).2.1.length : ℚ) := by
    rw [(srcRun.family.stage ∅).period_length j (hStage j)]
    apply (lt_div_iff₀ (Nat.cast_pos.mpr (srcRun.tables.period_pos j))).mp
    rwa [hOriginalRow]
  have hMaxSource (j : Fin Ns) : IsMaximalRankOccurrence n (r + 1) C
      (srcOcc ∅ j).1 (srcOcc ∅ j).2.1 (srcOcc ∅ j).2.2 := by
    simpa only [srcRun.family.source] using (srcRun.family.stage ∅).maximal j (hStage j)
  have hUniqueLarge (i j : Fin Ns)
      (hi : (n : ℚ) - 169 < srcCost i false false false)
      (hj : (n : ℚ) - 169 < srcCost j false false false) : i = j := by
    obtain ⟨I, hI⟩ := (srcRun.family.stage ∅).fractional i (hStage i)
    obtain ⟨J, hJ⟩ := (srcRun.family.stage ∅).fractional j (hStage j)
    have hEq := hprepared.large_marks_eq hm hn hbound (Nat.succ_le_succ hr) hprev' hA hB
      (srcOcc ∅ i).1 (srcOcc ∅ i).2.1 (srcOcc ∅ i).2.2
      (srcOcc ∅ j).1 (srcOcc ∅ j).2.1 (srcOcc ∅ j).2.2
      (hMaxSource i) (hMaxSource j) (srcRoots ∅ i) (srcRoots ∅ j)
      ((srcRun.family.stage ∅).relator i (hStage i)) ((srcRun.family.stage ∅).relator j (hStage j))
      I J hI hJ (hLarge i hi) (hLarge j hj)
    exact srcRun.family.ordered.injective (congrArg List.length hEq.1)
  have hWinnerRows (j : Fin Ns) (hj : j ∈ winnerMask) : ∀ l q, 78 ≤ srcCost j l false q := by
    have hTrue : srcChoice j.val = true := (Finset.mem_filter.mp hj).2
    have hWinner := srcRun.winner j
    rw [hTrue] at hWinner
    exact rank_certification_original_rows_ge_seventyeight_of_true_winner srcRun.tables hbound j
      (srcMinimum j true).1 (srcMinimum j true).2 (srcMinimum j false).1 (srcMinimum j false).2
          hWinner
  obtain ⟨Kc, oldIndex, newIndex, frozen, S₀, hOldOrder, hNewOrder, hFrozen, hS₀, hCube, hPeriods,
      hRange, hOldMarginalAtBase, hActualMissing, hFrozenShape, mid, hMidSmall,
      hMidLengths, hMidCube⟩ :=
    exists_rank_winner_frozen_base_cube_with_missing_labels m n hm hn hbound (r + 1)
      (Nat.succ_le_succ hr) triangles hprev' (hData := srcRun.toRankWinnerComparisonDataHypotheses)
      (hOtherData := outRun.toRankWinnerComparisonDataHypotheses) (base := winnerMask)
      (hforward := hW.symm) (hSourceSmall := hCMu) (hSourceCost := hSourceCost)
      (hUniqueLarge := hUniqueLarge) (hWinnerRows := hWinnerRows)
  let baseNew := S₀.image newIndex
  have hFrozenRange (k : Fin Kc) : oldIndex k ∉ frozen := by
    rw [hFrozen]
    intro hk
    exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_image_of_mem oldIndex (Finset.mem_univ k))
  have hBaseCovered : baseNew ⊆ Finset.univ.image newIndex :=
    Finset.image_subset_image (Finset.subset_univ S₀)
  have hFullMask : frozen ∪ S₀.image oldIndex = winnerMask := by
    rw [hFrozen, hS₀]
    exact Finset.sdiff_union_inter _ _
  have hAtBase (k : Fin Kc) : srcSigned winnerMask (oldIndex k) = outOcc ∅ (newIndex k) := by
    have h := ((hCube S₀).2 k).1
    simp only [hFullMask, Finset.symmDiff_def, Finset.sdiff_self, Finset.union_empty] at h
    exact h.trans (((outRun.signed.side ∅ (newIndex k)).unprocessed (Finset.notMem_empty _)).1)
  have hOldMarginal (i : Fin Ns) (hi : ∀ k, oldIndex k ≠ i) :
      ∃ l q, srcCost i l (if i ∈ frozen then true else false) q < 78 := by
    have hNot : i ∉ Finset.univ.image oldIndex := by
      intro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact hi k hk
    simpa only [hFrozen, Finset.mem_sdiff, hNot, not_false_eq_true, and_true] using
        hOldMarginalAtBase i hi
  have hNewMarginal (i : Fin No) (hi : ∀ k, newIndex k ≠ i) : ∃ l q, outCost i l false q < 78 := by
    have hNot : i ∉ baseNew := by
      intro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hBaseCovered h)
      exact hi k hk
    obtain ⟨l, q, hRow⟩ := outRun.tables.exists_original_row_at_corner baseNew i hNot
    refine ⟨l, q, ?_⟩
    rw [← hRow]
    apply (div_lt_iff₀ (Nat.cast_pos.mpr (outRun.tables.period_pos i))).mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_lt.mpr (hActualMissing i hi) :
        ((outSigned baseNew i).2.1.length : ℚ) < ((78 * outLengths i : ℕ) : ℚ))
  have hMissingNeighbour (j : Fin No) (hNot : ∀ k, newIndex k ≠ j) :
      ∃ k ∈ baseNew, j.val + 1 = k.val ∨ k.val + 1 = j.val := by
    have hj : j ∉ baseNew := by
      intro hj
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hBaseCovered hj)
      exact hNot k hk
    apply prepared_omitted_label_has_processed_neighbour outRun.signed baseNew j hj
    · rw [((outRun.signed.side ∅ j).unprocessed (by simp)).1]
      exact (outRun.family.original_bounds j).1
    · exact hActualMissing j hNot
  obtain ⟨X₀, Y₀, hMiddlePower⟩ := hpower
  let powerPrefix := p.toWord ++ X₀
  let powerSuffix := Y₀ ++ q.toWord
  have hWholePower : W.toWord = powerPrefix ++ (List.replicate N a.toWord).flatten ++ powerSuffix
      := by
    rw [hframe.word, ← hMiddlePower]
    simp only [powerPrefix, powerSuffix, List.append_assoc]
  have haPositive : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun hz => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hUMaxWord := ((isMaximalRankOccurrence_iff n (r + 1) (a ^ N) Lᵢ uᵢ Rᵢ).mp hmax).2.1
  have hUInPower : uᵢ <:+: (List.replicate N a.toWord).flatten := by
    refine ⟨Lᵢ, Rᵢ, ?_⟩
    simpa only [word_pow_of_cyclicallyReduced a hcyclic.cyclicallyReduced] using hUMaxWord.symm
  have hSharp := new_relator_overlap_lt_sum_of_periods m n hm hn hbound (r + 1)
    (by omega) hcores a c ha hcyclic.cyclicallyReduced hnot hrel N K uᵢ hUInPower hperiod.isInfix
  have hShort : uᵢ.length < 2 * a.toWord.length := by omega
  obtain ⟨indices, hPositions, hBodies, hRoots, hLengths, hFirstInside, hFirstNear, hLastFifteen⟩ :=
    prepared_thirteen_positioned_originals hm hn hbound hcores outRun.family
      a powerPrefix powerSuffix N hWholePower haPositive hcyclic.cyclicallyReduced
      hN Lᵢ uᵢ Rᵢ hL hR hmax hShort c K hrel hperiod hlong
  have hLastInside : (outOcc ∅ (indices 12)).1.length + uᵢ.length <
      powerPrefix.length + N * a.toWord.length :=
    hLastFifteen.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) _)
  exact contradiction_of_label_period m n hm hn hbound r hr triangles hprev A B p₀ q₀ X C L Q R
    U V W p q hA hB hprepared a hnot N hN uᵢ c K hrel hperiod hlong
    hprev' hcores Ns srcLengths srcCores srcCoreRoots
    srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice srcRun hW hBoundary
    hSourceCost hCMu hWOld hWMu No outLengths outCores outCoreRoots outWords outOcc outRoots
    outLeft outRight outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft
    outSignedRight outSideCores outSideCoreRoots outCost outInteracts outAllowedLeft
    outAllowedRight outMinimum outCorners outChoice outRun hOriginalRow hUniqueLarge Kc
    oldIndex newIndex frozen S₀ hOldOrder hNewOrder hFrozen hCube hPeriods hRange hFrozenShape
    mid hMidSmall hMidLengths hMidCube hFrozenRange hBaseCovered hAtBase hOldMarginal
    hNewMarginal hMissingNeighbour X₀ Y₀ hWholePower haPositive hSharp indices hPositions
    hBodies hRoots hFirstInside hFirstNear hLastFifteen hLastInside

section

namespace rank_prefix_winner_middle_periodic_shift_count_le_eleven_via_actual_scan

variable
    (_hnormal : RankNormalizationHypotheses m n (r + 1))
    (_hproducts : RankProductGeometryHypotheses m n (r + 1) triangles)
    (hset : RankCanonicalSetHypotheses m n (r + 1))
    (A a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n (r + 1) (rankCanonicalForm n r a) W)
    (hframe : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (b : FreeGroup (Fin m)) (hb : IsPrimitive b)
    (hnot : b ^ n ∉ (⋃ i ≤ r + 1, relators n i)) (N : ℕ)
    (hpower : (List.replicate N b.toWord).flatten <:+: M₃.toWord)
    (hcyclic : IsCyclicallyCanonical n r b) (hN : 15 ≤ N)
    (Lᵢ uᵢ Rᵢ : List (Fin m × Bool)) (hL : Lᵢ ≠ []) (hR : Rᵢ ≠ [])
    (hmax : IsMaximalRankOccurrence n (r + 1) (b ^ N) Lᵢ uᵢ Rᵢ)
    (c : FreeGroup (Fin m)) (K : ℕ) (hrel : c ^ n ∈ relators n (r + 1))
    (hperiod : uᵢ <+: (List.replicate K c.toWord).flatten)
    (hlong : 78 * c.toWord.length ≤ uᵢ.length)
    (S : Finset ℕ) (hS : S = ((Finset.range N).filter (fun k =>
      0 < Lᵢ.length % b.toWord.length + k * b.toWord.length ∧
        Lᵢ.length % b.toWord.length + k * b.toWord.length + uᵢ.length <
          N * b.toWord.length)))

private abbrev ClosedPrefixScanConstraints : Prop :=
    let C : FreeGroup (Fin m) := rankCanonicalForm n r a
    ∀ (_ : ∀ i ≤ r + 1 - 1, RankCoreHypotheses m n i triangles),
    ∀ (Ns : ℕ),
    ∀ (srcLengths : Fin Ns → ℕ),
    ∀ (srcCores : Fin Ns → List (Fin m × Bool)),
    ∀ (srcCoreRoots : Fin Ns → FreeGroup (Fin m)),
    ∀ (srcWords : Finset (Fin Ns) → FreeGroup (Fin m)),
    ∀ (srcOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (srcRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)),
    ∀ (srcLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)),
    ∀ (srcRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)),
    ∀ (srcSideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (srcSideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)),
    ∀ (srcSigned : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (srcSignedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)),
    ∀ (srcSignedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)),
    ∀ (srcSignedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)),
    ∀ (srcSideCores : Fin Ns → Bool → List (Fin m × Bool)),
    ∀ (srcSideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)),
    ∀ (srcCost : Fin Ns → Bool → Bool → Bool → ℚ),
    ∀ (srcInteracts : Fin Ns → Fin Ns → Prop),
    ∀ (srcAllowedLeft : Fin Ns → Bool → Prop),
    ∀ (srcAllowedRight : Fin Ns → Bool → Prop),
    ∀ (srcMinimum : Fin Ns → Bool → Bool × Bool),
    ∀ (srcCorners : Fin Ns → Bool → Finset (Fin Ns)),
    ∀ (srcChoice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) Ns C srcLengths srcCores srcCoreRoots srcWords
      srcOcc srcRoots srcLeft srcRight
      srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft srcSignedRight
      srcSideCores srcSideCoreRoots srcCost
      srcInteracts srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice),
    let winnerMask : Finset (Fin Ns) := {j | srcChoice (↑j : ℕ) = true}
    ∀ (hNonempty : winnerMask.Nonempty),
    let first : Fin Ns := winnerMask.min' hNonempty
    ∀ (No : ℕ),
    ∀ (outLengths : Fin No → ℕ),
    ∀ (outCores : Fin No → List (Fin m × Bool)),
    ∀ (outCoreRoots : Fin No → FreeGroup (Fin m)),
    ∀ (outWords : Finset (Fin No) → FreeGroup (Fin m)),
    ∀ (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideCores : Fin No → Bool → List (Fin m × Bool)),
    ∀ (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m)),
    ∀ (outCost : Fin No → Bool → Bool → Bool → ℚ),
    ∀ (outInteracts : Fin No → Fin No → Prop),
    ∀ (outAllowedLeft : Fin No → Bool → Prop),
    ∀ (outAllowedRight : Fin No → Bool → Prop),
    ∀ (outMinimum : Fin No → Bool → Bool × Bool),
    ∀ (outCorners : Fin No → Bool → Finset (Fin No)),
    ∀ (outChoice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores outCoreRoots outWords
      outOcc outRoots outLeft outRight
      outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight
      outSideCores outSideCoreRoots outCost
      outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice),
    ∀ (Kc : ℕ),
    ∀ (oldIndex : Fin Kc → Fin Ns),
    ∀ (newIndex : Fin Kc → Fin No),
    ∀ (baseNew : Finset (Fin No)),
    ∀ (_ : StrictMono oldIndex),
    ∀ (_ : StrictMono newIndex),
    ∀ (_ : ∀ (T : Finset (Fin Kc)),
      srcWords (Finset.image oldIndex T) = outWords (baseNew ∆ Finset.image newIndex T) ∧
        ∀ (k : Fin Kc),
          srcSigned (Finset.image oldIndex T) (oldIndex k) = outSigned (baseNew ∆ Finset.image
      newIndex T) (newIndex k) ∧
            srcSignedRoots (Finset.image oldIndex T) (oldIndex k) =
              outSignedRoots (baseNew ∆ Finset.image newIndex T) (newIndex k)),
    ∀ (_ : ∀ (k : Fin Kc), srcLengths (oldIndex k) = outLengths (newIndex k)),
    ∀ (_ : ∀ (i : Fin Ns), (∀ (k : Fin Kc), oldIndex k ≠ i) → ∃ l q, srcCost i l false q <
      78),
    ∀ (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndex k ≠ i) → ∃ l q, outCost i l false q <
      78),
    ∀ (_ : ∀ (i : Fin Ns), i ∈ Set.range oldIndex ↔ 78 * srcLengths i ≤ (srcSigned winnerMask
      i).2.1.length),
    ∀ (_ : baseNew ⊆ Finset.image newIndex Finset.univ),
    ∀ (anchor : Fin Kc),
    ∀ (_ : oldIndex anchor = first),
    ∀ (_ : ∀ (endpoint : Fin Kc),
      (∀ (k : Fin Kc), endpoint < k → (↑(oldIndex k) : ℕ) = Ns - 1) → No ≤ (↑(newIndex
      endpoint) : ℕ) + 5),
    ∀ (X₀ : List (Fin m × Bool)),
    ∀ (Y₀ : List (Fin m × Bool)),
    let powerPrefix : List (Fin m × Bool) := p.toWord ++ X₀
    ∀ (_ : W.toWord = powerPrefix ++ (List.replicate N b.toWord).flatten ++ Y₀),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : List (Fin m × Bool)),
    ∀ (_ : (outOcc ∅ (newIndex anchor)).1.length ≤ powerPrefix.length + 2 * b.toWord.length),
    let phase : ℕ := Lᵢ.length % b.toWord.length
    ∀ (_ : phase < b.toWord.length),
    ∀ (_ : ∀ k ∈ S,
      k < N ∧
        0 < phase + k * b.toWord.length ∧
          phase + k * b.toWord.length + uᵢ.length < N * b.toWord.length ∧
            ∃ j, (outOcc ∅ j).2.1 = uᵢ ∧ (outOcc ∅ j).1.length = powerPrefix.length + phase +
      k * b.toWord.length),
    ∀ (_ : (∀ (k : Fin Kc), anchor < k → (↑(oldIndex k) : ℕ) = Ns - 1) → S.card ≤ 11),
    ∀ (_ : ¬Ns ≤ (↑first : ℕ) + 2),
    ∀ (_ : 3 ≤ Ns),
    let owner : Fin Ns := ⟨Ns - 2, (by omega)⟩
    ∀ (hFirstBefore : first < owner),
    ∀ (hKN : (↑owner : ℕ) + 1 ≤ Ns),
    ∀ (_ : Fin.castLE hKN (Fin.last (↑owner : ℕ)) = owner),
    let earlier : Fin (↑owner : ℕ) := ⟨(↑first : ℕ), hFirstBefore⟩
    ∀ (own : Bool),
    ∀ (hStart : (↑earlier : ℕ) + 1 < Ns),
    ∀ (t : ℕ),
    ∀ (gChoice : ℕ → Bool),
    ∀ (scanMask : Finset (Fin Ns)),
    ∀ (scanWord : FreeGroup (Fin m)),
    ∀ (hScan : RankCertificationScanWordHypotheses m n (r + 1) Ns srcLengths srcWords srcSigned
      srcSignedRoots (↑earlier : ℕ) t hStart
      own (fun q => (↑(n / 2) : ℚ) + 46 + if rankCertificationSequence q = true then 31 else
      0) gChoice scanMask scanWord),
    ∀ (_ : ∀ (i k : Fin Ns), i ⋖ k → (↑earlier : ℕ) ≤ (↑i : ℕ) → (↑k : ℕ) ≤ (↑earlier : ℕ) + t
      → srcInteracts i k),
    ∀ (_ : (↑owner : ℕ) + 1 ≤ (↑earlier : ℕ) + t + 1),
    ∀ (_ : ∀ (q : ℕ),
      1 ≤ q →
        ∀ (hqt : q < t) (T : Finset (Fin Ns)),
          78 * (srcSignedRoots T
            ⟨(↑earlier : ℕ) + q, (Nat.add_lt_add_left hqt _).trans
                hScan.end_bound⟩).toWord.length ≤
              (srcSigned T
                ⟨(↑earlier : ℕ) + q, (Nat.add_lt_add_left hqt _).trans
                    hScan.end_bound⟩).2.1.length),
    ∀ (_ : Ns - 2 ≤ (↑first : ℕ) + t),
    S.card ≤ 11

include m n hm hn hbound r hr triangles a W p b hb hnot N hcyclic hN Lᵢ uᵢ c S in
private theorem contradiction_of_closed_prefix :
    ClosedPrefixScanConstraints m n r triangles a W p b N Lᵢ uᵢ c S := by
  unfold ClosedPrefixScanConstraints
  classical
  intro C hcores Ns srcLengths srcCores srcCoreRoots srcWords srcOcc srcRoots srcLeft srcRight
    srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft srcSignedRight srcSideCores
    srcSideCoreRoots srcCost srcInteracts srcAllowedLeft srcAllowedRight srcMinimum srcCorners
    srcChoice srcRun winnerMask hNonempty first No outLengths outCores outCoreRoots outWords
    outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned outSignedRoots
    outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost outInteracts
    outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun Kc oldIndex newIndex
    baseNew hOldOrder hNewOrder hCube hPeriods hOldMarginal hNewMarginal hRange hBaseCovered
    anchor hAnchor hTailFor X₀ Y₀ powerPrefix hWholePower P Q capLeft hOrigin phase hPhase
    hPositionData hCountWithoutEscapingScan hNearEnd hNs owner hFirstBefore hKN hOwner earlier
    own hStart t gChoice scanMask scanWord hScan hEssential hOwnerReached hProperLong hReached
  let nextSource : Fin Ns := ⟨(↑first : ℕ) + 1, hStart⟩
  have hInitialCover : first ⋖ nextSource := by
    rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  by_cases hNextCommon : ∃ next, oldIndex next = nextSource
  · obtain ⟨next, hNextMap⟩ := hNextCommon
    have hOldCover : oldIndex anchor ⋖ oldIndex next := by
      rw [hAnchor, hNextMap]
      exact hInitialCover
    have hInitialEdge : srcInteracts (oldIndex anchor) (oldIndex next) := by
      rw [hAnchor, hNextMap]
      apply hEssential first nextSource hInitialCover
      · exact le_rfl
      · have htPos := hScan.end_pos
        dsimp only [nextSource]
        omega
    have hOldLocal (T : Finset (Fin Ns)) (i j : Fin Ns) (hne : i ≠ j)
        (hNonadjacent : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val)) :
        (srcSigned (if i ∈ T then T.erase i else insert i T) j).2.1.length =
          (srcSigned T j).2.1.length :=
      congrArg List.length ((rank_certification_signed_toggle_transport srcRun.signed T i j
          hne).noninteracting hNonadjacent).1
    obtain ⟨hStart', t', g', mask', W', hOutputScan, _hOutputEdges, Lc, endpoint,
        hLc, hOldEndpoint, hNewEndpoint, hNewLength, hDropped⟩ :=
      prepared_output_scan_of_actual_source_scan hOldOrder hNewOrder
        (fun T k => ((hCube T).2 k).1) hPeriods hOldMarginal hNewMarginal hBaseCovered
        srcRun.tables outRun.tables hOldLocal srcRun.signed outRun.signed
        srcInteracts srcAllowedLeft srcAllowedRight outInteracts outAllowedLeft outAllowedRight
        srcRun.policy outRun.policy hbound anchor next hOldCover hInitialEdge
        (ha := by simpa only [hAnchor, earlier] using hStart)
        (hScan := by
          have hScanCopy := hScan
          simp only [hAnchor, earlier] at hScanCopy ⊢
          exact hScanCopy)
    rw [hAnchor] at hOldEndpoint hDropped
    have hOnlyLast (k : Fin Kc) (hk : endpoint < k) : (oldIndex k).val = Ns - 1 := by
      have hOrder := hOldOrder hk
      change (oldIndex endpoint).val < (oldIndex k).val at hOrder
      have hBound := (oldIndex k).isLt
      rcases hLc with hSame | hDrop
      · omega
      · have hMissing := hDropped hDrop k
        omega
    have hTail := hTailFor endpoint hOnlyLast
    have hEndpoint : (newIndex endpoint).val ≤ (newIndex anchor).val + t' := by
      rcases hNewLength with hSame | hExtra <;> omega
    have hCount := prepared_prefix_periodic_count_of_scan_and_short_tail hm hn hbound
      (by omega : 0 < r + 1) hcores outRun.family outRun.original_upper outRun.signed
          outRun.tables hOutputScan
      b hb hcyclic.cyclicallyReduced hnot powerPrefix Y₀ N hN hWholePower
      uᵢ phase S hPhase hPositionData hOrigin (newIndex endpoint) hEndpoint hTail
    omega
  · have hNotCommon (k : Fin Kc) : (oldIndex k).val ≠ first.val + 1 := by
      intro heq
      exact hNextCommon ⟨k, Fin.ext heq⟩
    have htOne : t = 1 := by
      by_contra hnot
      have htPos := hScan.end_pos
      have htLong : 1 < t := by omega
      have hLong := hProperLong 1 (by omega) htLong winnerMask
      change 78 * (srcSignedRoots winnerMask nextSource).toWord.length ≤
        (srcSigned winnerMask nextSource).2.1.length at hLong
      rw [(srcRun.signed.side winnerMask nextSource).period_length] at hLong
      obtain ⟨k, hk⟩ := (hRange nextSource).mpr hLong
      exact hNotCommon k (congrArg Fin.val hk)
    apply hCountWithoutEscapingScan
    intro k hk
    have hOrder := hOldOrder hk
    change (oldIndex anchor).val < (oldIndex k).val at hOrder
    rw [hAnchor] at hOrder
    have hBound := (oldIndex k).isLt
    have hNot := hNotCommon k
    omega

private abbrev InitialCoverageScanConstraints : Prop :=
    let C : FreeGroup (Fin m) := rankCanonicalForm n r a
    ∀ (_ : ∀ i ≤ r + 1 - 1, RankConstructionHypotheses m n i triangles),
    ∀ (_ : ∀ i ≤ r + 1 - 1, RankCoreHypotheses m n i triangles),
    ∀ (Ns : ℕ),
    ∀ (srcLengths : Fin Ns → ℕ),
    ∀ (srcCores : Fin Ns → List (Fin m × Bool)),
    ∀ (srcCoreRoots : Fin Ns → FreeGroup (Fin m)),
    ∀ (srcWords : Finset (Fin Ns) → FreeGroup (Fin m)),
    ∀ (srcOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (srcRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)),
    ∀ (srcLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)),
    ∀ (srcRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)),
    ∀ (srcSideOcc : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (srcSideRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)),
    ∀ (srcSigned : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (srcSignedRoots : Finset (Fin Ns) → Fin Ns → FreeGroup (Fin m)),
    ∀ (srcSignedLeft : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)),
    ∀ (srcSignedRight : Finset (Fin Ns) → Fin Ns → List (Fin m × Bool)),
    ∀ (srcSideCores : Fin Ns → Bool → List (Fin m × Bool)),
    ∀ (srcSideCoreRoots : Fin Ns → Bool → FreeGroup (Fin m)),
    ∀ (srcCost : Fin Ns → Bool → Bool → Bool → ℚ),
    ∀ (srcInteracts : Fin Ns → Fin Ns → Prop),
    ∀ (srcAllowedLeft : Fin Ns → Bool → Prop),
    ∀ (srcAllowedRight : Fin Ns → Bool → Prop),
    ∀ (srcMinimum : Fin Ns → Bool → Bool × Bool),
    ∀ (srcCorners : Fin Ns → Bool → Finset (Fin Ns)),
    ∀ (srcChoice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) Ns C srcLengths srcCores srcCoreRoots srcWords
      srcOcc srcRoots srcLeft srcRight
      srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft srcSignedRight
      srcSideCores srcSideCoreRoots srcCost
      srcInteracts srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice),
    let winnerMask : Finset (Fin Ns) := {j | srcChoice (↑j : ℕ) = true}
    ∀ (_ : W = srcWords winnerMask),
    ∀ (_ : (srcWords ∅).toWord = p₀.toWord ++ e₃.toWord),
    ∀ (_ : ∀ (j : Fin Ns),
      IsMaximalRankOccurrence n (r + 1) (srcWords ∅) (srcOcc ∅ j).1 (srcOcc ∅ j).2.1 (srcOcc ∅
      j).2.2 ∧
        srcRoots ∅ j ^ n ∈ relators n (r + 1) ∧
          ∃ K,
            (srcOcc ∅ j).2.1 <+: (List.replicate K (srcRoots ∅ j).toWord).flatten ∧
              78 * (srcRoots ∅ j).toWord.length ≤ (srcOcc ∅ j).2.1.length),
    ∀ (_ : ∀ (i : Fin Ns), (srcOcc ∅ i).1.length < p₀.toWord.length),
    ∀ (_ : ∀ (i j : Fin Ns), i < j → (srcOcc ∅ i).1.length + (srcOcc ∅ i).2.1.length <
      p₀.toWord.length),
    ∀ (hNonempty : winnerMask.Nonempty),
    let first : Fin Ns := winnerMask.min' hNonempty
    ∀ (_ : first ∈ winnerMask),
    ∀ (_ : ∀ j ∈ winnerMask, first ≤ j),
    ∀ (No : ℕ),
    ∀ (outLengths : Fin No → ℕ),
    ∀ (outCores : Fin No → List (Fin m × Bool)),
    ∀ (outCoreRoots : Fin No → FreeGroup (Fin m)),
    ∀ (outWords : Finset (Fin No) → FreeGroup (Fin m)),
    ∀ (outOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideOcc : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)),
    ∀ (outSideRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSigned : Finset (Fin No) → Fin No → List (Fin m × Bool) × List (Fin m × Bool) × List
      (Fin m × Bool)),
    ∀ (outSignedRoots : Finset (Fin No) → Fin No → FreeGroup (Fin m)),
    ∀ (outSignedLeft : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSignedRight : Finset (Fin No) → Fin No → List (Fin m × Bool)),
    ∀ (outSideCores : Fin No → Bool → List (Fin m × Bool)),
    ∀ (outSideCoreRoots : Fin No → Bool → FreeGroup (Fin m)),
    ∀ (outCost : Fin No → Bool → Bool → Bool → ℚ),
    ∀ (outInteracts : Fin No → Fin No → Prop),
    ∀ (outAllowedLeft : Fin No → Bool → Prop),
    ∀ (outAllowedRight : Fin No → Bool → Prop),
    ∀ (outMinimum : Fin No → Bool → Bool × Bool),
    ∀ (outCorners : Fin No → Bool → Finset (Fin No)),
    ∀ (outChoice : ℕ → Bool),
    ∀ (_ : RankWinnerRunHypotheses m n (r + 1) No W outLengths outCores outCoreRoots outWords
      outOcc outRoots outLeft outRight
      outSideOcc outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight
      outSideCores outSideCoreRoots outCost
      outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice),
    ∀ (Kc : ℕ),
    ∀ (oldIndex : Fin Kc → Fin Ns),
    ∀ (newIndex : Fin Kc → Fin No),
    ∀ (baseNew : Finset (Fin No)),
    ∀ (_ : StrictMono oldIndex),
    ∀ (_ : StrictMono newIndex),
    ∀ (_ : ∀ (T : Finset (Fin Kc)),
      srcWords (Finset.image oldIndex T) = outWords (baseNew ∆ Finset.image newIndex T) ∧
        ∀ (k : Fin Kc),
          srcSigned (Finset.image oldIndex T) (oldIndex k) = outSigned (baseNew ∆ Finset.image
      newIndex T) (newIndex k) ∧
            srcSignedRoots (Finset.image oldIndex T) (oldIndex k) =
              outSignedRoots (baseNew ∆ Finset.image newIndex T) (newIndex k)),
    ∀ (_ : ∀ (k : Fin Kc), srcLengths (oldIndex k) = outLengths (newIndex k)),
    ∀ (_ : ∀ (i : Fin Ns), (∀ (k : Fin Kc), oldIndex k ≠ i) → ∃ l q, srcCost i l false q <
      78),
    ∀ (_ : ∀ (i : Fin No), (∀ (k : Fin Kc), newIndex k ≠ i) → ∃ l q, outCost i l false q <
      78),
    ∀ (_ : ∀ (i : Fin Ns), i ∈ Set.range oldIndex ↔ 78 * srcLengths i ≤ (srcSigned winnerMask
      i).2.1.length),
    ∀ (_ : baseNew ⊆ Finset.image newIndex Finset.univ),
    ∀ (anchor : Fin Kc),
    ∀ (_ : oldIndex anchor = first),
    ∀ (_ : ∀ (k : Fin Kc), srcSigned winnerMask (oldIndex k) = outOcc ∅ (newIndex k)),
    ∀ (_ : ∀ (endpoint : Fin Kc),
      (∀ (k : Fin Kc), endpoint < k → (↑(oldIndex k) : ℕ) = Ns - 1) → No ≤ (↑(newIndex
      endpoint) : ℕ) + 5),
    ∀ (X₀ : List (Fin m × Bool)),
    ∀ (Y₀ : List (Fin m × Bool)),
    let powerPrefix : List (Fin m × Bool) := p.toWord ++ X₀
    ∀ (_ : W.toWord = powerPrefix ++ (List.replicate N b.toWord).flatten ++ Y₀),
    ∀ (P : FreeGroup (Fin m)),
    ∀ (_ : FreeGroup (Fin m)),
    ∀ (_ : P.toWord <+: (srcSigned {first} first).1 ++ srcSignedLeft {first} first ++
      srcSideCores first true),
    ∀ (d₁ : FreeGroup (Fin m)),
    ∀ (d₂ : FreeGroup (Fin m)),
    ∀ (d₃ : FreeGroup (Fin m)),
    ∀ (e : FreeGroup (Fin m)),
    ∀ (middle : List (Fin m × Bool)),
    ∀ (tail : List (Fin m × Bool)),
    ∀ (capLeft : List (Fin m × Bool)),
    ∀ (_ : RankComplementDiagramHypotheses m n (r + 1) (srcOcc ∅ first).1
      ((srcRoots ∅ first ^ n)⁻¹ * FreeGroup.mk (srcOcc ∅ first).2.1).toWord (srcWords {first})
      P d₁ d₂ d₃ e
      (srcSignedRoots {first} first) middle tail (srcSigned {first} first) (srcLengths
      first)),
    ∀ (_ : P.toWord ++ d₃.toWord = (srcSigned {first} first).1 ++ capLeft),
    ∀ (_ : capLeft.length < 15 * srcLengths first),
    ∀ (_ : ∃ H K p₁ q₁ X,
      H ∈ canonicalWords n (r + 1 - 1) ∧
        K ∈ canonicalWords n (r + 1 - 1) ∧ triangles (r + 1 - 1) H K = (p₁, q₁, X, d₁, d₂,
      d₃)),
    ∀ (_ : (srcSigned {first} first).1 ++ srcSignedLeft {first} first ++ srcSideCores first
      true <+: (srcWords {first}).toWord),
    S.card ≤ 11

include m n hm hn hbound r hr triangles hprev A a p₀ e₁ e₃ W p M₁ M₃ hA ha hboundary hframe b hb
    hnot N hcyclic hN Lᵢ uᵢ Rᵢ hL hR hmax c K hrel hperiod hlong S hS in
private theorem contradiction_of_initial_coverage :
    InitialCoverageScanConstraints m n r triangles a p₀ e₃ W p b N S := by
  unfold InitialCoverageScanConstraints
  classical
  intro C hprev' hcores Ns srcLengths srcCores srcCoreRoots srcWords srcOcc srcRoots srcLeft
    srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots srcSignedLeft srcSignedRight
    srcSideCores srcSideCoreRoots srcCost srcInteracts srcAllowedLeft srcAllowedRight
    srcMinimum srcCorners srcChoice srcRun winnerMask hW hSourceWord hSourceMarks hSourceStart
    hSourceEnd hNonempty first hFirst hFirstMin No outLengths outCores outCoreRoots outWords
    outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned outSignedRoots
    outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost outInteracts
    outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun Kc oldIndex newIndex
    baseNew hOldOrder hNewOrder hCube hPeriods hOldMarginal hNewMarginal hRange hBaseCovered
    anchor hAnchor hAtBase hTailFor X₀ Y₀ powerPrefix hWholePower P Q hProtected d₁ d₂ d₃ e
    middle tail capLeft hDiagram hCapWord hCapLength hSelected hSingletonCorePrefix
  have hPD₃Singleton : P.toWord ++ d₃.toWord <+: (srcWords {first}).toWord :=
    ⟨middle ++ tail, by simpa only [List.append_assoc] using hDiagram.word.symm⟩
  have hPD₃Core : P.toWord ++ d₃.toWord <+:
      (srcSigned {first} first).1 ++ srcSignedLeft {first} first ++ srcSideCores first true := by
    apply List.prefix_of_prefix_length_le hPD₃Singleton hSingletonCorePrefix
    have hCapWordLength := congrArg List.length hCapWord
    have hCoreLong := srcRun.signed.core_long first true
    simp only [List.length_append] at hCapWordLength ⊢
    omega
  have hPFinal := srcRun.signed.prefix_of_first_processed_cut first winnerMask hFirst hFirstMin
    P.toWord hProtected
  have hPD₃Final := srcRun.signed.prefix_of_first_processed_cut first winnerMask hFirst hFirstMin
    (P.toWord ++ d₃.toWord) hPD₃Core
  have hPSource : P.toWord <+: (srcWords ∅).toWord := by
    apply (show P.toWord <+: (srcOcc ∅ first).1 from ⟨d₁.toWord, hDiagram.left.symm⟩).trans
    exact ⟨(srcOcc ∅ first).2.1 ++ (srcOcc ∅ first).2.2,
      by simpa only [List.append_assoc] using
        (((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp (hSourceMarks first).1).2.1).symm⟩
  have hPp₀ : P.toWord <+: p₀.toWord := by
    apply List.prefix_of_prefix_length_le hPSource
      (show p₀.toWord <+: (srcWords ∅).toWord from ⟨e₃.toWord, hSourceWord.symm⟩)
    have hPPart := congrArg List.length hDiagram.left
    have hStart := hSourceStart first
    simp only [List.length_append] at hPPart
    omega
  have hp : P.toWord.length ≤ p.toWord.length :=
    hframe.maximal_prefix P.toWord hPp₀ (by simpa only [← hW] using hPFinal)
  obtain ⟨finalTail, hFinalTail⟩ := hPD₃Final
  have hFinalWord : W.toWord = P.toWord ++ d₃.toWord ++ finalTail := by
    simpa only [← hW, List.append_assoc] using hFinalTail.symm
  have hFirstStart : (srcSigned winnerMask first).1 = (srcSigned {first} first).1 :=
    srcRun.signed.left_context_eq_singleton_of_first_processed first winnerMask hFirst hFirstMin
  have hAnchorWord : outOcc ∅ (newIndex anchor) = srcSigned winnerMask first := by
    rw [← hAnchor]
    exact (hAtBase anchor).symm
  have hOrigin : (outOcc ∅ (newIndex anchor)).1.length ≤
      powerPrefix.length + 2 * b.toWord.length := by
    rw [hAnchorWord, hFirstStart]
    apply prepared_origin_le_power_start_add_two hm hn hbound (by omega : 2 ≤ r + 1)
      hprev' W b P d₁ d₂ d₃ hb (by simpa only [Nat.add_sub_cancel] using hcyclic)
      hnot hDiagram.triangle hSelected powerPrefix Y₀ finalTail (srcSigned {first} first).1 N
      (by omega) hWholePower hFinalWord
    · simp only [powerPrefix, List.length_append]
      omega
    · exact hDiagram.contains_start
  have hbPositive : 0 < b.toWord.length := List.length_pos_iff.mpr
    (fun hz => hb.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
  let phase := Lᵢ.length % b.toWord.length
  have hPhase : phase < b.toWord.length := Nat.mod_lt _ hbPositive
  have hPositionData (k : ℕ) (hk : k ∈ S) : k < N ∧
      0 < phase + k * b.toWord.length ∧
      phase + k * b.toWord.length + uᵢ.length < N * b.toWord.length ∧
      ∃ j : Fin No, (outOcc ∅ j).2.1 = uᵢ ∧
        (outOcc ∅ j).1.length = powerPrefix.length + phase + k * b.toWord.length := by
    have hk' := hk
    rw [hS, Finset.mem_filter] at hk'
    obtain ⟨hkN, hkPositive, hkEnd⟩ := hk'
    obtain ⟨L', R', hMax, hStart, _hEnd⟩ := exists_maximal_rank_periodic_translate
      m n hm hn hbound (r + 1) hcores b W hcyclic.cyclicallyReduced N powerPrefix Y₀
      Lᵢ uᵢ Rᵢ hWholePower hmax hL hR k hkPositive hkEnd
    have hMember : (L', uᵢ, R') ∈ Set.range (outOcc ∅) := by
      rw [outRun.family.complete]
      exact ⟨hMax, c, hrel, K, hperiod, hlong⟩
    obtain ⟨j, hj⟩ := hMember
    refine ⟨Finset.mem_range.mp hkN, hkPositive, hkEnd, j, ?_, ?_⟩
    · rw [hj]
    · simpa only [hj, phase] using hStart
  have hCountWithoutEscapingScan
      (hOnlyLast : ∀ k, anchor < k → (oldIndex k).val = Ns - 1) : S.card ≤ 11 := by
    have hTail := hTailFor anchor hOnlyLast
    by_cases hNext : (newIndex anchor).val + 1 < No
    · obtain ⟨t', g', mask', W', hScan⟩ := exists_rank_certification_scan_word
        outRun.signed outRun.tables (newIndex anchor).val hNext false
        (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0)
      have hCount := prepared_prefix_periodic_count_of_scan_and_short_tail hm hn hbound
        (by omega : 0 < r + 1) hcores outRun.family outRun.original_upper outRun.signed
            outRun.tables hScan
        b hb hcyclic.cyclicallyReduced hnot powerPrefix Y₀ N hN hWholePower
        uᵢ phase S hPhase hPositionData hOrigin (newIndex anchor) (by omega) hTail
      omega
    · have hSub : S ⊆ Finset.range 3 := by
        intro k hk
        obtain ⟨_, _, _, j, _hBody, hPosition⟩ := hPositionData k hk
        have hjBefore : j ≤ newIndex anchor := by have := j.isLt; omega
        have hStartBefore := outRun.family.ordered.monotone hjBefore
        change (outOcc ∅ j).1.length ≤ (outOcc ∅ (newIndex anchor)).1.length at hStartBefore
        have hCut : phase + k * b.toWord.length ≤ 2 * b.toWord.length := by omega
        apply Finset.mem_range.mpr
        by_contra hnot
        have hMul := Nat.mul_le_mul_right b.toWord.length (show 3 ≤ k by omega)
        omega
      have hCount := Finset.card_le_card hSub
      rw [Finset.card_range] at hCount
      omega
  by_cases hNearEnd : Ns ≤ first.val + 2
  · apply hCountWithoutEscapingScan
    intro k hk
    have hOrder := hOldOrder hk
    change (oldIndex anchor).val < (oldIndex k).val at hOrder
    rw [hAnchor] at hOrder
    have hBound := (oldIndex k).isLt
    omega
  have hNs : 3 ≤ Ns := by have := first.isLt; omega
  let owner : Fin Ns := ⟨Ns - 2, by omega⟩
  let lastSource : Fin Ns := ⟨Ns - 1, by omega⟩
  have hFirstBefore : first < owner := by change first.val < Ns - 2; omega
  have hOwnerBefore : owner < lastSource := by change Ns - 2 < Ns - 1; omega
  have hOwnerWhole : (srcOcc ∅ owner).1.length + (srcOcc ∅ owner).2.1.length ≤ p₀.toWord.length :=
    (hSourceEnd owner lastSource hOwnerBefore).le
  have hInputReplay := canonical_word_has_winner_self_replay m n hm hn hbound r hr triangles hprev
      A hA
  obtain ⟨_, _, Ni, inputLengths, inputCores, inputCoreRoots, inputWords, inputOcc, inputRoots,
    inputLeft, inputRight, inputSideOcc, inputSideRoots, inputSigned, inputSignedRoots,
    inputSignedLeft, inputSignedRight, inputSideCores, inputSideCoreRoots, inputCost,
        inputInteracts,
    inputAllowedLeft, inputAllowedRight, inputMinimum, inputCorners, inputChoice, inputRun, _⟩ :=
      (isRankWinnerOutput_iff n (r + 1) A A).mp hInputReplay
  have hKN : owner.val + 1 ≤ Ns := by have := owner.isLt; omega
  have hOwner : Fin.castLE hKN (Fin.last owner.val) = owner := Fin.ext rfl
  let earlier : Fin owner.val := ⟨first.val, hFirstBefore⟩
  have hOwnerLong : 78 * (srcRoots ∅ (Fin.castLE hKN (Fin.last owner.val))).toWord.length ≤
      (srcOcc ∅ owner).2.1.length := by
    rw [hOwner]
    exact (hSourceMarks owner).2.2.choose_spec.2
  obtain ⟨inputTail, hInputTail⟩ := ha
  have hInputWord : A.toWord = p₀.toWord ++ (e₁.toWord ++ inputTail) := by
    rw [← hInputTail, hboundary.left]
    simp only [List.append_assoc]
  obtain ⟨_, own, hStart, t, gChoice, scanMask, scanWord, hScan,
      hEssential, hOwnerReached, hProperLong⟩ :=
    exists_rank_prepared_source_scan_at_long_common_prefix_trace
      (hRun := srcRun) (hOtherRun := inputRun) (hm := hm) (hn := hn) (hbound := hbound)
      (hr := hr) (hprev := hprev) (hCanonical := hA) (hKN := hKN)
      (common := p₀.toWord) (oldTail := e₃.toWord) (newTail := e₁.toWord ++ inputTail)
      (hA := hboundary.output) (hB := hInputWord) (trace := (srcOcc ∅ owner).2.1)
      (hTrace := by simpa only [hOwner] using (List.prefix_refl (srcOcc ∅ owner).2.1))
          (hLong := hOwnerLong)
      (hFits := by simpa only [hOwner] using hOwnerWhole) (j := earlier)
      (hProcessed := (Finset.mem_filter.mp hFirst).2)
  have hReached : Ns - 2 ≤ first.val + t := by
    dsimp only [earlier, owner] at hOwnerReached
    omega
  let nextSource : Fin Ns := ⟨first.val + 1, hStart⟩
  exact contradiction_of_closed_prefix
    m n hm hn hbound r hr triangles a W p b hb hnot N hcyclic hN Lᵢ uᵢ c S
    hcores Ns srcLengths srcCores srcCoreRoots srcWords
    srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice srcRun hNonempty No
    outLengths outCores outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc
    outSideRoots outSigned outSignedRoots outSignedLeft outSignedRight outSideCores
    outSideCoreRoots outCost outInteracts outAllowedLeft outAllowedRight outMinimum outCorners
    outChoice outRun Kc oldIndex newIndex baseNew hOldOrder hNewOrder hCube hPeriods
    hOldMarginal hNewMarginal hRange hBaseCovered anchor hAnchor hTailFor X₀ Y₀ hWholePower P
    Q capLeft hOrigin hPhase hPositionData hCountWithoutEscapingScan hNearEnd hNs hFirstBefore
    hKN hOwner own hStart t gChoice scanMask scanWord hScan hEssential hOwnerReached
    hProperLong hReached

end rank_prefix_winner_middle_periodic_shift_count_le_eleven_via_actual_scan

open rank_prefix_winner_middle_periodic_shift_count_le_eleven_via_actual_scan

include hm hn hbound hr hprev in
/-- Directly count actual prefix-output periodic translates using the
transported full scan and the constructed finite tail. No ordering between
two independently terminating scans or excluded right endpoint is assumed. -/
theorem rank_prefix_winner_middle_periodic_shift_count_le_eleven_via_actual_scan
    (_hnormal : RankNormalizationHypotheses m n (r + 1))
    (_hproducts : RankProductGeometryHypotheses m n (r + 1) triangles)
    (hset : RankCanonicalSetHypotheses m n (r + 1))
    (A a p₀ e₁ e₃ W p M₁ M₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r + 1))
    (ha : a.toWord <+: A.toWord)
    (hboundary : RankPrefixBoundaryHypotheses m n r a p₀ e₁ e₃)
    (hwinner : IsRankWinnerOutput n (r + 1) (rankCanonicalForm n r a) W)
    (hframe : RankMaximalPrefixFrameHypotheses m a p₀ W p M₁ M₃)
    (b : FreeGroup (Fin m)) (hb : IsPrimitive b)
    (hnot : b ^ n ∉ (⋃ i ≤ r + 1, relators n i)) (N : ℕ)
    (hpower : (List.replicate N b.toWord).flatten <:+: M₃.toWord)
    (hcyclic : IsCyclicallyCanonical n r b) (hN : 15 ≤ N)
    (Lᵢ uᵢ Rᵢ : List (Fin m × Bool)) (hL : Lᵢ ≠ []) (hR : Rᵢ ≠ [])
    (hmax : IsMaximalRankOccurrence n (r + 1) (b ^ N) Lᵢ uᵢ Rᵢ)
    (c : FreeGroup (Fin m)) (K : ℕ) (hrel : c ^ n ∈ relators n (r + 1))
    (hperiod : uᵢ <+: (List.replicate K c.toWord).flatten)
    (hlong : 78 * c.toWord.length ≤ uᵢ.length)
    (S : Finset ℕ) (hS : S = ((Finset.range N).filter (fun k =>
      0 < Lᵢ.length % b.toWord.length + k * b.toWord.length ∧
        Lᵢ.length % b.toWord.length + k * b.toWord.length + uᵢ.length <
          N * b.toWord.length))) : S.card ≤ 11 := by
  classical
  let C := rankCanonicalForm n r a
  have hprev' : ∀ i, i ≤ (r + 1) - 1 → RankConstructionHypotheses m n i triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hcores : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev' i hi).toRankCoreHypotheses
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hp₀A : p₀.toWord <:+: A.toWord :=
    ((show p₀.toWord <+: a.toWord from ⟨e₁.toWord, hboundary.left.symm⟩).trans ha).isInfix
  have hPBound := not_hasLargeRankPower_of_infix (hset.bounded A hA) hp₀A
  have hSourceSmall : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 61) C := by
    have hCapBound := not_hasLargeRankPower_append_powerFreeModulo_cap m n hm hn hbound
      (r + 1) (by omega) hcores ((n : ℚ) / 2 + 46) p₀ e₃ C hboundary.output hPBound
      (by simpa only [Nat.add_sub_cancel] using (IsCanonicalTriangle.free hboundary.triangle).2.2)
    simpa only [show (n : ℚ) / 2 + 46 + 15 = (n : ℚ) / 2 + 61 by ring] using hCapBound
  obtain ⟨hCOld, hCMu, Ns, srcLengths, srcCores, srcCoreRoots, srcWords, srcOcc, srcRoots,
    srcLeft, srcRight, srcSideOcc, srcSideRoots, srcSigned, srcSignedRoots,
    srcSignedLeft, srcSignedRight, srcSideCores, srcSideCoreRoots, srcCost, srcInteracts,
    srcAllowedLeft, srcAllowedRight, srcMinimum, srcCorners, srcChoice, srcRun, hW⟩ :=
      (isRankWinnerOutput_iff n (r + 1) C W).mp hwinner
  let winnerMask := Finset.univ.filter (fun j : Fin Ns => srcChoice j.val = true)
  change W = srcWords winnerMask at hW
  have hSourceWord : (srcWords ∅).toWord = p₀.toWord ++ e₃.toWord := by
    simpa only [srcRun.family.source] using hboundary.output
  have hFreeCap (d : FreeGroup (Fin m)) (hd : d ^ n ∈ relators n (r + 1)) :
      ¬(List.replicate 15 d.toWord).flatten <:+: e₃.toWord :=
    not_rank_power_fifteen_in_free_fragment n (r + 1) (by omega) (by omega)
      e₃ (by simpa only [Nat.add_sub_cancel] using (IsCanonicalTriangle.free
          hboundary.triangle).2.2)
      e₃.toWord (List.infix_refl _) d hd
  have hSourceMarks (j : Fin Ns) :
      IsMaximalRankOccurrence n (r + 1) (srcWords ∅) (srcOcc ∅ j).1 (srcOcc ∅ j).2.1 (srcOcc ∅
          j).2.2 ∧
      (srcRoots ∅ j) ^ n ∈ relators n (r + 1) ∧ ∃ K : ℕ,
        (srcOcc ∅ j).2.1 <+: (List.replicate K (srcRoots ∅ j).toWord).flatten ∧
          78 * (srcRoots ∅ j).toWord.length ≤ (srcOcc ∅ j).2.1.length := by
    have hj : j ∈ Finset.univ \ (∅ : Finset (Fin Ns)) := by simp
    obtain ⟨K, hPeriod⟩ := (srcRun.family.stage ∅).fractional j hj
    refine ⟨(srcRun.family.stage ∅).maximal j hj, (srcRun.family.stage ∅).relator j hj,
      K, hPeriod, ?_⟩
    rw [(srcRun.family.stage ∅).period_length j hj]
    exact (srcRun.family.original_bounds j).1
  obtain ⟨hSourceStart, hSourceEnd⟩ := prepared_free_suffix_prefix_cuts hm hn hbound
    (by omega : 0 < r + 1) hcores (srcWords ∅) p₀.toWord e₃.toWord hSourceWord hFreeCap
    (srcOcc ∅) (srcRoots ∅) srcRun.family.ordered hSourceMarks
  have hNonempty : winnerMask.Nonempty := by
    by_contra hEmpty
    have hMaskEmpty : winnerMask = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hWC : W = C := by simpa only [winnerMask, hMaskEmpty, srcRun.family.source] using hW
    have hp₀W : p₀.toWord <+: W.toWord := by
      rw [hWC]
      exact ⟨e₃.toWord, hboundary.output.symm⟩
    have hpLength := hframe.retained_prefix.length_le
    have hp₀Length := hframe.maximal_prefix p₀.toWord (List.prefix_refl _) hp₀W
    have hp : p = p₀ := FreeGroup.toWord_injective
      ((List.prefix_of_prefix_length_le hframe.retained_prefix (List.prefix_refl _)
          hpLength).eq_of_length
        (by omega))
    have hMiddle : M₃.toWord = e₃.toWord := by
      apply List.append_cancel_left (as := p₀.toWord)
      have hWCap : W.toWord = p₀.toWord ++ e₃.toWord := by
        rw [hWC]
        exact hboundary.output
      simpa only [hp] using hframe.word.symm.trans hWCap
    have hAbsentOld : b ^ n ∉ (⋃ i ≤ r, relators n i) := by
      intro hOld
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hOld
      obtain ⟨hir, hbi⟩ := Set.mem_iUnion.mp hi
      exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hbi⟩⟩)
    apply ((isPowerFreeModulo_iff n r 15 e₃).mp (IsCanonicalTriangle.free hboundary.triangle).2.2
        b hb hAbsentOld)
    exact (flatten_replicate_prefix b.toWord hN).isInfix.trans (by simpa only [hMiddle] using
        hpower)
  let first := winnerMask.min' hNonempty
  have hFirst : first ∈ winnerMask := Finset.min'_mem winnerMask hNonempty
  have hFirstMin (j : Fin Ns) (hj : j ∈ winnerMask) : first ≤ j :=
    Finset.min'_le winnerMask j hj
  have hSourceAtEmpty : ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 61) (srcWords ∅) := by
    rw [srcRun.family.source]
    exact hSourceSmall
  have hSourceCost (j : Fin Ns) : srcCost j false false false ≤ (n : ℚ) / 2 + 61 := by
    have hLength := (srcRun.signed.side ∅ j).length_le_of_no_large_rank_power
      ((Nat.succ_pos 490).trans_le hbound) (Nat.succ_pos r) ((n : ℚ) / 2 + 61) hSourceAtEmpty
    have hRow : ((srcSigned ∅ j).2.1.length : ℚ) / (srcLengths j : ℚ) = srcCost j false false
        false := by
      simpa using rank_certification_measure_of_choice srcRun.tables (fun _ => false) j
    rw [← hRow]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (srcRun.tables.period_pos j))).mpr hLength
  have hProcessedLong := rank_processed_sides_eligible_of_prefix_baseline srcRun.tables hbound
      hSourceCost winnerMask
  have hLaws := rank_winner_output_laws_succ m n hm hn hbound r hr triangles hprev
  obtain ⟨hWOld, hWBound, _⟩ := hLaws.output_properties C W hCOld hCMu hwinner
  have hWMu : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) W :=
    fun h => hWBound (h.mono_threshold (by linarith only [hnQ]))
  obtain ⟨Z, hWZ⟩ := hLaws.exists_output W hWOld hWMu
  obtain ⟨_, _, No, outLengths, outCores, outCoreRoots, outWords, outOcc, outRoots,
    outLeft, outRight, outSideOcc, outSideRoots, outSigned, outSignedRoots,
    outSignedLeft, outSignedRight, outSideCores, outSideCoreRoots, outCost, outInteracts,
    outAllowedLeft, outAllowedRight, outMinimum, outCorners, outChoice, outRun, _⟩ :=
      (isRankWinnerOutput_iff n (r + 1) W Z).mp hWZ
  obtain ⟨Kc, oldIndex, newIndex, baseNew, hOldOrder, hNewOrder, ⟨S₀, hS₀, hS₀New⟩,
      hCube, hPeriods, hOldMarginal, hNewMarginal, hRange, hActualMissing⟩ :=
    exists_rank_prepared_base_rebased_corners_with_eligible_ranges m n hm hn hbound (r + 1)
      (by omega) triangles hprev' (hData := srcRun.toRankWinnerComparisonDataHypotheses)
      (hOtherData := outRun.toRankWinnerComparisonDataHypotheses) (base := winnerMask)
      (hforward := hW.symm) (hbase := hProcessedLong)
  have hBaseCovered : baseNew ⊆ Finset.univ.image newIndex := by
    rw [← hS₀New]
    exact Finset.image_subset_image (Finset.subset_univ S₀)
  obtain ⟨anchor, hAnchor⟩ := (hRange first).mpr (hProcessedLong first hFirst)
  have hAtBase (k : Fin Kc) : srcSigned winnerMask (oldIndex k) = outOcc ∅ (newIndex k) := by
    have h := ((hCube S₀).2 k).1
    simp only [hS₀, hS₀New, Finset.symmDiff_def, Finset.sdiff_self, Finset.union_empty] at h
    exact h.trans (((outRun.signed.side ∅ (newIndex k)).unprocessed (by simp)).1)
  have hMissingNeighbour (j : Fin No) (hNot : ∀ k, newIndex k ≠ j) :
      ∃ k ∈ baseNew, j.val + 1 = k.val ∨ k.val + 1 = j.val := by
    have hj : j ∉ baseNew := by
      intro hj
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hBaseCovered hj)
      exact hNot k hk
    apply prepared_omitted_label_has_processed_neighbour outRun.signed baseNew j hj
    · rw [((outRun.signed.side ∅ j).unprocessed (by simp)).1]
      exact (outRun.family.original_bounds j).1
    · exact hActualMissing j hNot
  let lastCommon : Fin Kc := ⟨Kc - 1, by have := anchor.isLt; omega⟩
  have hTailFor (endpoint : Fin Kc)
      (hOnlyLast : ∀ k, endpoint < k → (oldIndex k).val = Ns - 1) :
      No ≤ (newIndex endpoint).val + 5 := by
    apply prepared_tail_bound_of_single_common_successor newIndex hNewOrder endpoint lastCommon
        baseNew
      hBaseCovered ?_ hMissingNeighbour
    intro k hk
    have hkLast : k ≤ lastCommon := by change k.val ≤ Kc - 1; have := k.isLt; omega
    have hEndpointLast : endpoint < lastCommon := lt_of_lt_of_le hk hkLast
    apply hOldOrder.injective
    apply Fin.ext
    rw [hOnlyLast k hk, hOnlyLast lastCommon hEndpointLast]
  obtain ⟨X₀, Y₀, hMiddlePower⟩ := hpower
  let powerPrefix := p.toWord ++ X₀
  have hWholePower : W.toWord = powerPrefix ++ (List.replicate N b.toWord).flatten ++ Y₀ := by
    rw [hframe.word, ← hMiddlePower]
    simp only [powerPrefix, List.append_assoc]
  obtain ⟨P, Q, hBoundary, hProtected, _hRightProtected, _hPShort, _hQShort,
    d₁, d₂, d₃, e, middle, tail, capLeft, hDiagram, hCapWord, hCapLength, hSelected⟩ :=
    exists_rank_selected_singleton_boundaries_with_selected_marked_caps hm hn hbound
      (by omega : 2 ≤ r + 1) hprev' srcRun.family srcRun.signed first
  have hSingletonCorePrefix :
      (srcSigned {first} first).1 ++ srcSignedLeft {first} first ++ srcSideCores first true <+:
        (srcWords {first}).toWord := by
    have hWord := ((isMaximalRankOccurrence_iff n (r + 1) _ _ _ _).mp
      (srcRun.signed.side {first} first).maximal).2.1
    have hCore := srcRun.signed.core_decomposition {first} first
    simp only [Finset.mem_singleton_self, ite_true] at hCore
    refine ⟨srcSignedRight {first} first ++ (srcSigned {first} first).2.2, ?_⟩
    simpa only [hCore, List.append_assoc] using hWord.symm
  exact contradiction_of_initial_coverage
    m n hm hn hbound r hr triangles hprev A a p₀ e₁ e₃ W p M₁ M₃ hA ha hboundary hframe b hb
    hnot N hcyclic hN Lᵢ uᵢ Rᵢ hL hR hmax c K hrel hperiod hlong S hS
    hprev' hcores Ns srcLengths srcCores srcCoreRoots
    srcWords srcOcc srcRoots srcLeft srcRight srcSideOcc srcSideRoots srcSigned srcSignedRoots
    srcSignedLeft srcSignedRight srcSideCores srcSideCoreRoots srcCost srcInteracts
    srcAllowedLeft srcAllowedRight srcMinimum srcCorners srcChoice srcRun hW hSourceWord
    hSourceMarks hSourceStart hSourceEnd hNonempty hFirst hFirstMin No outLengths outCores
    outCoreRoots outWords outOcc outRoots outLeft outRight outSideOcc outSideRoots outSigned
    outSignedRoots outSignedLeft outSignedRight outSideCores outSideCoreRoots outCost
    outInteracts outAllowedLeft outAllowedRight outMinimum outCorners outChoice outRun Kc
    oldIndex newIndex baseNew hOldOrder hNewOrder hCube hPeriods hOldMarginal hNewMarginal
    hRange hBaseCovered anchor hAnchor hAtBase hTailFor X₀ Y₀ hWholePower P Q hProtected d₁ d₂
    d₃ e middle tail capLeft hDiagram hCapWord hCapLength hSelected hSingletonCorePrefix

end
end BurnsideX.Proof
