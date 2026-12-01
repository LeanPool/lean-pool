/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.WinnerPreparedBaseCube

/-! # The effect of one processed neighbor on a prepared occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable {m n r N : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ} {words : Finset (Fin N) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    {sideCores : Fin N → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
    {cost : Fin N → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)

include hSigned hTables hE

/-- An originally bounded turn remains eligible if at most one actual
neighbour is processed. The estimate uses the actual singleton corner and
the strict one-edge displacement, including at either end of the family. -/
theorem prepared_processed_length_gt_seventyeight_of_at_most_one_neighbour
    (hn : 491 ≤ n) (j : Fin N) (hOriginal : cost j false false false ≤ (n : ℚ) / 2 + 92)
    (T : Finset (Fin N)) (hj : j ∈ T) (hfew : ((T.erase j).filter (E j)).card ≤ 1) :
    78 * lengths j < (signedOcc T j).2.1.length := by
  classical
  let adjacent := (T.erase j).filter (E j)
  have hsub : T.erase j ⊆ Finset.univ.erase j :=
    Finset.erase_subset_erase j (Finset.subset_univ T)
  have hLocal := (rank_certification_signed_side_locality hSigned hE true j (T.erase j) hsub).1
  simp only [ite_true, Finset.insert_erase hj] at hLocal
  let measure := fun M : Finset (Fin N) => ((signedOcc M j).2.1.length : ℚ) / lengths j
  have hSingleton : measure {j} = cost j false true false :=
    rank_certification_measure_of_mask hTables {j} j false true false
      (by simp only [Finset.mem_singleton_self])
      (fun i hi => by simp only [Finset.mem_singleton, Bool.false_eq_true, iff_false]; exact hi.ne)
      (fun i hi => by simp only [Finset.mem_singleton, Bool.false_eq_true, iff_false]; exact
          hi.ne.symm)
  have hIso : 123 < measure {j} := by
    rw [hSingleton]
    exact prepared_isolated_complement_gt hTables hn j hOriginal
  have hActual : 78 < measure T := by
    have hmeasure : measure T = measure (insert j adjacent) := by dsimp only [measure]; rw [hLocal]
    rw [hmeasure]
    by_cases hempty : adjacent = ∅
    · rw [hempty, Finset.insert_empty]
      have hnum : (78 : ℚ) ≤ 123 := by
        simpa only [Nat.cast_ofNat] using
          (Nat.cast_le (α := ℚ)).mpr (show 78 ≤ (123 : ℕ) from Nat.le_add_right 78 45)
      exact hnum.trans_lt hIso
    · have hpos : 0 < adjacent.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (le_antisymm hfew (Nat.succ_le_of_lt hpos))
      change adjacent = {k} at hk
      have hkadj := (Finset.mem_filter.mp (show k ∈ adjacent by
        rw [hk]
        exact Finset.mem_singleton_self k)).2
      have hne : k ≠ j := ((hE j k).mp hkadj).elim (fun h => h.ne.symm) (fun h => h.ne)
      have hMove := (rank_certification_signed_toggle_measure_bounds hSigned hTables {j} k j hne).1
      have hknot : k ∉ ({j} : Finset (Fin N)) := fun hin => hne (Finset.mem_singleton.mp hin)
      change measure {j} < measure (if k ∈ ({j} : Finset (Fin N)) then ({j} : Finset
          (Fin N)).erase k else insert k {j}) + 31 at hMove
      rw [hk]
      rw [ite_eq_right hknot, Finset.pair_comm k j] at hMove
      have hnum : (78 : ℚ) + 31 ≤ 123 := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr
          (show 78 + 31 ≤ (123 : ℕ) from Nat.le_add_right 109 14)
      exact lt_of_add_lt_add_right (hnum.trans_lt (hIso.trans hMove))
  have hmul := (lt_div_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j))).mp hActual
  apply (Nat.cast_lt (α := ℚ)).mp
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmul

omit [DecidableRel E] in
/-- An ineligible processed mark has an actual processed neighbour on each
side. Erasing either of them changes the mark's body length. -/
theorem prepared_ineligible_processed_has_two_effective_neighbours
    (hn : 491 ≤ n) (j : Fin N) (hOriginal : cost j false false false ≤ (n : ℚ) / 2 + 92)
    (T : Finset (Fin N)) (hj : j ∈ T) (hShort : (signedOcc T j).2.1.length < 78 * lengths j) :
    ∃ l ∈ T, ∃ q ∈ T, l ⋖ j ∧ j ⋖ q ∧
      (signedOcc (T.erase l) j).2.1.length ≠ (signedOcc T j).2.1.length ∧
      (signedOcc (T.erase q) j).2.1.length ≠ (signedOcc T j).2.1.length := by
  classical
  let localLabels := fun M : Finset (Fin N) => (M.erase j).filter (E j)
  have hMem (M : Finset (Fin N)) (k : Fin N) (hk : k ∈ localLabels M) :
      k ∈ M ∧ (j ⋖ k ∨ k ⋖ j) := by
    obtain ⟨hmem, hNeighbor⟩ := Finset.mem_filter.mp hk
    exact ⟨Finset.mem_of_mem_erase hmem, (hE j k).mp hNeighbor⟩
  have hMany : ¬ (localLabels T).card ≤ 1 := fun hFew =>
    (not_lt_of_ge hShort.le) (prepared_processed_length_gt_seventyeight_of_at_most_one_neighbour
      hSigned hTables hE hn j hOriginal T hj hFew)
  have hLeft : ∃ l ∈ T, l ⋖ j := by
    by_contra hNone
    apply hMany
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := (hMem T a ha).2.resolve_right (fun h => hNone ⟨a, (hMem T a ha).1, h⟩)
    have hb' := (hMem T b hb).2.resolve_right (fun h => hNone ⟨b, (hMem T b hb).1, h⟩)
    exact ha'.unique_right hb'
  have hRight : ∃ q ∈ T, j ⋖ q := by
    by_contra hNone
    apply hMany
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := (hMem T a ha).2.resolve_left (fun h => hNone ⟨a, (hMem T a ha).1, h⟩)
    have hb' := (hMem T b hb).2.resolve_left (fun h => hNone ⟨b, (hMem T b hb).1, h⟩)
    exact ha'.unique_left hb'
  obtain ⟨l, hl, hlj⟩ := hLeft
  obtain ⟨q, hq, hjq⟩ := hRight
  have hLeftFew : (localLabels (T.erase l)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := (hMem (T.erase l) a ha).2.resolve_right (fun h =>
      (Finset.ne_of_mem_erase (hMem (T.erase l) a ha).1) (h.unique_left hlj))
    have hb' := (hMem (T.erase l) b hb).2.resolve_right (fun h =>
      (Finset.ne_of_mem_erase (hMem (T.erase l) b hb).1) (h.unique_left hlj))
    exact ha'.unique_right hb'
  have hRightFew : (localLabels (T.erase q)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := (hMem (T.erase q) a ha).2.resolve_left (fun h =>
      (Finset.ne_of_mem_erase (hMem (T.erase q) a ha).1) (h.unique_right hjq))
    have hb' := (hMem (T.erase q) b hb).2.resolve_left (fun h =>
      (Finset.ne_of_mem_erase (hMem (T.erase q) b hb).1) (h.unique_right hjq))
    exact ha'.unique_left hb'
  have hEvL := prepared_processed_length_gt_seventyeight_of_at_most_one_neighbour
    hSigned hTables hE hn j hOriginal (T.erase l) (Finset.mem_erase.mpr ⟨hlj.ne.symm, hj⟩) hLeftFew
  have hEvR := prepared_processed_length_gt_seventyeight_of_at_most_one_neighbour
    hSigned hTables hE hn j hOriginal (T.erase q) (Finset.mem_erase.mpr ⟨hjq.ne, hj⟩) hRightFew
  exact ⟨l, hl, q, hq, hlj, hjq, ne_of_gt (hShort.trans hEvL), ne_of_gt (hShort.trans hEvR)⟩

omit [DecidableRel E] in
/-- Every original source label survives when only the exceptional label is
processed. Its neighbours were selected in the actual winner, so neither has
an original subeligible row even before its own turn. -/
theorem prepared_singleton_exception_all_source_labels_eligible
    (hn : 491 ≤ n) (e : Fin N) (hOriginal : cost e false false false ≤ (n : ℚ) / 2 + 92)
    (T : Finset (Fin N)) (he : e ∈ T) (hShort : (signedOcc T e).2.1.length < 78 * lengths e)
    (hInitiallyEligible : ∀ j, 78 * lengths j ≤ (signedOcc ∅ j).2.1.length)
    (hWinnerFalseRows : ∀ j ∈ T, ∀ l q, 78 ≤ cost j l false q) :
    ∀ j, 78 * lengths j ≤ (signedOcc {e} j).2.1.length := by
  classical
  obtain ⟨left, hl, right, hr, hle, her, _, _⟩ :=
    prepared_ineligible_processed_has_two_effective_neighbours hSigned hTables hE hn e hOriginal T
        he hShort
  intro j
  by_cases hje : j = e
  · subst j
    apply (prepared_processed_length_gt_seventyeight_of_at_most_one_neighbour
      hSigned hTables hE hn e hOriginal {e} (Finset.mem_singleton_self e) ?_).le
    simp only [Finset.erase_singleton, Finset.filter_empty, Finset.card_empty, Nat.zero_le]
  · by_cases hed : E e j
    · have hjT : j ∈ T := by
        rcases (hE e j).mp hed with hj | hj
        · rw [hj.unique_right her]
          exact hr
        · rw [hj.unique_left hle]
          exact hl
      obtain ⟨l, q, hrow⟩ := hTables.exists_row_at_corner {e} j
      simp only [Finset.mem_singleton, ite_eq_right hje] at hrow
      have hsmall := hWinnerFalseRows j hjT l q
      rw [← hrow] at hsmall
      have hmul := (le_div_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j))).mp hsmall
      apply (Nat.cast_le (α := ℚ)).mp
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmul
    · have hFace := ((hSigned.face ∅ e (Finset.notMem_empty _) j hje).noninteracting hed).1
      simp only [Finset.insert_empty] at hFace
      rw [hFace]
      exact hInitiallyEligible j

end

open scoped symmDiff

/-- At a singleton rebase, two effective mapped neighbours occupy both
possible slots for a birth. Consequently every new label is mapped. -/
theorem rank_singleton_rebase_surjective_of_two_effective_neighbours
    {m n r N M K : ℕ} {lengths : Fin M → ℕ}
    {words : Finset (Fin M) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin M) → Fin M →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {oldOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin M) → Fin M → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin M) → Fin M → List (Fin m × Bool)}
    {sideCores : Fin M → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin M → Bool → FreeGroup (Fin m)}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r M (fun x y => x ⋖ y ∨ y ⋖ x)
      lengths words familyOcc familyRoots signedOcc signedRoots signedLeft signedRight sideCores
          sideCoreRoots)
    (f : Fin K → Fin N) (g : Fin K → Fin M) (hg : StrictMono g)
    (l c q : Fin K) (hl : l < c) (hq : c < q)
    (hCube : ∀ T : Finset (Fin K), ∀ k,
      oldOcc (T.image f) (f k) = signedOcc ({g c} ∆ T.image g) (g k))
    (hEffective : ∀ i ∈ ({l, q} : Finset (Fin K)), ∃ T : Finset (Fin K), i ∉ T ∧
      (oldOcc ((insert i T).image f) (f c)).2.1.length ≠ (oldOcc (T.image f) (f c)).2.1.length)
    (hOriginal : ∀ j, 78 * lengths j ≤ (signedOcc ∅ j).2.1.length)
    (hMissing : ∀ j, (∀ k, g k ≠ j) → (signedOcc {g c} j).2.1.length < 78 * lengths j) :
    Function.Surjective g := by
  have hEffect (i : Fin K) (hi : i ∈ ({l, q} : Finset (Fin K))) (hne : i ≠ c) :
      g i ⋖ g c ∨ g c ⋖ g i := by
    by_contra hNot
    obtain ⟨T, hiT, hChange⟩ := hEffective i hi
    have hne' : g i ≠ g c := fun heq => hne (hg.injective heq)
    have htoggle := toggle_shifted_image_eq g hg.injective {g c} T i hiT
    have hFace := (rank_certification_signed_toggle_transport hSigned
      ({g c} ∆ T.image g) (g i) (g c) hne').noninteracting hNot
    rw [htoggle] at hFace
    apply hChange
    rw [hCube (insert i T) c, hCube T c, hFace.1]
  have hLeft : g l ⋖ g c := (hEffect l (Finset.mem_insert_self _ _) hl.ne).resolve_right
    (fun h => (not_lt_of_ge (hg hl).le) h.lt)
  have hRight : g c ⋖ g q := (hEffect q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
      hq.ne.symm).resolve_left
    (fun h => (not_lt_of_ge (hg hq).le) h.lt)
  intro j
  by_contra hNo
  have hNot (k : Fin K) : g k ≠ j := fun heq => hNo ⟨k, heq⟩
  have hNear : g c ⋖ j ∨ j ⋖ g c := by
    by_contra hNotNear
    have hFace := (hSigned.face ∅ (g c) (Finset.notMem_empty _) j (hNot c).symm).noninteracting
        hNotNear
    have hSame := congrArg List.length hFace.1
    simp only [Finset.insert_empty] at hSame
    have hTiny := hMissing j hNot
    rw [hSame] at hTiny
    exact hTiny.not_ge (hOriginal j)
  rcases hNear with hj | hj
  · exact hNot q (hRight.unique_right hj)
  · exact hNot l (hLeft.unique_left hj)

end BurnsideX.Proof
