/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CenteredMaskPath
public import LeanPool.BurnsideX.Proof.Semicanonical.SignedMaskBoundedChain
public import LeanPool.BurnsideX.Proof.Semicanonical.ProcessedMeasureRows
public import LeanPool.BurnsideX.Proof.Semicanonical.RebasedWinnerSideBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # A bounded actual path from a prepared source to its chosen output

An exceptional original row is visited first. The visited labels then form
an interval, so every pending target label has at most one changed neighbour.
A label whose own bit already agrees with the target is controlled directly
by the target bound and the two-ended diameter. No choice of the exceptional
label is imposed on the actual winner mask.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART

section

variable {m n r N : ℕ} {A : FreeGroup (Fin m)}
  {E : Fin N → Fin N → Prop} [DecidableRel E] {lengths : Fin N → ℕ}
  {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
  {words : Finset (Fin N) → FreeGroup (Fin m)}
  {familyOcc signedOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {familyRoots signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {familyLeft familyRight signedLeft signedRight :
    Finset (Fin N) → Fin N → List (Fin m × Bool)}
  {sideOcc : Finset (Fin N) → Fin N →
    List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
  {sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
  {sideCores : Fin N → Bool → List (Fin m × Bool)}
  {sideCoreRoots : Fin N → Bool → FreeGroup (Fin m)}
  {cost : Fin N → Bool → Bool → Bool → ℚ}
  (hCert : RankCertificationFamilyHypotheses m n r N A E lengths cores coreRoots
    words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
  (hSigned : RankCertificationSignedFamilyHypotheses m n r N E lengths words familyOcc familyRoots
    signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
  (hTables : RankCertificationMeasureTablesHypotheses m n N lengths signedOcc cost)

include hSigned hTables

omit [DecidableRel E] in
/-- An unprocessed label with no changed neighbour on one side differs
from its original row by fewer than31 periods. -/
theorem rank_signed_unprocessed_measure_lt_of_one_side_empty
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (M : Finset (Fin N)) (j : Fin N) (hj : j ∉ M)
    (hfew : (∀ a : Fin N, a ⋖ j → a ∉ M) ∨ (∀ b : Fin N, j ⋖ b → b ∉ M)) :
    ((signedOcc M j).2.1.length : ℚ) / lengths j < cost j false false false + 31 := by
  classical
  let adjacent := M.filter (E j)
  have hsub : M ⊆ Finset.univ.erase j := by
    intro k hk
    exact Finset.mem_erase.mpr ⟨fun hkj => hj (hkj ▸ hk), Finset.mem_univ k⟩
  have hLocal := (rank_certification_signed_side_locality hSigned hE false j M hsub).1
  simp only [Bool.false_eq_true, ite_false] at hLocal
  have hCard : adjacent.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haM, haE⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbM, hbE⟩ := Finset.mem_filter.mp hb
    rcases hfew with hLeft | hRight
    · have ha' := ((hE j a).mp haE).resolve_right (fun h => hLeft a h haM)
      have hb' := ((hE j b).mp hbE).resolve_right (fun h => hLeft b h hbM)
      exact ha'.unique_right hb'
    · have ha' := ((hE j a).mp haE).resolve_left (fun h => hRight a h haM)
      have hb' := ((hE j b).mp hbE).resolve_left (fun h => hRight b h hbM)
      exact ha'.unique_left hb'
  have hEmpty := rank_certification_measure_of_mask hTables ∅ j false false false
    (by simp only [Finset.notMem_empty, Bool.false_eq_true])
    (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
    (fun _ _ => by simp only [Finset.notMem_empty, Bool.false_eq_true])
  rw [hLocal]
  change ((signedOcc adjacent j).2.1.length : ℚ) / lengths j < _
  by_cases hempty : adjacent = ∅
  · rw [hempty, hEmpty]
    exact lt_add_of_pos_right _ (Nat.cast_pos.mpr (Nat.succ_pos 30))
  · have hpos : 0 < adjacent.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp
      (le_antisymm hCard (Nat.succ_le_of_lt hpos))
    have hkM : k ∈ M := (Finset.mem_filter.mp
      (show k ∈ adjacent by rw [hk]; exact Finset.mem_singleton_self k)).1
    have hne : k ≠ j := fun hkj => hj (hkj ▸ hkM)
    have hMove := (rank_certification_signed_toggle_measure_bounds hSigned hTables ∅ k j hne).2
    simp only [Finset.notMem_empty, ite_false, Finset.insert_empty, hEmpty] at hMove
    rw [hk]
    exact hMove

omit [DecidableRel E] in
/-- Matching the target own bit controls the side at every neighbour
configuration, without requiring the intermediate word to be bounded first. -/
theorem rank_signed_measure_lt_target_of_same_own_bit
    (hn : 0 < n) (hr : 0 < r) (T M : Finset (Fin N)) (j : Fin N)
    (hown : j ∈ M ↔ j ∈ T) (κ : ℚ)
    (hT : ¬HasLargeRankPower n r κ (words T)) :
    ((signedOcc M j).2.1.length : ℚ) / lengths j < κ + 62 := by
  classical
  obtain ⟨lM, qM, hM⟩ := hTables.exists_row_at_corner M j
  obtain ⟨lT, qT, hTrow⟩ := hTables.exists_row_at_corner T j
  have hbit : (if j ∈ M then true else false) = (if j ∈ T then true else false) :=
    if_congr hown rfl rfl
  rw [hbit] at hM
  have hlength := (hSigned.side T j).length_le_of_no_large_rank_power hn hr κ hT
  have hbound : cost j lT (if j ∈ T then true else false) qT ≤ κ := by
    rw [← hTrow]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j))).mpr hlength
  rw [hM]
  exact (hTables.diameter j (if j ∈ T then true else false) lM qM lT qT).1.trans_le
    (add_le_add hbound le_rfl)


include hCert

/-- If at most one original marked row exceeds `n - 169`, the actual
chosen output is joined to the source by turns whose intermediate words
remain in the `n - 123` stability domain. The exceptional label is the
first visited label, whether or not the actual output selected it. -/
theorem rank_signed_mask_mu_chain_of_unique_large
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    (T : Finset (Fin N))
    (hSource : ¬HasLargeRankPower n r ((n : ℚ) - 123) (words ∅))
    (hTarget : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) (words T))
    (hUniqueLarge : ∀ i j, (n : ℚ) - 169 < cost i false false false →
      (n : ℚ) - 169 < cost j false false false → i = j) :
    Relation.ReflTransGen (fun X Y =>
      (X ∈ canonicalWords n (r - 1) ∧ ¬HasLargeRankPower n r ((n : ℚ) - 123) X) ∧
      (Y ∈ canonicalWords n (r - 1) ∧ ¬HasLargeRankPower n r ((n : ℚ) - 123) Y) ∧
        IsRankTurnAtLeast n r 15 X Y) (words ∅) (words T) := by
  classical
  by_cases hTempty : T = ∅
  · rw [hTempty]
  · have hexception : ∃ e : Fin N, ∀ j, j ≠ e → cost j false false false ≤ (n : ℚ) - 169 := by
      by_cases hex : ∃ e : Fin N, (n : ℚ) - 169 < cost e false false false
      · obtain ⟨e, he⟩ := hex
        exact ⟨e, fun j hne => le_of_not_gt (fun hj => hne (hUniqueLarge j e hj he))⟩
      · obtain ⟨e, _⟩ := Finset.nonempty_iff_ne_empty.mpr hTempty
        exact ⟨e, fun j _ => le_of_not_gt (fun hj => hex ⟨j, hj⟩)⟩
    obtain ⟨e, hSmallOther⟩ := hexception
    obtain ⟨mix, hzero, hlast, hsub, hPending, hsteps⟩ :=
      CenteredMaskPath.exists_centered_insertion_path e T
    let P := fun X : FreeGroup (Fin m) => X ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r ((n : ℚ) - 123) X
    have hnpos : 0 < n := (Nat.succ_pos 0).trans_le ((Nat.le_add_right 1 490).trans hbound)
    have h140 : (140 : ℚ) ≤ (n : ℚ) - 123 := by
      apply (le_sub_iff_add_le).mpr
      simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr
        (show 140 + 123 ≤ n from (Nat.le_add_right 263 228).trans hbound)
    have hTargetBudget : (n : ℚ) / 2 + 46 + 62 ≤ (n : ℚ) - 123 :=
      (auxiliary_half_add_add_le_sub_iff n 46 62 123).mpr
        ((Nat.le_add_right 462 29).trans hbound)
    have hPendingBudget : (n : ℚ) - 169 + 31 ≤ (n : ℚ) - 123 := by
      have h169 : (138 : ℚ) + 31 = 169 := (Nat.cast_add 138 31).symm
      rw [← h169, sub_add_eq_sub_sub, sub_add_cancel]
      exact sub_le_sub_left ((Nat.cast_le (α := ℚ)).mpr (Nat.le_add_right 123 15)) _
    have hdomain (k : ℕ) : P (words (mix k)) := by
      refine ⟨(hCert.stage (mix k)).canonical, ?_⟩
      by_cases hk : k = 0
      · rw [hk, hzero]
        exact hSource
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        apply not_hasLargeRankPower_of_signed_bounds hCert hSigned hm hn hbound hr hprev
          (mix k) ((n : ℚ) - 123) h140
        intro j
        apply (div_le_iff₀ (Nat.cast_pos.mpr (hTables.period_pos j))).mp
        by_cases hjT : j ∈ T
        · by_cases hjM : j ∈ mix k
          · exact (rank_signed_measure_lt_target_of_same_own_bit hSigned hTables
              hnpos hr T (mix k) j (iff_of_true hjM hjT) _ hTarget).le.trans hTargetBudget
          · obtain ⟨hje, hfew⟩ := hPending k hkpos j hjT hjM
            have hrow := rank_signed_unprocessed_measure_lt_of_one_side_empty
              hSigned hTables hE (mix k) j hjM hfew
            exact hrow.le.trans ((add_le_add (hSmallOther j hje) le_rfl).trans hPendingBudget)
        · have hjM : j ∉ mix k := fun hj => hjT (hsub k hj)
          exact (rank_signed_measure_lt_target_of_same_own_bit hSigned hTables
            hnpos hr T (mix k) j (iff_of_false hjM hjT) _ hTarget).le.trans hTargetBudget
    have hstep (k : ℕ) (hk : k < N) :
        Relation.ReflTransGen (fun X Y => P X ∧ P Y ∧ IsRankTurnAtLeast n r 15 X Y)
          (words (mix k)) (words (mix (k + 1))) := by
      rcases hsteps k hk with heq | ⟨j, _, hj, heq⟩
      · rw [heq]
      · have hside := hSigned.side (mix k) j
        obtain ⟨J, hperiod⟩ := hside.fractional
        have hmeasure : (15 : ℚ) * ((signedRoots (mix k) j).toWord.length : ℚ) ≤
            ((signedOcc (mix k) j).2.1.length : ℚ) := by
          have hnat : 15 * (signedRoots (mix k) j).toWord.length ≤
              (signedOcc (mix k) j).2.1.length := by
            rw [hside.period_length]
            exact (Nat.mul_le_mul_right (lengths j) (Nat.le_succ 15)).trans hside.lower
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hnat
        apply Relation.ReflTransGen.single
        refine ⟨hdomain k, hdomain (k + 1), ?_⟩
        apply (isRankTurnAtLeast_iff n r 15 _ _).mpr
        refine ⟨hside.canonical, (signedOcc (mix k) j).1, (signedOcc (mix k) j).2.1,
          (signedOcc (mix k) j).2.2, signedRoots (mix k) j, J, hside.maximal,
          hside.relator, hperiod, hmeasure, ?_⟩
        rw [heq]
        simpa only [ite_eq_right hj] using hside.output
    have hprefix : ∀ k, k ≤ N →
        Relation.ReflTransGen (fun X Y => P X ∧ P Y ∧ IsRankTurnAtLeast n r 15 X Y)
          (words (mix 0)) (words (mix k)) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk
        exact (ih (Nat.le_of_succ_le hk)).trans (hstep k (Nat.lt_of_succ_le hk))
    have hpath := hprefix N le_rfl
    rw [hzero, hlast] at hpath
    exact hpath

end

end BurnsideX.Proof
