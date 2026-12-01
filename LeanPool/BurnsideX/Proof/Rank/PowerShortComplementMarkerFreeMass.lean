/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Word.CyclicPair

public import LeanPool.BurnsideX.ART.Word.FinitePairedCostBudget
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Marker-free retained arcs in the actual short-complement period -/


@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

private theorem short_complement_marker_free_period_mass_le_of_retained_cap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (seam P capLeft v capRight own arcBefore commonArc arcAfter : List (Fin m × Bool))
    (hArcBefore : arcBefore <:+: P ++ capLeft ++ v ++ capRight ++ own)
    (hRotation : List.IsRotated (seam ++ arcBefore ++ commonArc ++ arcAfter) A.toWord)
    (hFree : ∀ F ∈ [seam, P, capLeft, capRight, commonArc, arcAfter],
      ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: F)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (Ka Kb : ℕ)
    (hv : v <:+: (List.replicate Ka a.toWord).flatten)
    (hown : own <:+: (List.replicate Kb b.toWord).flatten)
    (hvShort : v.length < 168 * a.toWord.length)
    (retained bound : ℕ) (hRetained : 32 ≤ retained) (hBoundEmpty : 350 ≤ bound)
    (hBoundRetained : retained + 199 ≤ bound)
    (hvRetained : commonArc ≠ [] → v.length < retained * a.toWord.length)
    (hownShort : own.length < 30 * b.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    (∑ p ∈ s, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤ bound := by
  classical
  obtain ⟨PL, vPart, RO, hArc, hPL, hvPart, hRO⟩ := exists_infix_three_parts
    arcBefore (P ++ capLeft) v (capRight ++ own)
      (by simpa only [List.append_assoc] using hArcBefore)
  obtain ⟨pPart, lPart, hPLword, hpPart, hlPart⟩ := exists_infix_append_split PL P capLeft hPL
  obtain ⟨rPart, ownPart, hROword, hrPart, hownPart⟩ := exists_infix_append_split RO capRight own
      hRO
  have hArcWord : arcBefore = pPart ++ lPart ++ vPart ++ rPart ++ ownPart := by
    simp only [hArc, hPLword, hROword, List.append_assoc]
  have hFreePart (F G : List (Fin m × Bool))
      (hFG : F <:+: G) (hG : G ∈ [seam, P, capLeft, capRight, commonArc, arcAfter]) :
      ∀ d : FreeGroup (Fin m), d ^ n ∈ relators n r →
        ¬(List.replicate 15 d.toWord).flatten <:+: F := by
    intro d hd hIn
    exact hFree G hG d hd (hIn.trans hFG)
  have hSixtyFour : (32 : ℚ) + 32 = 64 := (Nat.cast_add 32 32).symm
  have hFractionBudget (F : List (Fin m × Bool)) (d : FreeGroup (Fin m)) (K T : ℕ)
      (hT : 32 ≤ T) (hd : d ^ n ∈ relators n r)
      (hF : F <:+: (List.replicate K d.toWord).flatten)
      (hShort : F.length < T * d.toWord.length) :
      ∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n r ∧
        F <:+: (List.replicate K a.toWord).flatten ∧
        max ((F.length : ℚ) / a.toWord.length + 32) 64 ≤ (T : ℚ) + 32 := by
    have hnPos : 0 < n := (Nat.zero_lt_succ 490).trans_le hbound
    have hdPos : (0 : ℚ) < d.toWord.length := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n r hnPos hr d hd).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp hz)))
    have hmeasure : (F.length : ℚ) / d.toWord.length < T := by
      apply (div_lt_iff₀ hdPos).mpr
      simpa only [Nat.cast_mul] using
        (Nat.cast_lt.mpr hShort : (F.length : ℚ) < ((T * d.toWord.length : ℕ) : ℚ))
    have hFloor : (64 : ℚ) ≤ (T : ℚ) + 32 := by
      rw [← hSixtyFour]
      exact add_le_add_left (Nat.cast_le.mpr hT) 32
    exact ⟨d, K, hd, hF, max_le (add_le_add_left hmeasure.le 32) hFloor⟩
  have hSeam := hFree seam List.mem_cons_self
  have hP := hFreePart pPart P hpPart (List.mem_cons_of_mem _ List.mem_cons_self)
  have hL := hFreePart lPart capLeft hlPart
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hR := hFreePart rPart capRight hrPart
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hCommon := hFree commonArc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hAfter := hFree arcAfter (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  rcases hExclusive with hEmptyV | hEmptyOwn
  · have hvPartEmpty : vPart = [] := List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (by simpa only [hEmptyV, List.length_nil] using hvPart.length_le))
    let pieces : List (List (Fin m × Bool) × ℚ) :=
      [(seam, 30), (pPart, 30), (lPart, 30), (rPart, 30),
        (ownPart, 64), (commonArc, 30), (arcAfter, 30)]
    have hrot : List.IsRotated (pieces.map Prod.fst).flatten A.toWord := by
      simpa only [pieces, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, hArcWord, hvPartEmpty, List.append_assoc, List.nil_append] using hRotation
    have hbudget := rank_occurrence_sum_le_rotated_piece_budgets m n hm hn hbound r hr hprev
      A s hdata pieces (List.cons_ne_nil _ _) (by
        intro w hw
        simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨rfl, hSeam⟩
        · exact Or.inl ⟨rfl, hP⟩
        · exact Or.inl ⟨rfl, hL⟩
        · exact Or.inl ⟨rfl, hR⟩
        · apply Or.inr
          obtain ⟨d, K, hd, hF, hPartBudget⟩ :=
            hFractionBudget ownPart b Kb 32 le_rfl hb (hownPart.trans hown)
              (hownPart.length_le.trans_lt
                (hownShort.trans_le (Nat.mul_le_mul_right _ (Nat.le_add_right 30 2))))
          exact ⟨d, K, hd, hF, hPartBudget.trans hSixtyFour.le⟩
        · exact Or.inl ⟨rfl, hCommon⟩
        · exact Or.inl ⟨rfl, hAfter⟩) hrot
    have hBound : (244 : ℚ) ≤ bound :=
      Nat.cast_le.mpr ((Nat.le_add_right 244 106).trans hBoundEmpty)
    have hSum : (pieces.map Prod.snd).sum = (244 : ℚ) :=
      (Nat.cast_list_sum (R := ℚ) [30, 30, 30, 30, 64, 30, 30]).symm
    exact (hSum ▸ hbudget).trans hBound
  · have hownPartEmpty : ownPart = [] := List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (by simpa only [hEmptyOwn, List.length_nil] using hownPart.length_le))
    let commonPieces : List (List (Fin m × Bool) × ℚ) :=
      if commonArc = [] then [] else [(commonArc, 30)]
    let fractionBudget : ℚ := if commonArc = [] then 200 else (retained : ℚ) + 32
    let firstPieces : List (List (Fin m × Bool) × ℚ) :=
      [(seam, 30), (pPart, 30), (lPart, 30), (vPart, fractionBudget), (rPart, 30)]
    let pieces := firstPieces ++ (commonPieces ++ [(arcAfter, 30)])
    have hCommonWord : (commonPieces.map Prod.fst).flatten = commonArc := by
      by_cases hEmpty : commonArc = []
      · simp only [commonPieces, ite_eq_left hEmpty, List.map_nil, List.flatten_nil, hEmpty]
      · simp only [commonPieces, ite_eq_right hEmpty, List.map_cons, List.map_nil,
          List.flatten_cons,
          List.flatten_nil, List.append_nil]
    have hrot : List.IsRotated (pieces.map Prod.fst).flatten A.toWord := by
      simpa only [pieces, firstPieces, List.map_append, List.flatten_append, hCommonWord,
          List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hArcWord, hownPartEmpty,
        List.append_assoc] using hRotation
    have hbudget := rank_occurrence_sum_le_rotated_piece_budgets m n hm hn hbound r hr hprev
      A s hdata pieces (List.cons_ne_nil _ _) (by
        intro w hw
        change w ∈ firstPieces ++ (commonPieces ++ [(arcAfter, 30)]) at hw
        rcases List.mem_append.mp hw with hFirst | hRest
        · simp only [firstPieces, List.mem_cons, List.not_mem_nil, or_false] at hFirst
          rcases hFirst with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨rfl, hSeam⟩
          · exact Or.inl ⟨rfl, hP⟩
          · exact Or.inl ⟨rfl, hL⟩
          · apply Or.inr
            by_cases hEmpty : commonArc = []
            · have hBudget : fractionBudget = (168 : ℚ) + 32 :=
                (ite_eq_left hEmpty).trans (Nat.cast_add 168 32)
              rw [show (vPart, fractionBudget).2 = (168 : ℚ) + 32 from hBudget]
              exact hFractionBudget vPart a Ka 168 (Nat.le_add_right 32 136) ha (hvPart.trans hv)
                (hvPart.length_le.trans_lt hvShort)
            · have hBudget : fractionBudget = (retained : ℚ) + 32 := ite_eq_right hEmpty
              rw [show (vPart, fractionBudget).2 = (retained : ℚ) + 32 from hBudget]
              exact hFractionBudget vPart a Ka retained hRetained ha (hvPart.trans hv)
                (hvPart.length_le.trans_lt (hvRetained hEmpty))
          · exact Or.inl ⟨rfl, hR⟩
        · rcases List.mem_append.mp hRest with hArc | hEnd
          · by_cases hEmpty : commonArc = []
            · simp only [commonPieces, ite_eq_left hEmpty, List.not_mem_nil] at hArc
            · simp only [commonPieces, ite_eq_right hEmpty, List.mem_cons, List.not_mem_nil,
                or_false] at hArc
              subst w
              exact Or.inl ⟨rfl, hCommon⟩
          · rw [List.mem_singleton] at hEnd
            subst w
            exact Or.inl ⟨rfl, hAfter⟩) hrot
    by_cases hEmpty : commonArc = []
    · apply hbudget.trans
      simp only [pieces, firstPieces, commonPieces, fractionBudget, ite_eq_left hEmpty]
      have hSum :
          (([30, 30, 30, 200, 30, 30] : List ℕ).map (fun c => (c : ℚ))).sum = 350 :=
        (Nat.cast_list_sum (R := ℚ) [30, 30, 30, 200, 30, 30]).symm
      exact hSum.le.trans (Nat.cast_le.mpr hBoundEmpty)
    · let blocks : List (List (Fin m × Bool) × ℚ) :=
        [(seam ++ pPart, 46), (lPart, 30), (vPart, (retained : ℚ) + 32), (rPart, 30),
            (commonArc ++ arcAfter, 46)]
      have hr' : List.IsRotated (blocks.map Prod.fst).flatten A.toWord := by
        simpa only [blocks, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, hArcWord, hownPartEmpty, List.append_assoc] using hRotation
      have h := rank_occurrence_sum_le_paired_piece_budgets m n hm hn hbound r hr hprev
        A s hdata blocks (List.cons_ne_nil _ _) (by
          intro t ht
          simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨seam, pPart, rfl, rfl, hSeam, hP⟩
          · exact Or.inr (Or.inl ⟨rfl, hL⟩)
          · apply Or.inr ∘ Or.inr
            exact hFractionBudget vPart a Ka retained hRetained ha (hvPart.trans hv)
              (hvPart.length_le.trans_lt (hvRetained hEmpty))
          · exact Or.inr (Or.inl ⟨rfl, hR⟩)
          · exact Or.inl ⟨commonArc, arcAfter, rfl, rfl, hCommon, hAfter⟩) hr'
      have hLeft : ([46, 30] : List ℚ).sum = 76 :=
        (Nat.cast_list_sum (R := ℚ) [46, 30]).symm
      have hRight : ([30, 46] : List ℚ).sum = 76 :=
        (Nat.cast_list_sum (R := ℚ) [30, 46]).symm
      have h108 : (32 : ℚ) + 76 = 108 := (Nat.cast_add (R := ℚ) 32 76).symm
      have h184 : (76 : ℚ) + 108 = 184 := (Nat.cast_add (R := ℚ) 76 108).symm
      have h199 : (184 : ℚ) + 15 = 199 := (Nat.cast_add (R := ℚ) 184 15).symm
      have hSum : (blocks.map Prod.snd).sum = (retained : ℚ) + 184 := by
        change (([46, 30] : List ℚ) ++ ((retained : ℚ) + 32) :: [30, 46]).sum = _
        rw [List.sum_append, hLeft, List.sum_cons, hRight, add_assoc (retained : ℚ) 32 76,
          h108, add_left_comm 76 (retained : ℚ), h184]
      apply h.trans
      rw [hSum, add_assoc, h199]
      simpa only [Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hBoundRetained

/-- Paired free pieces bound the retained mass by 352. -/
theorem short_complement_marker_free_period_mass_le_352 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (seam P capLeft v capRight own arcBefore commonArc arcAfter : List (Fin m × Bool))
    (hArcBefore : arcBefore <:+: P ++ capLeft ++ v ++ capRight ++ own)
    (hRotation : List.IsRotated (seam ++ arcBefore ++ commonArc ++ arcAfter) A.toWord)
    (hFree : ∀ F ∈ [seam, P, capLeft, capRight, commonArc, arcAfter],
      ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: F)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (Ka Kb : ℕ)
    (hv : v <:+: (List.replicate Ka a.toWord).flatten)
    (hown : own <:+: (List.replicate Kb b.toWord).flatten)
    (hvShort : v.length < 168 * a.toWord.length)
    (hvRetained : commonArc ≠ [] → v.length < 153 * a.toWord.length)
    (hownShort : own.length < 30 * b.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    (∑ p ∈ s, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤ 352 :=
  short_complement_marker_free_period_mass_le_of_retained_cap m n hm hn hbound r hr hprev A s
      hdata seam P capLeft v capRight own
    arcBefore commonArc arcAfter hArcBefore hRotation hFree a b ha hb Ka Kb hv hown hvShort
    153 352 (Nat.le_add_right 32 121) (Nat.le_add_right 350 2) le_rfl
    hvRetained hownShort hExclusive

/-- The 365 estimate follows from the paired-piece estimate. -/
theorem short_complement_marker_free_period_mass_le_365 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (seam P capLeft v capRight own arcBefore commonArc arcAfter : List (Fin m × Bool))
    (hArcBefore : arcBefore <:+: P ++ capLeft ++ v ++ capRight ++ own)
    (hRotation : List.IsRotated (seam ++ arcBefore ++ commonArc ++ arcAfter) A.toWord)
    (hFree : ∀ F ∈ [seam, P, capLeft, capRight, commonArc, arcAfter],
      ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: F)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (Ka Kb : ℕ)
    (hv : v <:+: (List.replicate Ka a.toWord).flatten)
    (hown : own <:+: (List.replicate Kb b.toWord).flatten)
    (hvShort : v.length < 168 * a.toWord.length)
    (hvRetained : commonArc ≠ [] → v.length < 153 * a.toWord.length)
    (hownShort : own.length < 30 * b.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    (∑ p ∈ s, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤ 365 :=
  (short_complement_marker_free_period_mass_le_352 m n hm hn hbound r hr hprev A s hdata seam P
      capLeft v capRight own
    arcBefore commonArc arcAfter hArcBefore hRotation hFree a b ha hb Ka Kb hv hown hvShort
    hvRetained hownShort hExclusive).trans ((Nat.cast_le (α := ℚ)).mpr (Nat.le_add_right 352 13))

/-- The same paired-piece argument bounds the mass by 380 when the
retained fractional segment has only the larger bound. -/
theorem short_complement_marker_free_period_mass_le_380 (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m))
    (s : Finset ((List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
      FreeGroup (Fin m)))
    (hdata : ∀ p ∈ s, IsMaximalRankOccurrence n r A p.1.1 p.1.2.1 p.1.2.2 ∧
      p.2 ^ n ∈ relators n r ∧ ∃ K : ℕ,
        p.1.2.1 <+: (List.replicate K p.2.toWord).flatten ∧
        (47 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length)
    (seam P capLeft v capRight own arcBefore commonArc arcAfter : List (Fin m × Bool))
    (hArcBefore : arcBefore <:+: P ++ capLeft ++ v ++ capRight ++ own)
    (hRotation : List.IsRotated (seam ++ arcBefore ++ commonArc ++ arcAfter) A.toWord)
    (hFree : ∀ F ∈ [seam, P, capLeft, capRight, commonArc, arcAfter],
      ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: F)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (Ka Kb : ℕ)
    (hv : v <:+: (List.replicate Ka a.toWord).flatten)
    (hown : own <:+: (List.replicate Kb b.toWord).flatten)
    (hvShort : v.length < 168 * a.toWord.length)
    (hownShort : own.length < 30 * b.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    (∑ p ∈ s, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤ 380 :=
  short_complement_marker_free_period_mass_le_of_retained_cap m n hm hn hbound r hr hprev A s
      hdata seam P capLeft v capRight own
    arcBefore commonArc arcAfter hArcBefore hRotation hFree a b ha hb Ka Kb hv hown hvShort
    168 380 (Nat.le_add_right 32 136) (Nat.le_add_right 350 30)
    (Nat.le_add_right 367 13) (fun _ => hvShort) hownShort hExclusive

/-- When the entire new mass fits the birth budget, zero literal credit
is sufficient; reserve the designated original mark as removed mass. -/
theorem finite_paired_cost_budget_of_small_new_sum {α β : Type*} [DecidableEq β]
    (new : Finset α) (old : Finset β) (newCost : α → ℚ) (oldCost : β → ℚ)
    (source : β) (hSource : source ∈ old)
    (hOldNonnegative : ∀ q ∈ old, 0 ≤ oldCost q)
    (removed born : ℚ) (hRemoved : removed ≤ oldCost source)
    (hBorn : (∑ p ∈ new, newCost p) ≤ born) :
    FinitePairedCostBudgetHypotheses new old newCost oldCost
      (fun _ _ => 0) newCost (fun q => if q = source then oldCost q else 0) removed born := by
  refine ⟨?_, ?_, ?_, hBorn⟩
  · intro p _hp
    simp only [Finset.sum_const_zero, zero_add, le_refl]
  · intro q hq
    simp only [Finset.sum_const_zero, zero_add]
    split_ifs
    · exact le_rfl
    · exact hOldNonnegative q hq
  · simpa only [Finset.sum_ite_eq', hSource, ite_true] using hRemoved

/-- The marker-free actual arc supplies the original finite budget with
zero credit. The old mark is the supplied original source mark; no
normalization of its period or weakening of the removed mass is used. -/
theorem exists_short_complement_zero_credit_budget_of_marker_free_arc (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (D C sourceRoot : FreeGroup (Fin m)) (u tail : List (Fin m × Bool))
    (hC : FreeGroup.IsCyclicallyReduced C.toWord)
    (hSource : (([], u, tail), sourceRoot) ∈
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr D 47 (by norm_num)).toFinset)
    (hRemoved : (n : ℚ) - 138 ≤ (u.length : ℚ) / sourceRoot.toWord.length)
    (seam P capLeft v capRight own arcBefore commonArc arcAfter : List (Fin m × Bool))
    (hArcBefore : arcBefore <:+: P ++ capLeft ++ v ++ capRight ++ own)
    (hRotation : List.IsRotated (seam ++ arcBefore ++ commonArc ++ arcAfter) C.toWord)
    (hFree : ∀ F ∈ [seam, P, capLeft, capRight, commonArc, arcAfter],
      ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: F)
    (a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (Ka Kb : ℕ)
    (hv : v <:+: (List.replicate Ka a.toWord).flatten)
    (hown : own <:+: (List.replicate Kb b.toWord).flatten)
    (hvShort : v.length < 168 * a.toWord.length)
    (hvRetained : commonArc ≠ [] → v.length < 153 * a.toWord.length)
    (hownShort : own.length < 30 * b.toWord.length)
    (hExclusive : v = [] ∨ own = []) :
    let O := (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m);
    ∀ k : ℕ, ∃ j : ℕ,
      let newMarks := (finite_maximal_rank_occurrences_at_least n r (by omega)
        hr (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset;
      let oldMarks := (finite_maximal_rank_occurrences_at_least n r (by omega)
        hr (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset;
      ∃ credit : O → O → ℚ, ∃ birth loss : O → ℚ,
        FinitePairedCostBudgetHypotheses newMarks oldMarks
          (fun p => (p.1.2.1.length : ℚ) / p.2.toWord.length)
          (fun q => (q.1.2.1.length : ℚ) / q.2.toWord.length)
          credit birth loss ((n : ℚ) - 138) 352 ∧
        (∀ p ∈ newMarks, 0 ≤ birth p) ∧ (∀ q ∈ oldMarks, 0 ≤ loss q) ∧
        (∀ p ∈ newMarks, ∀ q ∈ oldMarks, 0 ≤ credit p q) ∧
        (∀ p ∈ newMarks, ∀ q ∈ oldMarks, 0 < credit p q →
          ∃ trace P₀ P₁ Q₀ Q₁ : List (Fin m × Bool),
            p.1.2.1 = P₀ ++ trace ++ P₁ ∧ q.1.2.1 = Q₀ ++ trace ++ Q₁ ∧
            p.2.toWord.length = q.2.toWord.length ∧
            credit p q = (trace.length : ℚ) / p.2.toWord.length) := by
  classical
  intro resultOcc targetCut
  refine ⟨0, ?_⟩
  simp only [List.rotate_zero, FreeGroup.mk_toWord]
  let target : FreeGroup (Fin m) := FreeGroup.mk (C.toWord.rotate targetCut)
  let Occ := (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) × FreeGroup (Fin m)
  let newMarks := (finite_maximal_rank_occurrences_at_least n r (by omega)
    hr target 47 (by norm_num)).toFinset
  let oldMarks := (finite_maximal_rank_occurrences_at_least n r (by omega)
    hr D 47 (by norm_num)).toFinset
  let weight (p : Occ) : ℚ := (p.1.2.1.length : ℚ) / p.2.toWord.length
  let source : Occ := (([], u, tail), sourceRoot)
  let loss (q : Occ) : ℚ := @ite ℚ (q = source) (Classical.propDecidable (q = source)) (weight q) 0
  have hTargetWord : target.toWord = C.toWord.rotate targetCut :=
    FreeGroup.toWord_mk.trans (cyclicallyReduced_rotate C.toWord hC targetCut).isReduced.reduce_eq
  have hrot : List.IsRotated (seam ++ arcBefore ++ commonArc ++ arcAfter) target.toWord := by
    rw [hTargetWord]
    exact hRotation.trans ⟨targetCut, rfl⟩
  have hNewMass : newMarks.sum weight ≤ 352 :=
    short_complement_marker_free_period_mass_le_352 m n hm hn hbound r hr hprev target newMarks
      (fun p hp => (finite_maximal_rank_occurrences_at_least n r (by omega)
        hr target 47 (by norm_num)).mem_toFinset.mp hp)
      seam P capLeft v capRight own arcBefore commonArc arcAfter hArcBefore hrot hFree
      a b ha hb Ka Kb hv hown hvShort hvRetained hownShort hExclusive
  refine ⟨(fun _ _ => 0), weight, loss, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [loss] using finite_paired_cost_budget_of_small_new_sum newMarks oldMarks weight
      weight source hSource
      (fun q _hq => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      ((n : ℚ) - 138) 352 hRemoved hNewMass
  · intro p _hp
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro q _hq
    dsimp only [loss]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro p _hp q _hq
    exact le_rfl
  · intro p _hp q _hq hPositive
    norm_num at hPositive

end BurnsideX.Proof
