/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.SeamTraces
public import LeanPool.BurnsideX.Proof.Turns.PreservedMarkerContexts
public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodOverlapToggleBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface
public import LeanPool.BurnsideX.Proof.Turns.LargeOccurrence

/-! # Every other maximal occurrence lies outside a dominant seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The two actual sixteen-period traces of a dominant occurrence block
every other maximal occurrence from either boundary of the middle. -/
theorem IsMaximalRankOccurrence.outside_middle_of_distinct_two_trace_occurrence
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L u R M v T : List (Fin m × Bool))
    (hmaxU : IsMaximalRankOccurrence n r A L u R)
    (hmaxV : IsMaximalRankOccurrence n r A M v T)
    (hne : ¬(L = M ∧ u = v ∧ R = T))
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J left right : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hleft : L.length + 16 * a.toWord.length ≤ left)
    (hright : right + 16 * a.toWord.length ≤ L.length + u.length) :
    M.length + v.length < left ∨ right < M.length := by
  have hmeet := (maximal_rank_occurrence_intersection_lt_sixteen
    m n hm hn hbound r hr hprev A L u R M v T hmaxU hmaxV hne a b ha hb K J hu hv).1
  by_cases hstart : L.length ≤ M.length
  · have hend : L.length + u.length < M.length + v.length := by
      by_contra hnot
      exact hne (hmaxU.eq_of_interval_containment A L u R M v T hmaxV
        hstart (by omega))
    right
    simp only [min_eq_left hend.le, max_eq_right hstart] at hmeet
    omega
  · have hend : M.length + v.length < L.length + u.length := by
      by_contra hnot
      have heq := hmaxV.eq_of_interval_containment A M v T L u R hmaxU
        (by omega) (by omega)
      exact hne ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩
    left
    simp only [min_eq_right hend.le, max_eq_left (show M.length ≤ L.length by omega)] at hmeet
    omega

/-- A distinct maximal occurrence in a bounded/free/bounded seam is
bounded by the original outside bound itself, once the dominant occurrence
has sixteen periods in both outside contexts. No size of the other
occurrence is assumed. -/
theorem IsMaximalRankOccurrence.length_le_of_distinct_dominant_free_middle
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (q : ℕ) (A P S : FreeGroup (Fin m)) (Q : List (Fin m × Bool))
    (hword : A.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (L u R M v T : List (Fin m × Bool))
    (hmaxU : IsMaximalRankOccurrence n r A L u R)
    (hmaxV : IsMaximalRankOccurrence n r A M v T)
    (hne : ¬(L = M ∧ u = v ∧ R = T))
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hlarge : (κ + q + 16) * a.toWord.length ≤ (u.length : ℚ)) :
    (v.length : ℚ) ≤ κ * b.toWord.length := by
  have hwordU := ((isMaximalRankOccurrence_iff n r A L u R).mp hmaxU).2.1
  have hwordV := ((isMaximalRankOccurrence_iff n r A M v T).mp hmaxV).2.1
  obtain ⟨hleft, hright⟩ := bounded_free_middle_occurrence_has_two_long_traces
    m n hm hn hbound r hr hprev κ q A P S a Q hword hP hS hQ L u R ha K hu hwordU hlarge
  obtain hbefore | hafter := hmaxU.outside_middle_of_distinct_two_trace_occurrence
    m n hm hn hbound r hr hprev A L u R M v T hmaxV hne a b ha hb K J
      P.toWord.length (P.toWord.length + Q.length) hu hv hleft hright
  · have hvP : v <:+: P.toWord :=
      isInfix_of_literal_interval_containment A.toWord M v T [] P.toWord
        (Q ++ S.toWord) hwordV
        (by simpa only [List.nil_append, List.append_assoc] using hword)
        (by simp only [List.length_nil]; exact Nat.zero_le _)
        (by simp only [List.length_nil]; omega)
    exact rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ P b hP hb J v
      hvP hv.isInfix
  · have hlen := congrArg List.length hwordV
    have hlen' := congrArg List.length hword
    simp only [List.length_append] at hlen hlen'
    have hvS : v <:+: S.toWord :=
      isInfix_of_literal_interval_containment A.toWord M v T (P.toWord ++ Q) S.toWord []
        hwordV (by simpa only [List.append_nil] using hword)
        (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
    exact rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ S b hS hb J v
      hvS hv.isInfix

/-- If the dominant mark has half a period on both sides of the seam, a
distinct mark can penetrate less than fifteen of its own periods beyond
the adjacent bounded side. For comparable roots use Fine–Wilf; for a shorter competing root,
the half-period trace accounts for a full competing period. -/
theorem IsMaximalRankOccurrence.length_lt_add_fifteen_of_distinct_seam
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (q : ℕ) (A P S : FreeGroup (Fin m)) (Q : List (Fin m × Bool))
    (hword : A.toWord = P.toWord ++ Q ++ S.toWord)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate q b.toWord).flatten <:+: Q)
    (L u R M v T : List (Fin m × Bool))
    (hmaxU : IsMaximalRankOccurrence n r A L u R)
    (hmaxV : IsMaximalRankOccurrence n r A M v T)
    (hne : ¬(L = M ∧ u = v ∧ R = T))
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hlarge : (κ + q + 1 / 2) * a.toWord.length ≤ (u.length : ℚ)) :
    (v.length : ℚ) < (κ + 15) * b.toWord.length := by
  have hwordU := ((isMaximalRankOccurrence_iff n r A L u R).mp hmaxU).2.1
  have hwordV := ((isMaximalRankOccurrence_iff n r A M v T).mp hmaxV).2.1
  have hlarge' : (κ + q + ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) * a.toWord.length ≤ (u.length : ℚ) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using hlarge
  have htraces := bounded_free_middle_occurrence_has_two_scaled_traces
    m n hm hn hbound r hr hprev κ q 1 2 (Nat.succ_pos 0) (Nat.succ_pos 1)
    A P S a Q hword hP hS hQ L u R ha K hu hwordU hlarge'
  simp only [one_mul] at htraces
  have hstartNe : L.length ≠ M.length := fun h =>
    hne (hmaxU.eq_of_same_start A L u R M v T hmaxV h)
  have hmeet := maximal_rank_occurrence_intersection_lt_sixteen
    m n hm hn hbound r hr hprev A L u R M v T hmaxU hmaxV hne a b ha hb K J hu hv
  have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun hz =>
    (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hlen := congrArg List.length hwordV
  have hctx := congrArg List.length hword
  simp only [List.length_append] at hlen hctx
  rw [add_mul]
  by_cases hstart : L.length ≤ M.length
  · have hend : L.length + u.length < M.length + v.length := by
      by_contra hnot
      exact hne (hmaxU.eq_of_interval_containment A L u R M v T hmaxV hstart (by omega))
    simp only [min_eq_left hend.le, max_eq_right hstart] at hmeet
    let gap := P.toWord.length + Q.length - M.length
    have hgap : gap < 15 * b.toWord.length := by
      by_cases hmQ : M.length ≤ P.toWord.length + Q.length
      · apply (Nat.sub_lt_iff_lt_add' hmQ).mpr
        have hQend := (Nat.le_of_mul_le_mul_left
          ((Nat.le_add_right _ _).trans htraces.2) (Nat.succ_pos 1))
        have hmend := hmQ.trans hQend
        by_cases hratio : 2 * b.toWord.length ≤ a.toWord.length
        · have hstep : P.toWord.length + Q.length + b.toWord.length ≤ L.length + u.length := by
            apply Nat.le_of_mul_le_mul_left (c := 2) _ (Nat.succ_pos 1)
            rw [Nat.mul_add]
            exact (Nat.add_le_add_left hratio _).trans htraces.2
          have hend' := (Nat.sub_lt_iff_lt_add' hmend).mp hmeet.2
          have hlong := hstep.trans_lt hend'
          rw [show (16 : ℕ) = 15 + 1 from rfl, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hlong
          exact Nat.lt_of_add_lt_add_right hlong
        · have hFine := hmaxU.end_lt_start_add_fine_wilf hm hn hbound hr hprev
            A L u R M v T hmaxV a b ha hb K J hu hv (lt_of_le_of_ne hstart hstartNe)
          have hsmall := (Nat.add_lt_add_right (lt_of_not_ge hratio) b.toWord.length)
          rw [← Nat.succ_mul] at hsmall
          have hinner := (Nat.sub_le _ (Nat.gcd a.toWord.length b.toWord.length)).trans
              (hsmall.le.trans
            (Nat.mul_le_mul_right b.toWord.length (Nat.le_add_right 3 12)))
          exact hQend.trans_lt (hFine.trans_le (Nat.add_le_add_left hinner _))
      · dsimp only [gap]
        rw [Nat.sub_eq_zero_of_le (lt_of_not_ge hmQ).le]
        exact Nat.mul_pos (Nat.succ_pos 14) hbpos
    have hz : v.drop gap <:+: S.toWord := by
      apply isInfix_of_literal_interval_containment A.toWord (M ++ v.take gap) (v.drop gap) T
        (P.toWord ++ Q) S.toWord []
      · simpa only [List.append_assoc, List.take_append_drop] using hwordV
      · simpa only [List.append_nil] using hword
      · simp only [List.length_append, List.length_take, gap]; omega
      · simp only [List.length_append, List.length_take, List.length_drop, gap]; omega
    have hboundZ := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ S b hS hb J
      (v.drop gap) hz ((List.drop_suffix gap v).isInfix.trans hv.isInfix)
    have hsize : v.length < (v.drop gap).length + 15 * b.toWord.length := by
      simp only [List.length_drop]; omega
    have hcast : (v.length : ℚ) < ((v.drop gap).length : ℚ) + 15 * b.toWord.length := by
        exact_mod_cast hsize
    linarith only [hcast, hboundZ]
  · have hend : M.length + v.length < L.length + u.length := by
      by_contra hnot
      have heq := hmaxV.eq_of_interval_containment A M v T L u R hmaxU (by omega) (by omega)
      exact hne ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩
    simp only [min_eq_right hend.le, max_eq_left (show M.length ≤ L.length by omega)] at hmeet
    let keep := P.toWord.length - M.length
    have hx : v.take keep <:+: P.toWord := by
      apply isInfix_of_literal_interval_containment A.toWord M (v.take keep) (v.drop keep ++ T)
        [] P.toWord (Q ++ S.toWord)
      · simpa only [List.append_assoc] using
          (show A.toWord = M ++ (v.take keep ++ v.drop keep) ++ T by
            rw [List.take_append_drop]
            exact hwordV)
      · simpa only [List.nil_append, List.append_assoc] using hword
      · simp
      · simp only [List.length_nil, Nat.zero_add, List.length_take, keep]; omega
    have hboundX := rank_fractional_infix_length_le_of_bounded n r (by omega) hr κ P b hP hb J
      (v.take keep) hx ((List.take_prefix keep v).isInfix.trans hv.isInfix)
    have hsize : v.length < (v.take keep).length + 15 * b.toWord.length := by
      rw [List.length_take]
      by_cases hkeep : v.length ≤ keep
      · rw [min_eq_right hkeep]
        exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 14) hbpos)
      · rw [min_eq_left (lt_of_not_ge hkeep).le]
        have hPstart := Nat.le_of_mul_le_mul_left
          ((Nat.le_add_right _ _).trans htraces.1) (Nat.succ_pos 1)
        have hmP := (lt_of_not_ge hstart).le.trans hPstart
        have hend' : M.length + v.length < P.toWord.length + 15 * b.toWord.length := by
          by_cases hratio : 2 * b.toWord.length ≤ a.toWord.length
          · have hstep : L.length + b.toWord.length ≤ P.toWord.length := by
              apply Nat.le_of_mul_le_mul_left (c := 2) _ (Nat.succ_pos 1)
              rw [Nat.mul_add]
              exact (Nat.add_le_add_left hratio _).trans htraces.1
            have hlong : M.length + v.length < L.length + 16 * b.toWord.length := by
              by_cases hcut : L.length ≤ M.length + v.length
              · exact (Nat.sub_lt_iff_lt_add' hcut).mp hmeet.2
              · exact (lt_of_not_ge hcut).trans_le (Nat.le_add_right _ _)
            rw [show (16 : ℕ) = 1 + 15 from rfl, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hlong
            exact hlong.trans_le (Nat.add_le_add_right hstep _)
          · have hFine := hmaxV.end_lt_start_add_fine_wilf hm hn hbound hr hprev
              A M v T L u R hmaxU b a hb ha J K hv hu (lt_of_not_ge hstart)
            have hsmall := (Nat.add_lt_add_left (lt_of_not_ge hratio) b.toWord.length)
            rw [Nat.add_comm b.toWord.length (2 * b.toWord.length), ← Nat.succ_mul] at hsmall
            have hinner := (Nat.sub_le _ (Nat.gcd b.toWord.length a.toWord.length)).trans
                (hsmall.le.trans
              (Nat.mul_le_mul_right b.toWord.length (Nat.le_add_right 3 12)))
            exact hFine.trans_le (Nat.add_le_add hPstart hinner)
        dsimp only [keep]
        apply Nat.lt_of_add_lt_add_left (n := M.length)
        rw [← Nat.add_assoc, Nat.add_sub_of_le hmP]
        exact hend'
    have hcast : (v.length : ℚ) < ((v.take keep).length : ℚ) + 15 * b.toWord.length := by
        exact_mod_cast hsize
    linarith only [hcast, hboundX]

/-- Above the comparison band, an actual preparation target is forced by
any turn above the outside bound. The supplied turn need not exceed the
outside bound by another forty-six periods. -/
theorem RankProductPreparationStepHypotheses.target_eq_of_large_source_and_turn_above_outside_bound
    {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ μ θ₁ θ₂ : ℚ) (hκ : 32 ≤ κ) (hμ : κ + 62 ≤ μ)
    (hθ₁ : κ + 46 ≤ θ₁) (hθ₂ : κ < θ₂)
    {H C₁ C₂ P Q S P₁ Q₁ S₁ : FreeGroup (Fin m)}
    (h : RankProductPreparationStepHypotheses m n r θ₁ H C₁ P Q S P₁ Q₁ S₁)
    (h' : IsRankTurnAtLeast n r θ₂ H C₂)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q.toWord)
    (hlarge : HasLargeRankPower n r μ H) : C₁ = C₂ := by
  obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure⟩ :=
    hlarge.exists_maximal_occurrence m n hm hn hbound r hr hprev μ (by linarith) H
  have hdominant : (κ + (46 : ℕ) + 16) * a.toWord.length ≤ (u.length : ℚ) := by
    have hle := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α := ℚ) a.toWord.length)
    norm_num only [Nat.cast_ofNat] at *
    linarith only [hle, hmeasure]
  have same (M v T : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (J : ℕ)
      (hmaxV : IsMaximalRankOccurrence n r H M v T) (hb : b ^ n ∈ relators n r)
      (hv : v <+: (List.replicate J b.toWord).flatten)
      (hstrict : κ * b.toWord.length < (v.length : ℚ)) :
      L = M ∧ u = v ∧ R = T := by
    by_contra hne
    have hbounded := hmax.length_le_of_distinct_dominant_free_middle
      m n hm hn hbound r hr hprev κ 46 H P S Q.toWord h.source hP hS hQ
      L u R M v T hmaxV hne a b ha hb K J hu hv hdominant
    exact hstrict.not_ge hbounded
  obtain ⟨L₁, u₁, R₁, _x₁, _y₁, a₁, K₁, hmax₁, ha₁, hu₁,
      hmeasure₁, hC₁, _⟩ := h.witness
  obtain ⟨_hcan₂, L₂, u₂, R₂, a₂, K₂, hmax₂, ha₂, hu₂,
      hmeasure₂, hC₂⟩ := (isRankTurnAtLeast_iff n r θ₂ H C₂).mp h'
  have hstrict₁ : κ * a₁.toWord.length < (u₁.length : ℚ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hθ₁] : κ ≤ θ₁)
      (Nat.cast_nonneg _)).trans_lt hmeasure₁
  have ha₂pos : (0 : ℚ) < a₂.toWord.length := Nat.cast_pos.mpr
    (List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n r (by omega) hr a₂ ha₂).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz)))
  have hstrict₂ : κ * a₂.toWord.length < (u₂.length : ℚ) :=
    (mul_lt_mul_of_pos_right hθ₂ ha₂pos).trans_le hmeasure₂
  have hcuts₁ := same L₁ u₁ R₁ a₁ K₁ hmax₁ ha₁ hu₁ hstrict₁
  have hcuts₂ := same L₂ u₂ R₂ a₂ K₂ hmax₂ ha₂ hu₂ hstrict₂
  have hlong : 16 * a.toWord.length ≤ u.length := by
    have hle : (16 : ℚ) * a.toWord.length ≤ (u.length : ℚ) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hκ] : (16 : ℚ) ≤ κ + 46 + 16)
        (Nat.cast_nonneg _)).trans hdominant
    exact_mod_cast hle
  have hroot₁ := eq_of_aligned_rank_periods_long n r (by omega) hr a a₁ ha ha₁ u K K₁
    hu (by simpa only [hcuts₁.2.1] using hu₁) hlong
  have hroot₂ := eq_of_aligned_rank_periods_long n r (by omega) hr a a₂ ha ha₂ u K K₂
    hu (by simpa only [hcuts₂.2.1] using hu₂) hlong
  rw [hC₁, hC₂, ← hcuts₁.1, ← hcuts₁.2.1, ← hcuts₁.2.2,
    ← hcuts₂.1, ← hcuts₂.2.1, ← hcuts₂.2.2, ← hroot₁, ← hroot₂]

/-- Above the comparison band, an actual preparation target is forced by
any turn above the outside bound. The supplied turn need not exceed the
outside bound by another forty-six periods. -/
theorem RankProductPreparationStepHypotheses.target_eq_of_large_source_and_turn_above_seam_allowance
    {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ μ θ₁ θ₂ : ℚ) (hκ : 32 ≤ κ) (hμ : κ + 46 + 1 / 2 ≤ μ)
    (hθ₁ : κ + 46 ≤ θ₁) (hθ₂ : κ + 15 ≤ θ₂)
    {H C₁ C₂ P Q S P₁ Q₁ S₁ : FreeGroup (Fin m)}
    (h : RankProductPreparationStepHypotheses m n r θ₁ H C₁ P Q S P₁ Q₁ S₁)
    (h' : IsRankTurnAtLeast n r θ₂ H C₂)
    (hP : ¬HasLargeRankPower n r κ P) (hS : ¬HasLargeRankPower n r κ S)
    (hQ : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q.toWord)
    (hlarge : HasLargeRankPower n r μ H) : C₁ = C₂ := by
  obtain ⟨L, u, R, a, K, hmax, ha, hu, hmeasure⟩ :=
    hlarge.exists_maximal_occurrence m n hm hn hbound r hr hprev μ (by linarith) H
  have hdominant : (κ + (46 : ℕ) + 1 / 2) * a.toWord.length ≤ (u.length : ℚ) := by
    have hle := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α := ℚ) a.toWord.length)
    norm_num only [Nat.cast_ofNat] at *
    linarith only [hle, hmeasure]
  have same (M v T : List (Fin m × Bool)) (b : FreeGroup (Fin m)) (J : ℕ)
      (hmaxV : IsMaximalRankOccurrence n r H M v T) (hb : b ^ n ∈ relators n r)
      (hv : v <+: (List.replicate J b.toWord).flatten)
      (hstrict : (κ + 15) * b.toWord.length ≤ (v.length : ℚ)) :
      L = M ∧ u = v ∧ R = T := by
    by_contra hne
    have hbounded := hmax.length_lt_add_fifteen_of_distinct_seam
      m n hm hn hbound r hr hprev κ 46 H P S Q.toWord h.source hP hS hQ
      L u R M v T hmaxV hne a b ha hb K J hu hv hdominant
    exact hstrict.not_gt hbounded
  obtain ⟨L₁, u₁, R₁, _x₁, _y₁, a₁, K₁, hmax₁, ha₁, hu₁,
      hmeasure₁, hC₁, _⟩ := h.witness
  obtain ⟨_hcan₂, L₂, u₂, R₂, a₂, K₂, hmax₂, ha₂, hu₂,
      hmeasure₂, hC₂⟩ := (isRankTurnAtLeast_iff n r θ₂ H C₂).mp h'
  have hstrict₁ : (κ + 15) * a₁.toWord.length ≤ (u₁.length : ℚ) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hθ₁] : κ + 15 ≤ θ₁)
      (Nat.cast_nonneg _)).trans hmeasure₁.le
  have ha₂pos : (0 : ℚ) < a₂.toWord.length := Nat.cast_pos.mpr
    (List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n r (by omega) hr a₂ ha₂).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz)))
  have hstrict₂ : (κ + 15) * a₂.toWord.length ≤ (u₂.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hθ₂ ha₂pos.le).trans hmeasure₂
  have hcuts₁ := same L₁ u₁ R₁ a₁ K₁ hmax₁ ha₁ hu₁ hstrict₁
  have hcuts₂ := same L₂ u₂ R₂ a₂ K₂ hmax₂ ha₂ hu₂ hstrict₂
  have hlong : 16 * a.toWord.length ≤ u.length := by
    have h1632 : (16 : ℚ) ≤ 32 := Nat.cast_le.mpr (Nat.le_add_right 16 16)
    have h46 : (0 : ℚ) ≤ 46 := Nat.cast_nonneg 46
    have h2 : (0 : ℚ) ≤ 2 := Nat.cast_nonneg 2
    have hhalf : (0 : ℚ) ≤ 1 / 2 := div_nonneg zero_le_one h2
    have hcoef : (16 : ℚ) ≤ κ + 46 + 1 / 2 :=
      (h1632.trans hκ).trans ((le_add_of_nonneg_right h46).trans (le_add_of_nonneg_right hhalf))
    have hle : (16 : ℚ) * a.toWord.length ≤ (u.length : ℚ) :=
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hdominant
    exact_mod_cast hle
  have hroot₁ := eq_of_aligned_rank_periods_long n r (by omega) hr a a₁ ha ha₁ u K K₁
    hu (by simpa only [hcuts₁.2.1] using hu₁) hlong
  have hroot₂ := eq_of_aligned_rank_periods_long n r (by omega) hr a a₂ ha ha₂ u K K₂
    hu (by simpa only [hcuts₂.2.1] using hu₂) hlong
  rw [hC₁, hC₂, ← hcuts₁.1, ← hcuts₁.2.1, ← hcuts₁.2.2,
    ← hcuts₂.1, ← hcuts₂.2.1, ← hcuts₂.2.2, ← hroot₁, ← hroot₂]

end BurnsideX.Proof
