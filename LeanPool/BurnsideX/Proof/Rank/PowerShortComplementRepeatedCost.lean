/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerShortComplementRepeatedTurns
public import LeanPool.BurnsideX.Proof.Rank.OutwardTraceCost
public import LeanPool.BurnsideX.Proof.Semicanonical.SingleMarkCutCost
public import LeanPool.BurnsideX.Proof.Semicanonical.RepeatedLocalCostRestriction
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Direct cost comparison along actual repeated original turns -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every replacement in the actual mixed guarded window spends the same
original u. Summing the original341 estimate gives a linear bound with
exactly M copies of that removed mark and exactly M surcharges. -/
theorem repeated_guarded_original_turn_cost_le (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcores : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A B a g : FreeGroup (Fin m)) (hg : IsPrimitive g)
    (hnot : g ^ n ∉ (⋃ i ≤ r, relators n i))
    (hA : A ∈ canonicalWords n r)
    (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n (r + 1) A L u R)
    (ha : a ^ n ∈ relators n (r + 1))
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlarge : ((n : ℚ) - 138) * a.toWord.length < (u.length : ℚ))
    (hupper : u.length < (n + 15) * a.toWord.length)
    (H before after T V : List (Fin m × Bool))
    (hLeft : L = H ++ (List.replicate 15 g.toWord).flatten ++ before)
    (hRight : R = after ++ (List.replicate 15 g.toWord).flatten ++ T)
    (hValue : B = rankCanonicalForm n r
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hWordB : B.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ V ++
      (List.replicate 15 g.toWord).flatten ++ T)
    (M : ℕ) :
    let G := (List.replicate 15 g.toWord).flatten;
    let W := before ++ u ++ after;
    let cost := fun C : FreeGroup (Fin m) =>
      ∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) C 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / p.2.toWord.length;
    cost (FreeGroup.mk (H ++ (List.replicate M (G ++ V)).flatten ++ G ++ T)) +
      (M : ℚ) * ((u.length : ℚ) / a.toWord.length) ≤
    cost (FreeGroup.mk (H ++ G ++ (List.replicate M (W ++ G)).flatten ++ T)) +
      (M : ℚ) * 341 := by
  let G := (List.replicate 15 g.toWord).flatten
  let W := before ++ u ++ after
  let cost := fun C : FreeGroup (Fin m) =>
    ∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
      (by omega) C 47 (by norm_num)).toFinset,
        (p.1.2.1.length : ℚ) / p.2.toWord.length
  let mix (k l : ℕ) := FreeGroup.mk (H ++ (List.replicate k (G ++ V)).flatten ++ G ++
    (List.replicate l (W ++ G)).flatten ++ T)
  have hstep (k l : ℕ) :
      cost (mix (k + 1) l) + (u.length : ℚ) / a.toWord.length ≤
        cost (mix k (l + 1)) + 341 := by
    obtain ⟨S, B', hS, _hB', hSource, hTarget, hmaxS, _hTurn, hNext⟩ :=
      exists_repeated_guarded_original_turn m n hm hn hbound r hcores
        A B a g hg hnot hA L u R K hmax ha hu H before after T V
        hLeft hRight hValue hWordB k l
    have hSgroup : S = mix k (l + 1) := by
      have h := congrArg FreeGroup.mk hSource
      simpa only [FreeGroup.mk_toWord, mix, W, G, List.replicate_succ,
        List.flatten_cons, List.append_assoc] using h
    have hBgroup : B' = mix (k + 1) l := by
      have h := congrArg FreeGroup.mk hTarget
      simpa only [FreeGroup.mk_toWord, mix, W, G] using h
    have hcost := original_large_short_turn_cost_lt_add_341 m n hm hn hbound r hcores
      S B' a hS _ u _ K hmaxS ha hu hlarge hupper hNext
    simpa only [hSgroup, hBgroup] using hcost.le
  have hsum (l k : ℕ) :
      cost (mix (k + l) 0) + (l : ℚ) * ((u.length : ℚ) / a.toWord.length) ≤
        cost (mix k l) + (l : ℚ) * 341 := by
    induction l generalizing k with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero, le_refl]
    | succ l ih =>
      have hI := ih (k + 1)
      have hS := hstep k l
      rw [show k + 1 + l = k + (l + 1) by omega] at hI
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [hI, hS]
  simpa only [mix, G, W, List.replicate_zero, List.flatten_nil,
    List.nil_append, List.append_nil, Nat.zero_add] using hsum M 0

/-- The source partition uses only literal cuts in the actual reduced
pumped windows. The two fixed end words contribute a constant independent
of the number of complete deep-cut source cells. -/
private theorem guarded_source_partition_cost_upper (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (H G before uLeft uRight after T : List (Fin m × Bool))
    (hG : G ≠ []) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A (H ++ G ++ before)
      (uLeft ++ uRight) (after ++ G ++ T))
    (ha : a ^ n ∈ relators n r)
    (hu : uLeft ++ uRight <+: (List.replicate K a.toWord).flatten)
    (hleftLong : 47 * a.toWord.length ≤ uLeft.length)
    (hrightLong : 47 * a.toWord.length ≤ uRight.length)
    (hPump : ∀ M : ℕ, FreeGroup.IsReduced (H ++ G ++
      (List.replicate (M + 1) (before ++ uLeft ++ uRight ++ after ++ G)).flatten ++ T)) :
    let cell := uRight ++ after ++ G ++ before ++ uLeft;
    let cost := fun C : FreeGroup (Fin m) =>
      ∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega)
        hr C 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / p.2.toWord.length;
    (FreeGroup.mk cell).toWord = cell ∧
    ∃ E : ℚ, ∀ M : ℕ,
      cost (FreeGroup.mk (H ++ G ++
        (List.replicate (M + 1) (before ++ uLeft ++ uRight ++ after ++ G)).flatten ++ T)) ≤
      (M : ℚ) * cost (FreeGroup.mk cell) + E := by
  let cell := uRight ++ after ++ G ++ before ++ uLeft
  let W := before ++ uLeft ++ uRight ++ after ++ G
  let headWord := H ++ G ++ before ++ uLeft
  let tailWord (M : ℕ) := uRight ++ after ++ G ++ (List.replicate M W).flatten ++ T
  let head := FreeGroup.mk headWord
  let tail (M : ℕ) := FreeGroup.mk (tailWord M)
  let cost := fun C : FreeGroup (Fin m) =>
    ∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega)
      hr C 47 (by norm_num)).toFinset,
        (p.1.2.1.length : ℚ) / p.2.toWord.length
  have hHeadWord : head.toWord = headWord := FreeGroup.toWord_mk.trans (by
    apply FreeGroup.IsReduced.reduce_eq
    apply (hPump 0).infix
    refine ⟨[], tailWord 0, ?_⟩
    simp only [headWord, tailWord, W, List.replicate_zero, List.replicate_succ,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append, List.append_assoc])
  have hTailWord (M : ℕ) : (tail M).toWord = tailWord M := FreeGroup.toWord_mk.trans (by
    apply FreeGroup.IsReduced.reduce_eq
    apply (hPump M).infix
    refine ⟨headWord, [], ?_⟩
    simp only [headWord, tailWord, W, List.replicate_succ, List.flatten_cons,
      List.append_nil, List.append_assoc])
  have hCellWord : (FreeGroup.mk cell).toWord = cell := FreeGroup.toWord_mk.trans (by
    apply FreeGroup.IsReduced.reduce_eq
    apply (FreeGroup.isReduced_toWord (x := tail 1)).infix
    rw [hTailWord]
    refine ⟨[], tailWord 0, ?_⟩
    simp only [cell, tailWord, W, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc])
  have hleftNe : G ++ before ≠ [] := fun h => hG (List.append_eq_nil_iff.mp h).1
  have hrightNe : after ++ G ≠ [] := fun h => hG (List.append_eq_nil_iff.mp h).2
  have hLast (U₁ U₂ : List (Fin m × Bool)) :
      (U₁ ++ G ++ before).getLast? = (U₂ ++ G ++ before).getLast? := by
    simp only [List.append_assoc]
    rw [List.getLast?_append_of_ne_nil U₁ hleftNe,
      List.getLast?_append_of_ne_nil U₂ hleftNe]
  have hHead (U₁ U₂ : List (Fin m × Bool)) :
      (after ++ G ++ U₁).head? = (after ++ G ++ U₂).head? := by
    have h : ((after ++ G) ++ U₁).head? = ((after ++ G) ++ U₂).head? := by
      rw [List.head?_append_of_ne_nil (after ++ G) hrightNe,
        List.head?_append_of_ne_nil (after ++ G) hrightNe]
    simpa only [List.append_assoc] using h
  have hTailMax (M : ℕ) : IsMaximalRankOccurrence n r (tail (M + 1))
      (uRight ++ after ++ G ++ before) (uLeft ++ uRight)
      (after ++ G ++ (List.replicate M W).flatten ++ T) := by
    apply hmax.of_same_neighbors m n hm hn hbound r hprev A (tail (M + 1))
      (H ++ G ++ before) (uLeft ++ uRight) (after ++ G ++ T)
      (uRight ++ after ++ G ++ before) (after ++ G ++ (List.replicate M W).flatten ++ T)
    · rw [hTailWord]
      simp only [tailWord, W, List.replicate_succ, List.flatten_cons, List.append_assoc]
    · simpa only [List.append_assoc] using hLast H (uRight ++ after)
    · simpa only [List.append_assoc] using hHead T ((List.replicate M W).flatten ++ T)
  have hTailStep (M : ℕ) : cost (tail (M + 1)) ≤ cost (FreeGroup.mk cell) + cost (tail M) := by
    exact rank_occurrence_cost_le_two_piece_cost_of_deep_cut m n hm hn hbound r hr hprev
      (tail (M + 1)) (FreeGroup.mk cell) (tail M) a
      (uRight ++ after ++ G ++ before) uLeft uRight
      (after ++ G ++ (List.replicate M W).flatten ++ T) (hTailMax M)
      (by simpa only [cell, List.append_assoc] using hCellWord)
      (by simpa only [tailWord, List.append_assoc] using hTailWord M)
      ha K hu hleftLong hrightLong
  have hTailBound (M : ℕ) :
      cost (tail M) ≤ (M : ℚ) * cost (FreeGroup.mk cell) + cost (tail 0) := by
    induction M with
    | zero => simp only [Nat.cast_zero, zero_mul, zero_add, le_refl]
    | succ M ih =>
      calc
        _ ≤ cost (FreeGroup.mk cell) + cost (tail M) := hTailStep M
        _ ≤ cost (FreeGroup.mk cell) +
            ((M : ℚ) * cost (FreeGroup.mk cell) + cost (tail 0)) := add_le_add (le_refl _) ih
        _ = _ := by rw [Nat.cast_add, Nat.cast_one]; ring
  refine ⟨hCellWord, cost head + cost (tail 0), ?_⟩
  intro M
  let S := FreeGroup.mk (H ++ G ++ (List.replicate (M + 1) W).flatten ++ T)
  have hSWord : S.toWord = H ++ G ++ (List.replicate (M + 1) W).flatten ++ T :=
    FreeGroup.toWord_mk.trans (hPump M).reduce_eq
  have hSMax : IsMaximalRankOccurrence n r S (H ++ G ++ before)
      (uLeft ++ uRight) (after ++ G ++ (List.replicate M W).flatten ++ T) := by
    apply hmax.of_same_neighbors m n hm hn hbound r hprev A S
      (H ++ G ++ before) (uLeft ++ uRight) (after ++ G ++ T)
      (H ++ G ++ before) (after ++ G ++ (List.replicate M W).flatten ++ T)
    · rw [hSWord]
      simp only [W, List.replicate_succ, List.flatten_cons, List.append_assoc]
    · rfl
    · simpa only [List.append_assoc] using hHead T ((List.replicate M W).flatten ++ T)
  have hsplit := rank_occurrence_cost_le_two_piece_cost_of_deep_cut m n hm hn hbound r hr hprev
    S head (tail M) a (H ++ G ++ before) uLeft uRight
      (after ++ G ++ (List.replicate M W).flatten ++ T) hSMax
      (by simpa only [headWord, List.append_assoc] using hHeadWord)
      (by simpa only [tailWord, List.append_assoc] using hTailWord M) ha K hu hleftLong hrightLong
  exact hsplit.trans (by
    calc
      cost head + cost (tail M) ≤ cost head +
          ((M : ℚ) * cost (FreeGroup.mk cell) + cost (tail 0)) := add_le_add (le_refl _)
              (hTailBound M)
      _ = _ := by dsimp only [cell, cost]; ring)

/-- A protected actual original turn gives the scalar period-cut decrease.
The argument counts literal repeated windows and takes their rational
linear coefficient; no trace matrix or generic rotation surcharge is used. -/
theorem guarded_original_short_turn_period_cut_cost (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcores : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A B D C a g : FreeGroup (Fin m)) (hg : IsPrimitive g)
    (hnot : g ^ n ∉ (⋃ i ≤ r, relators n i))
    (hA : A ∈ canonicalWords n r)
    (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n (r + 1) A L u R)
    (ha : a ^ n ∈ relators n (r + 1))
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlarge : ((n : ℚ) - 138) * a.toWord.length < (u.length : ℚ))
    (hupper : u.length < (n + 15) * a.toWord.length)
    (H before after T V : List (Fin m × Bool))
    (hLeft : L = H ++ (List.replicate 15 g.toWord).flatten ++ before)
    (hRight : R = after ++ (List.replicate 15 g.toWord).flatten ++ T)
    (hValue : B = rankCanonicalForm n r
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hWordB : B.toWord = H ++ (List.replicate 15 g.toWord).flatten ++ V ++
      (List.replicate 15 g.toWord).flatten ++ T)
    (hD : List.IsRotated ((List.replicate 15 g.toWord).flatten ++ before ++ u ++ after) D.toWord)
    (hC : List.IsRotated ((List.replicate 15 g.toWord).flatten ++ V) C.toWord)
    (hCcyc : FreeGroup.IsCyclicallyReduced C.toWord) :
    ∀ k : ℕ, ∃ j : ℕ,
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (C.toWord.rotate k)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / p.2.toWord.length) + ((n : ℚ) - 490) ≤
      (∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
        (by omega) (FreeGroup.mk (D.toWord.rotate j)) 47 (by norm_num)).toFinset,
          (p.1.2.1.length : ℚ) / p.2.toWord.length) := by
  let G := (List.replicate 15 g.toWord).flatten
  let W := before ++ u ++ after
  let cost := fun F : FreeGroup (Fin m) =>
    ∑ p ∈ (finite_maximal_rank_occurrences_at_least n (r + 1) (by omega)
      (by omega) F 47 (by norm_num)).toFinset,
        (p.1.2.1.length : ℚ) / p.2.toWord.length
  have haPos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun hz =>
    (root_properties_of_pow_mem_relators n (r + 1) (by omega) (by omega) a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hz))
  have hGne : G ≠ [] := by
    intro hz
    have hlen := congrArg List.length hz
    have hgPos : 0 < g.toWord.length := List.length_pos_iff.mpr (fun he =>
      hg.ne_one (FreeGroup.toWord_eq_nil_iff.mp he))
    simp only [G, PowerRemainder.length_flatten_replicate, List.length_nil] at hlen
    omega
  have hNinetyfour : 94 * a.toWord.length ≤ u.length := by
    have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    have hcoef : (94 : ℚ) ≤ (n : ℚ) - 138 := by linarith only [hnQ]
    exact_mod_cast (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg a.toWord.length)).trans
        hlarge.le
  have hPowerLen := hu.length_le
  simp only [PowerRemainder.length_flatten_replicate] at hPowerLen
  have hK : 47 ≤ K := by
    have h47 := (Nat.mul_le_mul_right a.toWord.length (by omega : 47 ≤ 94)).trans hNinetyfour
    exact Nat.le_of_mul_le_mul_right (h47.trans hPowerLen) haPos
  let uLeft := (List.replicate 47 a.toWord).flatten
  have hLeftPrefix : uLeft <+: u := List.prefix_of_prefix_length_le
    (flatten_replicate_prefix a.toWord hK) hu (by
      simp only [uLeft, PowerRemainder.length_flatten_replicate]
      omega)
  obtain ⟨uRight, hSplit⟩ := hLeftPrefix
  have hUSplit : u = uLeft ++ uRight := hSplit.symm
  have hLeftLength : uLeft.length = 47 * a.toWord.length :=
      PowerRemainder.length_flatten_replicate _ _
  have hSplitLen := congrArg List.length hUSplit
  simp only [List.length_append, hLeftLength] at hSplitLen
  have hRightLong : 47 * a.toWord.length ≤ uRight.length := by omega
  have hPump (M : ℕ) : FreeGroup.IsReduced (H ++ G ++
      (List.replicate (M + 1) (before ++ uLeft ++ uRight ++ after ++ G)).flatten ++ T) := by
    obtain ⟨S, _B', _hS, _hB', hSource, _hTarget, _hMax, _hTurn, _hNext⟩ :=
      exists_repeated_guarded_original_turn m n hm hn hbound r hcores
        A B a g hg hnot hA L u R K hmax ha hu H before after T V
        hLeft hRight hValue hWordB 0 M
    have hred := FreeGroup.isReduced_toWord (x := S)
    rw [hSource] at hred
    simpa only [G, hUSplit, List.replicate_zero, List.flatten_nil, List.nil_append,
      List.replicate_succ, List.flatten_cons, List.append_assoc] using hred
  obtain ⟨hCellWord, E, hSourceBound⟩ := guarded_source_partition_cost_upper
    m n hm hn hbound (r + 1) (by omega) (fun i hi => hcores i (by omega))
      A a H G before uLeft uRight after T hGne K
      (by simpa only [hLeft, hRight, hUSplit, G] using hmax) ha
      (by simpa only [hUSplit] using hu) (by omega) hRightLong hPump
  let cell := uRight ++ after ++ G ++ before ++ uLeft
  let Ddeep := FreeGroup.mk cell
  have hCellRotation : List.IsRotated (G ++ before ++ u ++ after) cell := by
    simpa only [cell, hUSplit, List.append_assoc] using List.isRotated_append
      (l := G ++ before ++ uLeft) (l' := uRight ++ after)
  obtain ⟨j, hj⟩ := hD.symm.trans hCellRotation
  intro k
  refine ⟨j, ?_⟩
  change cost (FreeGroup.mk (C.toWord.rotate k)) + ((n : ℚ) - 490) ≤
    cost (FreeGroup.mk (D.toWord.rotate j))
  rw [hj]
  let Ccut := FreeGroup.mk (C.toWord.rotate k)
  have hCcutWord : Ccut.toWord = C.toWord.rotate k := FreeGroup.toWord_mk.trans
    (cyclicallyReduced_rotate C.toWord hCcyc k).isReduced.reduce_eq
  have hRot : List.IsRotated (G ++ V) Ccut.toWord := by
    rw [hCcutWord]
    exact hC.trans ⟨k, rfl⟩
  obtain ⟨phase, hPhase, hRotWord⟩ := List.isRotated_iff_mod.mp hRot
  let P := (G ++ V).take phase
  let Q := (G ++ V).drop phase
  have hPQ : P ++ Q = G ++ V := List.take_append_drop _ _
  have hQP : Q ++ P = Ccut.toWord := by
    simpa only [P, Q, List.rotate_eq_drop_append_take hPhase] using hRotWord
  have hOutputPower (M : ℕ) : (List.replicate (M + 1) (G ++ V)).flatten =
      P ++ (List.replicate M Ccut.toWord).flatten ++ Q := by
    rw [← hPQ, List.replicate_succ, List.flatten_cons]
    calc
      (P ++ Q) ++ (List.replicate M (P ++ Q)).flatten =
          P ++ (Q ++ (List.replicate M (P ++ Q)).flatten) := by
        simp only [List.append_assoc]
      _ = P ++ ((List.replicate M (Q ++ P)).flatten ++ Q) :=
        congrArg (fun w => P ++ w) (append_flatten_replicate_swap P Q M)
      _ = _ := by rw [hQP]; simp only [List.append_assoc]
  have hOutputWord (M : ℕ) :
      (FreeGroup.mk (H ++ (List.replicate (M + 1) (G ++ V)).flatten ++ G ++ T)).toWord =
        (H ++ P) ++ (List.replicate M Ccut.toWord).flatten ++ (Q ++ G ++ T) := by
    obtain ⟨_S, B', _hS, _hB', _hSource, hTarget, _hMax, _hTurn, _hNext⟩ :=
      exists_repeated_guarded_original_turn m n hm hn hbound r hcores
        A B a g hg hnot hA L u R K hmax ha hu H before after T V
        hLeft hRight hValue hWordB M 0
    have hBgroup : B' = FreeGroup.mk
        (H ++ (List.replicate (M + 1) (G ++ V)).flatten ++ G ++ T) := by
      have h := congrArg FreeGroup.mk hTarget
      simpa only [FreeGroup.mk_toWord, G, List.replicate_zero, List.flatten_nil,
        List.append_nil] using h
    rw [← hBgroup, hTarget]
    simp only [List.replicate_zero, List.flatten_nil, List.append_nil]
    simpa only [G, List.append_assoc] using
      congrArg (fun w => H ++ w ++ G ++ T) (hOutputPower M)
  have hCompare (M : ℕ) :
      (M : ℚ) * cost Ccut + ((M : ℚ) + 1) * ((u.length : ℚ) / a.toWord.length) ≤
        (M : ℚ) * cost Ddeep + E + ((M : ℚ) + 1) * 341 := by
    have hDensity := repeated_local_rank_occurrence_cost_le_global_cost
      m n hm hn hbound (r + 1) (by omega) (fun i hi => hcores i (by omega))
        47 (by norm_num)
        (FreeGroup.mk (H ++ (List.replicate (M + 1) (G ++ V)).flatten ++ G ++ T))
        Ccut (H ++ P) (Q ++ G ++ T) M (hOutputWord M)
    have hTurns := repeated_guarded_original_turn_cost_le
      m n hm hn hbound r hcores A B a g hg hnot hA L u R K hmax ha hu hlarge hupper
        H before after T V hLeft hRight hValue hWordB (M + 1)
    have hSource := hSourceBound M
    simp only [Nat.cast_add, Nat.cast_one] at hTurns
    change (M : ℚ) * cost Ccut ≤ _ at hDensity
    change cost (FreeGroup.mk (H ++ (List.replicate (M + 1) (G ++ V)).flatten ++ G ++ T)) +
      ((M : ℚ) + 1) * ((u.length : ℚ) / a.toWord.length) ≤
      cost (FreeGroup.mk (H ++ G ++ (List.replicate (M + 1) (W ++ G)).flatten ++ T)) +
      ((M : ℚ) + 1) * 341 at hTurns
    change cost (FreeGroup.mk (H ++ G ++
      (List.replicate (M + 1) (before ++ uLeft ++ uRight ++ after ++ G)).flatten ++ T)) ≤
      (M : ℚ) * cost Ddeep + E at hSource
    have hSource' : cost (FreeGroup.mk (H ++ G ++
        (List.replicate (M + 1) (W ++ G)).flatten ++ T)) ≤
        (M : ℚ) * cost Ddeep + E := by
      simpa only [W, hUSplit, List.append_assoc] using hSource
    exact (add_le_add hDensity
      (le_refl (((M : ℚ) + 1) * ((u.length : ℚ) / a.toWord.length)))).trans
        (hTurns.trans (add_le_add hSource' (le_refl (((M : ℚ) + 1) * 341))))
  have hCoefficient : cost Ccut + (u.length : ℚ) / a.toWord.length - 341 ≤ cost Ddeep := by
    by_contra hfail
    let delta := cost Ccut + (u.length : ℚ) / a.toWord.length - 341 - cost Ddeep
    have hDelta : 0 < delta := by dsimp only [delta]; linarith only [hfail]
    obtain ⟨M, hM⟩ := exists_nat_gt ((E + 341 - (u.length : ℚ) / a.toWord.length) / delta)
    have hBig := (div_lt_iff₀ hDelta).mp hM
    have hBound := hCompare M
    dsimp only [delta] at hBig
    nlinarith only [hBig, hBound]
  have hRemoved : (n : ℚ) - 138 < (u.length : ℚ) / a.toWord.length :=
    (lt_div_iff₀ (Nat.cast_pos.mpr haPos)).mpr hlarge
  change cost Ccut + ((n : ℚ) - 490) ≤ cost Ddeep
  have hTotal : (138 : ℚ) + 341 = 479 := (Nat.cast_add 138 341).symm
  have hMargin : (n : ℚ) - 490 ≤ (u.length : ℚ) / a.toWord.length - 341 := calc
    (n : ℚ) - 490 ≤ (n : ℚ) - 479 :=
      sub_le_sub_left (Nat.cast_le.mpr (Nat.le_add_right 479 11)) _
    _ = (n : ℚ) - 138 - 341 := by rw [sub_sub, hTotal]
    _ ≤ (u.length : ℚ) / a.toWord.length - 341 := sub_le_sub_right hRemoved.le 341
  rw [add_sub_assoc] at hCoefficient
  exact (add_le_add le_rfl hMargin).trans hCoefficient

end BurnsideX.Proof
