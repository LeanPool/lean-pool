/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySides
public import LeanPool.BurnsideX.Proof.Turns.FamilyOccurrenceStep
public import Mathlib.Order.Cover
public import LeanPool.BurnsideX.Proof.Rank.PeriodicSpanBoundary
public import LeanPool.BurnsideX.Proof.Turns.PreservedMarkerContexts
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Max

/-! # An actual essential chain cannot cross a protected foreign power

The cutoff is selected from the actual ordered original family.  Its two
boundary marks may initially overlap; the foreign-span estimates construct
the full-body gap containing the aligned middle copies.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Select the actual consecutive boundary marks and their literal full-body
gap.  The aligned `q` middle copies are retained at their original positions;
the input marks are not assumed disjoint. -/
theorem exists_rank_consecutive_boundary_gap_with_endpoint_cuts_of_foreign_power
    {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {left right : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
      occ roots left right sideOcc sideRoots)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k))
    (q copies : ℕ) (hCopies : q + 4 ≤ copies)
    (P Q : List (Fin m × Bool))
    (hWord : A.toWord = P ++ (List.replicate copies a.toWord).flatten ++ Q)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate copies a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (i j : Fin N) (hij : i ≤ j)
    (hInitial : (occ ∅ i).1.length ≤ P.length)
    (hTerminal : P.length + (List.replicate copies a.toWord).flatten.length ≤
      (occ ∅ j).1.length + (occ ∅ j).2.1.length)
    : ∃ k l : Fin N, ∃ G : List (Fin m × Bool),
      k ⋖ l ∧ i ≤ k ∧ l ≤ j ∧
        (occ ∅ l).1 = (occ ∅ k).1 ++ (occ ∅ k).2.1 ++ G ∧
          (List.replicate q a.toWord).flatten <:+: G ∧
          (occ ∅ k).1.length ≤ P.length ∧
          P.length + (List.replicate copies a.toWord).flatten.length ≤
            (occ ∅ l).1.length + (occ ∅ l).2.1.length := by
  classical
  have hStage := hFamily.stage ∅
  have hActive (k : Fin N) : k ∈ Finset.univ \ (∅ : Finset (Fin N)) := by simp
  have hMax (k : Fin N) : IsMaximalRankOccurrence n s A (occ ∅ k).1 (occ ∅ k).2.1
      (occ ∅ k).2.2 := by
    simpa only [hFamily.source] using hStage.maximal k (hActive k)
  have hMarkWord (k : Fin N) : A.toWord = (occ ∅ k).1 ++ (occ ∅ k).2.1 ++ (occ ∅ k).2.2 :=
    ((isMaximalRankOccurrence_iff n s A _ _ _).mp (hMax k)).2.1
  have hPeriod (k : Fin N) : ∃ K : ℕ,
      (occ ∅ k).2.1 <+: (List.replicate K (roots ∅ k).toWord).flatten :=
    hStage.fractional k (hActive k)
  have hRel (k : Fin N) : roots ∅ k ^ n ∈ relators n s := hStage.relator k (hActive k)
  have hNoInside (k : Fin N) : ¬(P.length < (occ ∅ k).1.length ∧
      (occ ∅ k).1.length + (occ ∅ k).2.1.length <
        P.length + (List.replicate copies a.toWord).flatten.length) := by
    intro hInside
    have hFactor : (List.replicate copies a.toWord).flatten <:+: A.toWord := ⟨P, Q, hWord.symm⟩
    have hReduced := FreeGroup.isReduced_toWord.infix hFactor
    have hLocalWord : (FreeGroup.mk (List.replicate copies a.toWord).flatten).toWord =
        [] ++ (List.replicate copies a.toWord).flatten ++ [] := by
      rw [FreeGroup.toWord_mk, hReduced.reduce_eq]
      simp only [List.nil_append, List.append_nil]
    obtain ⟨L, R, _hLeft, hL, hR, _hRight, _hPosition, hLocal⟩ := (hMax k).in_common_middle
      m n hm hn hbound s hprev A (FreeGroup.mk (List.replicate copies a.toWord).flatten)
      (occ ∅ k).1 (occ ∅ k).2.1 (occ ∅ k).2.2 P Q [] []
      (List.replicate copies a.toWord).flatten hWord hLocalWord hInside.1 hInside.2
    obtain ⟨K, hPeriodK⟩ := hPeriod k
    apply hSmall
    refine ⟨L, (occ ∅ k).2.1, R, hL, hR, ?_, roots ∅ k, K, hRel k, hPeriodK, ?_⟩
    · simpa only [List.nil_append, List.append_nil] using hLocal
    · simpa only [hStage.period_length k (hActive k)] using (hFamily.original_bounds k).1
  have hSplit : (List.replicate copies a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ (List.replicate (copies - 2) a.toWord).flatten := by
    conv_lhs => rw [show copies = 2 + (copies - 2) by omega, List.replicate_add,
        List.flatten_append]
  have hFirstWord : A.toWord = P ++ (List.replicate 2 a.toWord).flatten ++
      ((List.replicate (copies - 2) a.toWord).flatten ++ Q) := by
    simpa only [hSplit, List.append_assoc] using hWord
  have hLeftEnd (k : Fin N) (hk : (occ ∅ k).1.length ≤ P.length) :
      (occ ∅ k).1.length + (occ ∅ k).2.1.length < P.length + 2 * a.toWord.length := by
    obtain ⟨K, hPeriodK⟩ := hPeriod k
    have hBefore := rank_fractional_occurrence_ends_before_foreign_periodic_span
      m n hm hn hbound s hs hprev a (roots ∅ k) ha hcan hnot (hRel k) 2 K A
      P (List.replicate 2 a.toWord).flatten ((List.replicate (copies - 2) a.toWord).flatten ++ Q)
      (occ ∅ k).1 (occ ∅ k).2.1 (occ ∅ k).2.2 hFirstWord (hMarkWord k)
      (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hPeriodK hk
    simpa only [PowerRemainder.length_flatten_replicate] using hBefore
  have hTerminalNotLeft : ¬(occ ∅ j).1.length ≤ P.length := by
    intro hjLeft
    have hBefore := hLeftEnd j hjLeft
    have hTerminal' := hTerminal
    rw [PowerRemainder.length_flatten_replicate] at hTerminal'
    have hMul := Nat.mul_le_mul_right a.toWord.length (show 2 ≤ copies by omega)
    omega
  let leftLabels := (Finset.Icc i j).filter (fun k => (occ ∅ k).1.length ≤ P.length)
  have hLeftNonempty : leftLabels.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hij⟩, hInitial⟩⟩
  let k := leftLabels.max' hLeftNonempty
  have hkData := Finset.mem_filter.mp (Finset.max'_mem leftLabels hLeftNonempty)
  have hkInterval := Finset.mem_Icc.mp hkData.1
  have hkj : k < j := lt_of_le_of_ne hkInterval.2 (by
    intro hEqual
    exact hTerminalNotLeft (hEqual ▸ hkData.2))
  let l : Fin N := ⟨k.val + 1, by have := j.isLt; change k.val < j.val at hkj; omega⟩
  have hCover : k ⋖ l := Fin.covBy_iff.mpr (Nat.covBy_iff_add_one_eq.mpr rfl)
  have hlj : l ≤ j := by change k.val + 1 ≤ j.val; change k.val < j.val at hkj; omega
  have hlStart : P.length < (occ ∅ l).1.length := by
    by_contra hNot
    have hlMember : l ∈ leftLabels := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hkInterval.1.trans hCover.le, hlj⟩, by omega⟩
    have hle := Finset.le_max' leftLabels l hlMember
    exact (not_le_of_gt hCover.lt) hle
  have hlEnd : P.length + (List.replicate copies a.toWord).flatten.length ≤
      (occ ∅ l).1.length + (occ ∅ l).2.1.length := by
    by_contra hNot
    exact hNoInside l ⟨hlStart, by omega⟩
  have hLastSplit : (List.replicate copies a.toWord).flatten =
      (List.replicate (copies - 2) a.toWord).flatten ++ (List.replicate 2 a.toWord).flatten := by
    conv_lhs => rw [show copies = (copies - 2) + 2 by omega, List.replicate_add,
        List.flatten_append]
  have hLastWord : A.toWord = (P ++ (List.replicate (copies - 2) a.toWord).flatten) ++
      (List.replicate 2 a.toWord).flatten ++ Q := by
    simpa only [hLastSplit, List.append_assoc] using hWord
  obtain ⟨K, hPeriodL⟩ := hPeriod l
  have hlAfter := rank_fractional_occurrence_starts_after_foreign_periodic_span
    m n hm hn hbound s hs hprev a (roots ∅ l) ha hcan hnot (hRel l) 2 K A
    (P ++ (List.replicate (copies - 2) a.toWord).flatten) (List.replicate 2 a.toWord).flatten Q
    (occ ∅ l).1 (occ ∅ l).2.1 (occ ∅ l).2.2 hLastWord (hMarkWord l)
    (List.infix_refl _) (by rw [PowerRemainder.length_flatten_replicate]) hPeriodL (by
      have hLength := congrArg List.length hLastSplit
      simp only [List.length_append] at hLength ⊢
      omega)
  simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlAfter
  have hkBefore := hLeftEnd k hkData.2
  have hSpace : 2 * a.toWord.length + q * a.toWord.length ≤ (copies - 2) * a.toWord.length := by
    have hMul := Nat.mul_le_mul_right a.toWord.length (show 2 + q ≤ copies - 2 by omega)
    simpa only [Nat.add_mul] using hMul
  have hLeftPrefix : (occ ∅ k).1 ++ (occ ∅ k).2.1 <+: A.toWord := ⟨(occ ∅ k).2.2,
      (hMarkWord k).symm⟩
  have hRightPrefix : (occ ∅ l).1 <+: A.toWord :=
    ⟨(occ ∅ l).2.1 ++ (occ ∅ l).2.2, by simpa only [List.append_assoc] using (hMarkWord l).symm⟩
  obtain ⟨G, hG⟩ := List.prefix_of_prefix_length_le hLeftPrefix hRightPrefix (by
    simp only [List.length_append]
    omega)
  have hGapWord : A.toWord = ((occ ∅ k).1 ++ (occ ∅ k).2.1) ++ G ++
      ((occ ∅ l).2.1 ++ (occ ∅ l).2.2) := by
    simpa only [← hG, List.append_assoc] using hMarkWord l
  have hMiddleSplit : (List.replicate copies a.toWord).flatten =
      (List.replicate 2 a.toWord).flatten ++ (List.replicate q a.toWord).flatten ++
        (List.replicate (copies - 2 - q) a.toWord).flatten := by
    conv_lhs =>
      rw [show copies = 2 + q + (copies - 2 - q) by omega, List.replicate_add, List.flatten_append,
        List.replicate_add, List.flatten_append]
  have hMiddleWord : A.toWord = (P ++ (List.replicate 2 a.toWord).flatten) ++
      (List.replicate q a.toWord).flatten ++ ((List.replicate (copies - 2 - q) a.toWord).flatten
          ++ Q) := by
    simpa only [hMiddleSplit, List.append_assoc] using hWord
  have hMiddleInGap : (List.replicate q a.toWord).flatten <:+: G := by
    apply isInfix_of_literal_interval_containment A.toWord (P ++ (List.replicate 2
        a.toWord).flatten)
      (List.replicate q a.toWord).flatten ((List.replicate (copies - 2 - q) a.toWord).flatten ++ Q)
      ((occ ∅ k).1 ++ (occ ∅ k).2.1) G ((occ ∅ l).2.1 ++ (occ ∅ l).2.2)
      hMiddleWord hGapWord
    · simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      omega
    · have hGapLength := congrArg List.length hG
      simp only [List.length_append] at hGapLength
      simp only [List.length_append, PowerRemainder.length_flatten_replicate]
      omega
  exact ⟨k, l, G, hCover, hkInterval.1, hlj, hG.symm, hMiddleInGap, hkData.2, hlEnd⟩

/-- Project the actual gap while retaining the original public interface. -/
theorem exists_rank_consecutive_boundary_gap_of_foreign_power
    {m n s N : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ s - 1 → RankCoreHypotheses m n k triangles)
    {A : FreeGroup (Fin m)} {E : Fin N → Fin N → Prop} [DecidableRel E]
    {lengths : Fin N → ℕ}
    {cores : Fin N → List (Fin m × Bool)} {coreRoots : Fin N → FreeGroup (Fin m)}
    {words : Finset (Fin N) → FreeGroup (Fin m)}
    {occ sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m)}
    {left right : Finset (Fin N) → Fin N → List (Fin m × Bool)}
    (hFamily : RankCertificationFamilyHypotheses m n s N A E lengths cores coreRoots words
      occ roots left right sideOcc sideRoots)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ k ≤ s, relators n k))
    (q copies : ℕ) (hCopies : q + 4 ≤ copies)
    (P Q : List (Fin m × Bool))
    (hWord : A.toWord = P ++ (List.replicate copies a.toWord).flatten ++ Q)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate copies a.toWord).flatten) L u R ∧
      ∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n s ∧
        u <+: (List.replicate K b.toWord).flatten ∧ 78 * b.toWord.length ≤ u.length))
    (i j : Fin N) (hij : i ≤ j)
    (hInitial : (occ ∅ i).1.length ≤ P.length)
    (hTerminal : P.length + (List.replicate copies a.toWord).flatten.length ≤
      (occ ∅ j).1.length + (occ ∅ j).2.1.length)
    : ∃ k l : Fin N, ∃ G : List (Fin m × Bool),
      k ⋖ l ∧ i ≤ k ∧ l ≤ j ∧
        (occ ∅ l).1 = (occ ∅ k).1 ++ (occ ∅ k).2.1 ++ G ∧
          (List.replicate q a.toWord).flatten <:+: G := by
  obtain ⟨k, l, G, hCover, hik, hlj, hGap, hPower, _hStart, _hEnd⟩ :=
    exists_rank_consecutive_boundary_gap_with_endpoint_cuts_of_foreign_power
      hm hn hbound hs hprev hFamily a ha hcan hnot q copies hCopies
        P Q hWord hSmall i j hij hInitial hTerminal
  exact ⟨k, l, G, hCover, hik, hlj, hGap, hPower⟩

end BurnsideX.Proof
