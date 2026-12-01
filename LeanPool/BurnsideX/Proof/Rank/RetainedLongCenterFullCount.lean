/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RetainedLongCenterPhaseBudgets

/-! # Counting markers across a long retained center -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A retained current center of at least78 periods closes the full-middle
count. Two short side counts give nine; otherwise two guards on one side
bound the opposite prefix or suffix by one. All counts use the same phase. -/
theorem periodic_marker_full_count_contradiction_of_retained_long_center
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hCore : ∀ q, q ≤ s - 1 → RankCoreHypotheses m n q triangles)
    (W a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ q ≤ s, relators n q)) (hc : c ^ n ∈ relators n s)
    (P R block H phaseP phaseQ X F Y D z E : List (Fin m × Bool))
    (N M low high : ℕ) (hN : 15 ≤ N)
    (hOriginal : W.toWord = P ++ (List.replicate N a.toWord).flatten ++ R)
    (hPhase : W.toWord = phaseP ++ (List.replicate M block).flatten ++ phaseQ)
    (hRotate : List.IsRotated block a.toWord)
    (hBlock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (hPhaseStart : P.length ≤ phaseP.length)
    (hPhaseEnd : phaseP.length + M * block.length ≤ P.length + N * a.toWord.length)
    (hContext : W.toWord = X ++ F ++ Y)
    (hMiddle : RankFreePeriodicMiddleHypotheses m n s F D z E)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n s) (J : ℕ)
    (hFraction : z <:+: (List.replicate J b.toWord).flatten)
    (hLong : 78 * b.toWord.length ≤ z.length)
    (hSmall : ¬(∃ L u R : List (Fin m × Bool), L ≠ [] ∧ R ≠ [] ∧
      IsMaximalRankOccurrence n s (FreeGroup.mk (List.replicate N a.toWord).flatten) L u R ∧
      ∃ d : FreeGroup (Fin m), ∃ K : ℕ, d ^ n ∈ relators n s ∧
        u <+: (List.replicate K d.toWord).flatten ∧ 78 * d.toWord.length ≤ u.length))
    (hLower : N - 4 ≤ ((Finset.range M).filter (fun k => low ≤ phaseP.length + k * block.length ∧
      phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤ high)).card)
    (hLeftBound : ((Finset.range M).filter (fun k => low ≤ phaseP.length + k * block.length ∧
      phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          X.length)).card ≤ 4)
    (hRightBound : ((Finset.range M).filter (fun k => X.length + F.length ≤ phaseP.length + k *
        block.length ∧
      phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤ high)).card
          ≤ 4) : False := by
  classical
  let leftSlots := (Finset.range M).filter (fun k => low ≤ phaseP.length + k * block.length ∧
    phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤ X.length)
  let rightSlots := (Finset.range M).filter (fun k => X.length + F.length ≤ phaseP.length + k *
      block.length ∧
    phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤ high)
  have hMarkerLength : (List.replicate 15 c.toWord).flatten.length ≤ block.length := by
    rw [hBlock, List.length_append]
    omega
  by_cases hNotBothFew : leftSlots.card ≤ 2 ∧ rightSlots.card ≤ 2
  · have hMid := periodic_marker_count_le_three_in_free_periodic_middle
      m n hm hn hbound s hs hCore a c ha hcan hnot hc block H W.toWord phaseP phaseQ X F Y
      D z E hRotate hBlock M hPhase hContext hMiddle
    have hParts := periodic_marker_count_three_parts_le M phaseP.length block.length
      (List.replicate 15 c.toWord).flatten.length low X.length (X.length + F.length) high
          hMarkerLength
    dsimp only [leftSlots, rightSlots] at hNotBothFew
    omega
  let centerHead := X ++ D
  let centerTail := E ++ Y
  have hCenterWord : W.toWord = centerHead ++ z ++ centerTail := by
    simpa only [centerHead, centerTail, hMiddle.word, List.append_assoc] using hContext
  have hOriginalSmall := hSmall
  by_cases hRightMany : 3 ≤ rightSlots.card
  · have hAfterSubset : rightSlots ⊆ (Finset.range M).filter (fun k =>
        (centerHead ++ z).length ≤ phaseP.length + k * block.length) := by
      intro k hk
      have hData := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hData.1, ?_⟩
      have hLow := hData.2.1
      change X.length + F.length ≤ _ at hLow
      simp only [centerHead, hMiddle.word, List.length_append] at hLow ⊢
      omega
    have hAfterTwo : 2 ≤ ((Finset.range M).filter (fun k =>
        (centerHead ++ z).length ≤ phaseP.length + k * block.length)).card :=
      (show 2 ≤ rightSlots.card by omega).trans (Finset.card_le_card hAfterSubset)
    have hPrefixBound :=
      periodic_marker_prefix_count_le_one_of_two_markers_after_retained_long_center
        hm hn hbound (by omega) hCore W a c ha hcan hnot hc
      P R block H phaseP phaseQ centerHead z centerTail
      N M low
      hOriginal hPhase hRotate hBlock hPhaseStart hPhaseEnd hCenterWord
      b hb J hFraction hLong hAfterTwo hOriginalSmall
    have hEWord : W.toWord = (centerHead ++ z) ++ E ++ Y := by
      simpa only [centerTail, List.append_assoc] using hCenterWord
    have hECount := periodic_marker_corridor_count_le_zero_of_free block
      (List.replicate 15 c.toWord).flatten H W.toWord phaseP phaseQ
      (centerHead ++ z) E Y hBlock M hPhase hEWord (hMiddle.right c hc)
    have hParts := periodic_marker_count_three_parts_le M phaseP.length block.length
      (List.replicate 15 c.toWord).flatten.length
      low
      (centerHead ++ z).length (X.length + F.length)
      high hMarkerLength
    have hRightTotalBound := hRightBound
    simp only [centerHead, hMiddle.word, List.length_append, Nat.add_assoc]
      at hPrefixBound hECount hParts hRightTotalBound
    have hLowerBound := hLower
    simp only [Nat.add_assoc] at hLowerBound
    omega
  · have hLeftMany : 3 ≤ leftSlots.card := by omega
    have hBeforeSubset : leftSlots ⊆ (Finset.range M).filter (fun k =>
        phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          centerHead.length) := by
      intro k hk
      have hData := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hData.1, ?_⟩
      have hHigh := hData.2.2
      change _ ≤ X.length at hHigh
      simp only [centerHead, List.length_append]
      omega
    have hBeforeTwo : 2 ≤ ((Finset.range M).filter (fun k =>
        phaseP.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          centerHead.length)).card :=
      (show 2 ≤ leftSlots.card by omega).trans (Finset.card_le_card hBeforeSubset)
    have hSuffixBound :=
      periodic_marker_suffix_count_le_one_of_two_markers_before_retained_long_center
        hm hn hbound (by omega) hCore W a c ha hcan hnot hc
      P R block H phaseP phaseQ centerHead z centerTail
      N M high
      hOriginal hPhase hRotate hBlock hPhaseStart hPhaseEnd hCenterWord
      b hb J hFraction hLong hBeforeTwo hOriginalSmall
    have hDWord : W.toWord = X ++ D ++ (z ++ E ++ Y) := by
      simpa only [centerHead, centerTail, List.append_assoc] using hCenterWord
    have hDCount := periodic_marker_corridor_count_le_zero_of_free block
      (List.replicate 15 c.toWord).flatten H W.toWord phaseP phaseQ
      X D (z ++ E ++ Y) hBlock M hPhase hDWord (hMiddle.left c hc)
    have hParts := periodic_marker_count_three_parts_le M phaseP.length block.length
      (List.replicate 15 c.toWord).flatten.length
      low
      X.length centerHead.length high hMarkerLength
    simp only [centerHead, List.length_append, Nat.add_assoc] at hSuffixBound hDCount hParts
    have hLowerBound := hLower
    have hLeftTotalBound := hLeftBound
    simp only [Nat.add_assoc] at hLowerBound hLeftTotalBound
    omega

end BurnsideX.Proof
