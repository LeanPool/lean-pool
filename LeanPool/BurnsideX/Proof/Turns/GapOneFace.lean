/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodOverlapToggleBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.ShrinkingFaceOverlap
public import LeanPool.BurnsideX.Proof.Turns.ReverseDiagramSuffix

/-! # Pulling back the left endpoint of a gap from a forward diagram -/

@[expose] public section

namespace BurnsideX.Proof

open ART

/-- Pull back a long occurrence lying to the left of the processed boundary.
A loss exceeding 30 periods exposes a literal terminal overlap of the
original, untracked observer with the processed boundary. -/
theorem gap_old_left_of_forward_diagram_with_overlap (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hhi : u.length ≤ (n - 46) * a.toWord.length)
    (p d₁ d₂ d₃ e root : FreeGroup (Fin m))
    (middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiag : RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p d₁ d₂ d₃ e root middle tail observer a.toWord.length)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (M z T : List (Fin m × Bool)) (J : ℕ)
    (hmaxZ : IsMaximalRankOccurrence n r B M z T)
    (hz : z <+: (List.replicate J c.toWord).flatten)
    (hzlong : 47 * c.toWord.length ≤ z.length)
    (hleft : M.length < observer.1.length) :
    ∃ old oldRight : List (Fin m × Bool), ∃ I : ℕ, ∃ x : List (Fin m × Bool),
      IsMaximalRankOccurrence n r A M old oldRight ∧
      old <+: (List.replicate I c.toWord).flatten ∧
      x <+: z ∧ x <+: old ∧ 16 * c.toWord.length ≤ x.length ∧
      z.length < x.length + 31 * c.toWord.length ∧
      z.length < old.length + 31 * c.toWord.length ∧ M.length < L.length ∧
      (z.length ≤ old.length + 30 * c.toWord.length ∨
        ∃ o : List (Fin m × Bool),
          o <:+ z ∧ o.HasPeriod root.toWord.length ∧
          15 * c.toWord.length < o.length ∧ o.length < 16 * c.toWord.length ∧
          root.toWord.length < 15 * c.toWord.length ∧
          o.length < c.toWord.length + root.toWord.length ∧
          z.length < old.length + (15 * c.toWord.length + o.length)) := by
  obtain ⟨old, oldRight, I, x, hOld, hOldPeriod, hxZ, hxOld, hxLong,
    _, hTraceLoss, hLengthLoss, hContext⟩ :=
    exists_old_left_occurrence_of_forward_complement_diagram m n hm hn hbound r hr hprev A B a
      ha L u R K hmax hu hhi p d₁ d₂ d₃ e root middle tail observer hDiag
      c hc M z T J hmaxZ hz hzlong hleft
  refine ⟨old, oldRight, I, x, hOld, hOldPeriod, hxZ, hxOld, hxLong, hTraceLoss, hLengthLoss,
      hContext, ?_⟩
  by_cases hShort : z.length ≤ old.length + 30 * c.toWord.length
  · exact Or.inl hShort
  apply Or.inr
  have hShrink := Nat.lt_of_not_ge hShort
  let oldTail := d₁.toWord ++ u ++ R
  let newTail := d₃.toWord ++ middle ++ tail
  have hFrameA : A.toWord = p.toWord ++ oldTail := by
    simpa only [hDiag.left, oldTail, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hFrameB : B.toWord = p.toWord ++ newTail := by
    simpa only [newTail, List.append_assoc] using hDiag.word
  have hAnchor : max M.length p.toWord.length ≤ M.length + old.length := by
    apply max_le (Nat.le_add_right _ _)
    apply Nat.le_of_not_gt
    intro hInterior
    obtain ⟨Q, _, _, _, hCarry⟩ := exists_maximalRankOccurrence_in_common_prefix
      m n hm hn hbound r hprev A B p.toWord oldTail newTail M old oldRight
      hFrameA hFrameB hOld hInterior
    have hEq := maximalRankOccurrence_start_injOn n r B
      (x₁ := (M, old, Q ++ newTail)) (x₂ := (M, z, T)) hCarry hmaxZ rfl
    have hzlen : old.length = z.length := congrArg (fun v => v.2.1.length) hEq
    exact (not_lt_of_ge (Nat.le_add_right old.length _)) (by rw [← hzlen] at hShrink; exact hShrink)
  obtain ⟨o, hoZ, hoCorner, hoLong, hLoss, hPosition⟩ :=
    exists_overlap_of_large_shrink_at_free_cut hm hn hbound hr hprev B d₃ c
      p.toWord (middle ++ tail) M z T observer.1 observer.2.1 observer.2.2
      (by simpa only [List.append_assoc] using hDiag.word)
      (IsCanonicalTriangle.free hDiag.triangle).2.2 hmaxZ hDiag.maximal hc J hz
      hleft hDiag.contains_start old.length hAnchor hShrink
  obtain ⟨Q, hFrac⟩ := hDiag.fractional
  have hRel : root ^ n ∈ relators n r := hDiag.relator
  have hoFine := hmaxZ.end_lt_start_add_fine_wilf hm hn hbound hr hprev B M z T
    observer.1 observer.2.1 observer.2.2 hDiag.maximal c root hc hRel J Q hz hFrac hleft
  rw [hPosition] at hoFine
  have hoFine' := (Nat.lt_of_add_lt_add_left hoFine).trans_le (Nat.sub_le _ _)
  have hRootShort : root.toWord.length < 15 * c.toWord.length := by
    apply Nat.lt_of_not_ge
    intro hRootLong
    have h := hmaxZ.end_lt_start_add_of_long_neighbour_period hm hn hbound hr hprev B M z T
      observer.1 observer.2.1 observer.2.2 hDiag.maximal c root hc hRel J Q hz hFrac hleft hRootLong
    rw [hPosition] at h
    exact (not_lt_of_ge hoLong.le) (Nat.lt_of_add_lt_add_left h)
  have hoSmall : o.length < 16 * c.toWord.length := by
    trans c.toWord.length + root.toWord.length
    · exact hoFine'
    · rw [show (16 : ℕ) * c.toWord.length = 15 * c.toWord.length + c.toWord.length from
        Nat.succ_mul 15 _]
      exact (Nat.add_lt_add_left hRootShort c.toWord.length).trans_eq (Nat.add_comm _ _)
  exact ⟨o, hoZ, (hasPeriod_flatten_replicate root.toWord Q).infix
    (hoCorner.isInfix.trans hFrac.isInfix), hoLong, hoSmall, hRootShort, hoFine', hLoss⟩


end BurnsideX.Proof
