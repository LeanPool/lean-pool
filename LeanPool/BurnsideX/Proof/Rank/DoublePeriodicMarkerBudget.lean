/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SmallGapInterface
public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerWindows
public import LeanPool.BurnsideX.ART.Word.DoubleMarkerMiddle
public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerCount

/-! # Directional and middle budgets for double periodic markers -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Three full double markers in the free-periodic-free middle leave two
tested periods in its current-relator fraction, which is impossible. -/
theorem periodic_double_marker_count_le_two_in_free_periodic_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (a c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ j ≤ s, relators n j))
    (hc : c ^ n ∈ relators n s)
    (block H word L R X F Y D z E : List (Fin m × Bool))
    (hrotate : List.IsRotated block a.toWord)
    (hblock : block = (List.replicate 30 c.toWord).flatten ++ H)
    (N : ℕ) (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hcorridor : word = X ++ F ++ Y)
    (hF : RankFreePeriodicMiddleHypotheses m n s F D z E) :
    ((Finset.range N).filter (fun k =>
      X.length ≤ L.length + k * block.length ∧
        L.length + k * block.length + (List.replicate 30 c.toWord).flatten.length ≤
          X.length + F.length)).card ≤ 2 := by
  apply periodic_marker_count_le_of_forbidden_span block
    (List.replicate 30 c.toWord).flatten H word L R X F Y hblock N 2 hword hcorridor
  intro hspan
  let marker := (List.replicate 15 c.toWord).flatten
  have hdouble : (List.replicate 30 c.toWord).flatten = marker ++ marker := by
    rw [show 30 = 15 + 15 by omega, List.replicate_add, List.flatten_append]
  have hblock' : block = marker ++ marker ++ H := by rw [hblock, hdouble]
  obtain ⟨v, hvblock, hvz, hvlen⟩ :=
    exists_two_periods_in_middle_of_three_double_markers block marker H F D z E
      hblock' hF.word (hF.left c hc) (hF.right c hc)
        (by simpa only [hdouble, List.append_assoc] using hspan)
  obtain ⟨b, J, hb, hz⟩ : ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      b ^ n ∈ relators n s ∧ z <:+: (List.replicate J b.toWord).flatten := by
    rcases hF.periodic with hzero | hperiod
    · refine ⟨c, 0, hc, ?_⟩
      simpa only [hzero, List.replicate_zero, List.flatten_nil] using List.infix_refl z
    · exact hperiod
  obtain ⟨j, hj⟩ := hrotate.symm
  have hlength : block.length = a.toWord.length := by
    have hlen := congrArg List.length hj
    simpa only [List.length_rotate] using hlen.symm
  have hpower : (List.replicate 3 block).flatten <:+:
      (List.replicate 6 a.toWord).flatten := by
    have h := rotate_isInfix_double (List.replicate 3 a.toWord).flatten j
    rw [rotate_flatten_replicate, hj] at h
    simpa only [show 6 = 3 + 3 by omega, List.replicate_add, List.flatten_append] using h
  have hshort := new_relator_overlap_lt_two_periods m n hm hn hbound s hs hprev
    a b ha hcan hnot hb 6 J v (hvblock.trans hpower) (hvz.trans hz)
  omega

end BurnsideX.Proof
