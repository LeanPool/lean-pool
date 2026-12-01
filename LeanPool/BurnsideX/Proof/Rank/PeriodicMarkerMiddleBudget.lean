/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerCorridorBudget
public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerBoundary

/-! # Marker budgets in the actual free-periodic-free middle -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Count full copies in the SAME marked power. The two free caps contribute
zero, the current periodic middle at most one, and its two cuts at most two. -/
theorem periodic_marker_count_le_three_in_free_periodic_middle (m n : ℕ)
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
    (hblock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (N : ℕ) (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hcorridor : word = X ++ F ++ Y)
    (hF : RankFreePeriodicMiddleHypotheses m n s F D z E) :
    ((Finset.range N).filter (fun k =>
      X.length ≤ L.length + k * block.length ∧
        L.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          X.length + F.length)).card ≤ 3 := by
  have hDword : word = X ++ D ++ (z ++ E ++ Y) := by
    simpa only [hF.word, List.append_assoc] using hcorridor
  have hzword : word = (X ++ D) ++ z ++ (E ++ Y) := by
    simpa only [hF.word, List.append_assoc] using hcorridor
  have hEword : word = (X ++ D ++ z) ++ E ++ Y := by
    simpa only [hF.word, List.append_assoc] using hcorridor
  have hD := periodic_marker_corridor_count_le_zero_of_free block
    (List.replicate 15 c.toWord).flatten H word L R X D (z ++ E ++ Y)
      hblock N hword hDword (hF.left c hc)
  have hE := periodic_marker_corridor_count_le_zero_of_free block
    (List.replicate 15 c.toWord).flatten H word L R (X ++ D ++ z) E Y
      hblock N hword hEword (hF.right c hc)
  obtain ⟨b, J, hb, hz⟩ : ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      b ^ n ∈ relators n s ∧ z <:+: (List.replicate J b.toWord).flatten := by
    rcases hF.periodic with hzero | hperiod
    · refine ⟨c, 0, hc, ?_⟩
      simp only [hzero, List.replicate_zero, List.flatten_nil]
      exact List.infix_refl []
    · exact hperiod
  have hzcount := periodic_marker_corridor_count_le_one_in_relator_fraction m n hm hn
    hbound s hs hprev a b c ha hcan hnot hb hc block H
      word L R (X ++ D) z (E ++ Y) hrotate hblock N J hword hzword hz
  have hlen : (List.replicate 15 c.toWord).flatten.length ≤ block.length := by
    rw [hblock, List.length_append]
    omega
  have hparts := periodic_marker_count_three_parts_le N L.length block.length
    (List.replicate 15 c.toWord).flatten.length X.length (X.length + D.length)
      (X.length + D.length + z.length) (X.length + F.length) hlen
  simp only [hF.word, List.length_append, Nat.add_assoc] at hD hE hzcount hparts ⊢
  omega

/-- A two-cap free middle has only its single boundary crossing to charge. -/
theorem periodic_marker_count_le_one_in_two_free_caps {α : Type*}
    (block marker H word L R X F Y D E : List α) (hblock : block = marker ++ H)
    (N : ℕ) (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hcorridor : word = X ++ F ++ Y) (hF : F = D ++ E)
    (hDfree : ¬marker <:+: D) (hEfree : ¬marker <:+: E) :
    ((Finset.range N).filter (fun k =>
      X.length ≤ L.length + k * block.length ∧
        L.length + k * block.length + marker.length ≤ X.length + F.length)).card ≤ 1 := by
  have hDword : word = X ++ D ++ (E ++ Y) := by
    simpa only [hF, List.append_assoc] using hcorridor
  have hEword : word = (X ++ D) ++ E ++ Y := by
    simpa only [hF, List.append_assoc] using hcorridor
  have hD := periodic_marker_corridor_count_le_zero_of_free block marker H word L R
    X D (E ++ Y) hblock N hword hDword hDfree
  have hE := periodic_marker_corridor_count_le_zero_of_free block marker H word L R
    (X ++ D) E Y hblock N hword hEword hEfree
  have hlen : marker.length ≤ block.length := by
    rw [hblock, List.length_append]
    omega
  have hparts := periodic_marker_count_across_cut_le N L.length block.length marker.length
    X.length (X.length + D.length) (X.length + F.length) hlen
  simp only [hF, List.length_append, Nat.add_assoc] at hD hE hparts ⊢
  omega

end BurnsideX.Proof
