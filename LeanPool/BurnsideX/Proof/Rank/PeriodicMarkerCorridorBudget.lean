/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SmallGapInterface
public import LeanPool.BurnsideX.Proof.Rank.PeriodicMarkerWindows
public import LeanPool.BurnsideX.Proof.Rank.PeriodicSharpOverlap
public import LeanPool.BurnsideX.ART.Word.PeriodicMarkerCount

/-! # At most four actual periodic markers in a nonseparating corridor -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A marker-free literal corridor contains no full marker copy. -/
theorem periodic_marker_corridor_count_le_zero_of_free {α : Type*}
    (block marker H word L R X corridor Y : List α)
    (hblock : block = marker ++ H) (N : ℕ)
    (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hcorridor : word = X ++ corridor ++ Y) (hfree : ¬marker <:+: corridor) :
    ((Finset.range N).filter (fun k =>
      X.length ≤ L.length + k * block.length ∧
        L.length + k * block.length + marker.length ≤ X.length + corridor.length)).card ≤ 0 := by
  apply periodic_marker_count_le_of_forbidden_span block marker H word L R X corridor Y
    hblock N 0 hword hcorridor
  simpa only [List.replicate_zero, List.flatten_nil, List.nil_append] using hfree

/-- Two complete current markers at one tested periodic phase cannot both
lie in a current-relator fraction. Non-nesting first makes its root shorter
than the marker; the span of two markers then violates Fine--Wilf's sharp
sum-of-periods estimate. -/
theorem periodic_marker_corridor_count_le_one_in_relator_fraction (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (a b c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ j ≤ s, relators n j))
    (hb : b ^ n ∈ relators n s) (hc : c ^ n ∈ relators n s)
    (block H word L R X corridor Y : List (Fin m × Bool))
    (hrotate : List.IsRotated block a.toWord)
    (hblock : block = (List.replicate 15 c.toWord).flatten ++ H)
    (N J : ℕ) (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hcorridor : word = X ++ corridor ++ Y)
    (hperiod : corridor <:+: (List.replicate J b.toWord).flatten) :
    ((Finset.range N).filter (fun k =>
      X.length ≤ L.length + k * block.length ∧
        L.length + k * block.length + (List.replicate 15 c.toWord).flatten.length ≤
          X.length + corridor.length)).card ≤ 1 := by
  apply periodic_marker_count_le_of_forbidden_span block
    (List.replicate 15 c.toWord).flatten H word L R X corridor Y hblock N 1 hword hcorridor
  intro hsub
  let marker := (List.replicate 15 c.toWord).flatten
  let S := block ++ marker
  have hScorridor : S <:+: corridor := by
    simpa only [S, marker, List.replicate_one, List.flatten_singleton] using hsub
  have hmarker : marker <:+: S := by
    exact ⟨[], H ++ marker, by simp only [S, hblock, marker, List.nil_append, List.append_assoc]⟩
  have hshortb := relator_root_length_lt_fifteen_of_fifteen_power_infix
    (by omega : 0 < n) (by omega : 0 < s) c b hc hb J
      (hmarker.trans (hScorridor.trans hperiod))
  obtain ⟨j, hj⟩ := hrotate.symm
  have hlen : block.length = a.toWord.length := by
    have h := congrArg List.length hj
    simpa only [List.length_rotate] using h.symm
  have hSpre : S <+: (List.replicate 2 block).flatten := by
    refine ⟨H, ?_⟩
    simp only [S, marker, hblock, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hpower : (List.replicate 2 block).flatten <:+:
      (List.replicate 4 a.toWord).flatten := by
    have h := rotate_isInfix_double (List.replicate 2 a.toWord).flatten j
    rw [rotate_flatten_replicate, hj] at h
    simpa only [show 4 = 2 + 2 from rfl, List.replicate_add, List.flatten_append] using h
  have hshort := new_relator_overlap_lt_sum_of_periods m n hm hn hbound s (by omega)
    hprev a b ha hcan.cyclicallyReduced hnot hb 4 J S
      (hSpre.isInfix.trans hpower) (hScorridor.trans hperiod)
  have hSlen : S.length = a.toWord.length + 15 * c.toWord.length := by
    simp only [S, marker, List.length_append, PowerRemainder.length_flatten_replicate, hlen]
  omega

end BurnsideX.Proof
