/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicSharpOverlap
public import LeanPool.BurnsideX.ART.Word.PowerRemainder

/-! # A marked whole period cannot lie in a current relator fraction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The full tested period and its next current marker exceed the sharp
overlap bound for every current relator fraction. Both literal phases are
kept; equality of unaligned root lengths is not used. -/
theorem not_periodic_marker_span_in_relator_fraction (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ s - 1 → RankCoreHypotheses m n j triangles)
    (a b c : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n (s - 1) a)
    (hnot : a ^ n ∉ (⋃ j ≤ s, relators n j))
    (hb : b ^ n ∈ relators n s) (hc : c ^ n ∈ relators n s)
    (block H : List (Fin m × Bool))
    (hrotate : List.IsRotated block a.toWord)
    (hblock : block = (List.replicate 15 c.toWord).flatten ++ H) (J : ℕ) :
    ¬block ++ (List.replicate 15 c.toWord).flatten <:+:
      (List.replicate J b.toWord).flatten := by
  intro hsub
  let marker := (List.replicate 15 c.toWord).flatten
  let S := block ++ marker
  have hmarker : marker <:+: S :=
    ⟨[], H ++ marker, by simp only [S, hblock, marker, List.nil_append, List.append_assoc]⟩
  have hshortb := relator_root_length_lt_fifteen_of_fifteen_power_infix
    (by omega : 0 < n) (by omega : 0 < s) c b hc hb J (hmarker.trans hsub)
  have hlen : block.length = a.toWord.length := hrotate.perm.length_eq
  have hSpre : S <+: (List.replicate 2 block).flatten := by
    refine ⟨H, ?_⟩
    simp only [S, marker, hblock, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  obtain ⟨j, hj⟩ := hrotate.symm
  have hpower : (List.replicate 2 block).flatten <:+:
      (List.replicate 4 a.toWord).flatten := by
    have h := rotate_isInfix_double (List.replicate 2 a.toWord).flatten j
    rw [rotate_flatten_replicate, hj] at h
    simpa only [show 4 = 2 + 2 from rfl, List.replicate_add, List.flatten_append] using h
  have hshort := new_relator_overlap_lt_sum_of_periods m n hm hn hbound s (by omega)
    hprev a b ha hcan.cyclicallyReduced hnot hb 4 J S (hSpre.isInfix.trans hpower) hsub
  have hSlen : S.length = a.toWord.length + 15 * c.toWord.length := by
    simp only [S, marker, List.length_append, PowerRemainder.length_flatten_replicate, hlen]
  omega

end BurnsideX.Proof
