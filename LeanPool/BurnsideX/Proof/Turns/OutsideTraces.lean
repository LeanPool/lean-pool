/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection

/-! # Long outside traces forced by a power-free changed region -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A counted occurrence meeting a 46-free changed region has a trace of
at least sixteen periods on one outside side. The closed threshold 78 and
strict middle bound make the equality case valid. -/
theorem long_outside_trace_of_rank_power_free_middle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (w x y z Q : List (Fin m × Bool))
    (hperiod : w <+: (List.replicate K a.toWord).flatten)
    (hword : w = x ++ y ++ z) (hcounted : 78 * a.toWord.length ≤ w.length)
    (hyQ : y <:+: Q)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q) :
    16 * a.toWord.length ≤ x.length ∨ 16 * a.toWord.length ≤ z.length := by
  have hyw : y <:+: w := ⟨x, z, hword.symm⟩
  have hshort := rank_fractional_infix_length_lt_of_rank_power_free
    m n hm hn hbound r hr hprev a ha 46 K Q y hfree hyQ (hyw.trans hperiod.isInfix)
  rw [hword, List.length_append, List.length_append] at hcounted
  omega

/-- A counted occurrence not strictly inside either outside context belongs
to one of the two long-trace boundary families. Endpoints equal to a cut are
included, which is necessary when the changed middle is empty. -/
theorem free_middle_occurrence_has_boundary_trace (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (w L u R P Q S : List (Fin m × Bool))
    (hperiod : u <+: (List.replicate K a.toWord).flatten)
    (hword : w = L ++ u ++ R) (hcontext : w = P ++ Q ++ S)
    (hcounted : 78 * a.toWord.length ≤ u.length)
    (hleft : P.length ≤ L.length + u.length)
    (hright : L.length ≤ P.length + Q.length)
    (hfree : ∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
      ¬(List.replicate 46 b.toWord).flatten <:+: Q) :
    L.length + 16 * a.toWord.length ≤ P.length ∨
      P.length + Q.length + 16 * a.toWord.length ≤ L.length + u.length := by
  obtain ⟨x, y, z, hu, hyQ, hxpos, hypos⟩ := exists_positioned_middle_intersection
    w L u R P Q S hword hcontext hleft hright
  have htrace := long_outside_trace_of_rank_power_free_middle
    m n hm hn hbound r hr hprev a ha K u x y z Q hperiod hu hcounted hyQ hfree
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hlen := congrArg List.length hu
  simp only [List.length_append] at hlen
  rcases htrace with htrace | htrace
  · left
    omega
  · right
    omega

end BurnsideX.Proof
