/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Alignment
public import LeanPool.BurnsideX.ART.Word.PeriodCuts

/-! # Aligned rank roots at positioned cuts, with their conjugation law -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Choose the rotated root at an explicit cut once, retaining its rank,
period length, fractional prefix and conjugation law for every exponent. -/
theorem exists_rank_period_at_cut (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (L u : List (Fin m × Bool)) (K : ℕ)
    (hprefix : L ++ u <+: (List.replicate K a.toWord).flatten) :
    ∃ d : FreeGroup (Fin m), d ^ n ∈ relators n r ∧ d.toWord.length = a.toWord.length ∧
      u <+: (List.replicate K d.toWord).flatten ∧
      ∀ N : ℕ, (FreeGroup.mk L)⁻¹ * a ^ N * FreeGroup.mk L = d ^ N := by
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hrotcyc := cyclicallyReduced_rotate a.toWord haprop.2 L.length
  let d := FreeGroup.mk (a.toWord.rotate L.length)
  have hdword : d.toWord = a.toWord.rotate L.length := by
    rw [FreeGroup.toWord_mk, hrotcyc.isReduced.reduce_eq]
  have hdrel := relators_rotate_of_core m n hm hn hbound r hr hprev (a ^ n) ha L.length
  rw [← pow_mk_rotate_of_cyclicallyReduced a haprop.2 n L.length] at hdrel
  refine ⟨d, hdrel, ?_, ?_, ?_⟩
  · rw [hdword, List.length_rotate]
  · rw [hdword]
    exact prefix_rotated_period_after_cut a.toWord L u K hprefix
  · intro N
    exact conjugate_pow_by_periodic_prefix a (fun h => haprop.1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)) L K ((List.prefix_append L u).trans hprefix) N

end BurnsideX.Proof
