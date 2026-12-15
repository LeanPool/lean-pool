/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InverseWords

/-! # The same phased inverse occurrence and its literal raw complement -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Select the period at the old right endpoint for an arbitrary fractional
prefix, including one longer than the deleted relator. The same root gives
both the inverse fractional word and the exact inverse raw complement. -/
theorem exists_inverse_fractional_complement_period (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (u : List (Fin m × Bool)) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten) :
    ∃ c : FreeGroup (Fin m), ∃ J : ℕ,
      c ^ n ∈ relators n r ∧ c.toWord.length = a.toWord.length ∧
      FreeGroup.invRev u <+: (List.replicate J c.toWord).flatten ∧
      ((a ^ n)⁻¹ * FreeGroup.mk u)⁻¹ =
        (c ^ n)⁻¹ * FreeGroup.mk (FreeGroup.invRev u) := by
  obtain ⟨b, k, t, hb, hblen, ht, _htshort, hword, hconj⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev a ha u K hu
  have husuffix : u <:+ (List.replicate (k + 1) b.toWord).flatten := by
    obtain ⟨P, hP⟩ := ht
    refine ⟨P, ?_⟩
    rw [hword, List.replicate_succ, List.flatten_cons, ← List.append_assoc, hP]
  have hinverse : FreeGroup.invRev u <+:
      (List.replicate (k + 1) b⁻¹.toWord).flatten := by
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using
      invRev_isSuffix husuffix
  have hbinv : b⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using
      relators_inv_of_core n r (by omega) hr hprev (b ^ n) hb
  have hphase : (FreeGroup.mk u)⁻¹ * a ^ n = b ^ n * (FreeGroup.mk u)⁻¹ := by
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using
      congrArg (· * (FreeGroup.mk u)⁻¹) (hconj n)
  refine ⟨b⁻¹, k + 1, hbinv, ?_, hinverse, ?_⟩
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hblen
  · simpa only [mul_inv_rev, inv_inv, inv_pow, ← FreeGroup.inv_mk] using hphase

end BurnsideX.Proof
