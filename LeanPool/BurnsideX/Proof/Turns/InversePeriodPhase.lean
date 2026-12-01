/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.SuffixDecomposition
public import LeanPool.BurnsideX.Proof.Turns.Inversion

/-! # The explicit endpoint phase of an inverted fractional rank word -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The left-aligned period of the inverted word is the conjugate of the
inverse period at the old endpoint. Both its rank and its length are proved;
the formula also gives every conjugated power, not just one chosen exponent. -/
theorem inverse_rank_fractional_period_properties (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (u : List (Fin m × Bool)) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten) :
    let b := (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u
    b ^ n ∈ relators n r ∧ b.toWord.length = a.toWord.length ∧
      (∃ J : ℕ, FreeGroup.invRev u <+: (List.replicate J b.toWord).flatten) ∧
      ∀ N : ℕ, b ^ N = (FreeGroup.mk u)⁻¹ * (a ^ N)⁻¹ * FreeGroup.mk u := by
  obtain ⟨bEnd, k, t, hbEnd, hbEndLen, ht, _, huword, hconj⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev a ha u K hu
  have hphase : bEnd⁻¹ = (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u := by
    simpa only [pow_one, mul_inv_rev, inv_inv, mul_assoc] using
      (congrArg Inv.inv (hconj 1)).symm
  have hrel : bEnd⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (bEnd ^ n) hbEnd
  have hlen : bEnd⁻¹.toWord.length = a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hbEndLen
  have husuffix : u <:+ (List.replicate (k + 1) bEnd.toWord).flatten := by
    obtain ⟨P, hP⟩ := ht
    refine ⟨P, ?_⟩
    rw [huword, List.replicate_succ, List.flatten_cons, ← List.append_assoc, hP]
  have hperiod : FreeGroup.invRev u <+:
      (List.replicate (k + 1) bEnd⁻¹.toWord).flatten := by
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using invRev_isSuffix husuffix
  dsimp only
  rw [← hphase]
  refine ⟨hrel, hlen, ⟨k + 1, hperiod⟩, ?_⟩
  intro N
  simpa only [inv_pow, mul_inv_rev, inv_inv, mul_assoc] using
    (congrArg Inv.inv (hconj N)).symm

end BurnsideX.Proof
