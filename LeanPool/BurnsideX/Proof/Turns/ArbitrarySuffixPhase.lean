/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InverseWords
public import LeanPool.BurnsideX.Proof.Turns.SuffixPhase

/-! # A common suffix fixes the endpoint relator at arbitrary power lengths -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The endpoint phase comparison does not require either occurrence to
fit in one n-th power. The existing suffix-period decomposition supplies
the conjugacy identity for arbitrarily many repetitions. -/
theorem conjugated_relator_eq_of_common_long_suffix_in_powers (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (u v x : List (Fin m × Bool)) (K J : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hxu : x <:+ u) (hxv : x <:+ v) (hlong : 16 * a.toWord.length ≤ x.length) :
    (FreeGroup.mk u)⁻¹ * a ^ n * FreeGroup.mk u =
      (FreeGroup.mk v)⁻¹ * b ^ n * FreeGroup.mk v := by
  obtain ⟨c, k, t, hc, hclen, ht, _, hwordU, hconjU⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev a ha u K hu
  obtain ⟨d, l, s, hd, _hdlen, hs, _, hwordV, hconjV⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev b hb v J hv
  have huSuffix : u <:+ (List.replicate (k + 1) c.toWord).flatten := by
    obtain ⟨P, hP⟩ := ht
    refine ⟨P, ?_⟩
    rw [hwordU, List.replicate_succ, List.flatten_cons, ← List.append_assoc, hP]
  have hvSuffix : v <:+ (List.replicate (l + 1) d.toWord).flatten := by
    obtain ⟨P, hP⟩ := hs
    refine ⟨P, ?_⟩
    rw [hwordV, List.replicate_succ, List.flatten_cons, ← List.append_assoc, hP]
  have hci : c⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (c ^ n) hc
  have hdi : d⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (d ^ n) hd
  have huInv : FreeGroup.invRev u <+:
      (List.replicate (k + 1) c⁻¹.toWord).flatten := by
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using invRev_isSuffix huSuffix
  have hvInv : FreeGroup.invRev v <+:
      (List.replicate (l + 1) d⁻¹.toWord).flatten := by
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using invRev_isSuffix hvSuffix
  have hcdInv : c⁻¹ = d⁻¹ := eq_of_aligned_rank_periods_long n r (by omega) hr
    c⁻¹ d⁻¹ hci hdi (FreeGroup.invRev x) (k + 1) (l + 1)
    ((invRev_isSuffix hxu).trans huInv) ((invRev_isSuffix hxv).trans hvInv)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length, hclen] using hlong)
  have hcd : c = d := inv_injective hcdInv
  exact (hconjU n).trans ((congrArg (fun z : FreeGroup (Fin m) => z ^ n) hcd).trans
    (hconjV n).symm)

end BurnsideX.Proof
