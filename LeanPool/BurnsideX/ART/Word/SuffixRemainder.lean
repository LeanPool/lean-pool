/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PowerRemainder
public import LeanPool.BurnsideX.ART.Word.Inverse

/-! # Proper remainders of suffixes of repeated periods -/

@[expose] public section

namespace ART.PowerRemainder

/-- A suffix of a repeated nonempty period has a proper suffix remainder
followed by whole copies of that same period. Inversion reuses the existing
prefix-remainder theorem and restores the original endpoint phase. -/
theorem exists_of_suffix_power {α : Type*} (a u : List (α × Bool)) (ha : a ≠ []) (K : ℕ)
    (hu : u <:+ (List.replicate K a).flatten) :
    ∃ k : ℕ, ∃ t : List (α × Bool), t <:+ a ∧ t.length < a.length ∧
      u = t ++ (List.replicate k a).flatten := by
  have hane : FreeGroup.invRev a ≠ [] := by
    intro hzero
    have hlen := congrArg List.length hzero
    simp only [FreeGroup.invRev_length, List.length_nil] at hlen
    exact ha (List.length_eq_zero_iff.mp hlen)
  have hup : FreeGroup.invRev u <+: (List.replicate K (FreeGroup.invRev a)).flatten := by
    simpa only [invRev_flatten_replicate] using invRev_isSuffix hu
  obtain ⟨k, t, ht, htshort, hword⟩ := exists_of_prefix_power (FreeGroup.invRev a)
    (FreeGroup.invRev u) hane K hup
  refine ⟨k, FreeGroup.invRev t, ?_, ?_, ?_⟩
  · simpa only [FreeGroup.invRev_invRev] using invRev_isPrefix ht
  · simpa only [FreeGroup.invRev_length] using htshort
  · simpa only [FreeGroup.invRev_invRev, FreeGroup.invRev_append, invRev_flatten_replicate]
      using congrArg FreeGroup.invRev hword

end ART.PowerRemainder
