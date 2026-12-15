/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Powers

/-!
# Word: Inverse

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace ART

/-- Inverting a literal repetition inverts its repeated block. -/
theorem invRev_flatten_replicate {α : Type*} (L : List (α × Bool)) (k : ℕ) :
    FreeGroup.invRev (List.replicate k L).flatten =
      (List.replicate k (FreeGroup.invRev L)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, FreeGroup.invRev_append, ih]
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]

/-- Inversion changes prefixes to suffixes. -/
theorem invRev_isPrefix {α : Type*} {u w : List (α × Bool)} (h : u <+: w) :
    FreeGroup.invRev u <:+ FreeGroup.invRev w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨FreeGroup.invRev v, by rw [← FreeGroup.invRev_append, hv]⟩

/-- Inversion changes suffixes to prefixes. -/
theorem invRev_isSuffix {α : Type*} {u w : List (α × Bool)} (h : u <:+ w) :
    FreeGroup.invRev u <+: FreeGroup.invRev w := by
  obtain ⟨v, hv⟩ := h
  exact ⟨FreeGroup.invRev v, by rw [← FreeGroup.invRev_append, hv]⟩

/-- Inversion preserves contiguous factors and reverses their contexts. -/
theorem invRev_isInfix {α : Type*} {u w : List (α × Bool)} (h : u <:+: w) :
    FreeGroup.invRev u <:+: FreeGroup.invRev w := by
  obtain ⟨L, R, hLR⟩ := h
  refine ⟨FreeGroup.invRev R, FreeGroup.invRev L, ?_⟩
  simpa only [FreeGroup.invRev_append, List.append_assoc] using congrArg FreeGroup.invRev hLR

end ART
