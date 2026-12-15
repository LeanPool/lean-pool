/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Turns.ComplementLength
public import LeanPool.BurnsideX.ART.Word.PeriodGluing

/-! # Periods of the two complementary cyclic cuts -/

@[expose] public section

namespace ART

/-- A prefix and its inverse complement give two cyclic cuts of the relator.
Both have the original period length, with no root-uniqueness assumption. -/
theorem hasPeriod_complementary_cuts {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (n : ℕ) (u : List (α × Bool)) (hu : u <+: (List.replicate n a.toWord).flatten)
    (v : FreeGroup α) (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) :
    List.HasPeriod (FreeGroup.invRev u ++ v.toWord) a.toWord.length ∧
      List.HasPeriod (u ++ FreeGroup.invRev v.toWord) a.toWord.length := by
  obtain ⟨w, hw, hvword⟩ := exists_complement_suffix a hacyc n u hu v hv
  have hcut : w ++ u <:+:
      (List.replicate n a.toWord).flatten ++ (List.replicate n a.toWord).flatten := by
    refine ⟨u, w, ?_⟩
    rw [← hw]
    simp only [List.append_assoc]
  have hrotated : FreeGroup.invRev u ++ v.toWord <:+:
      (List.replicate (n + n) (a⁻¹).toWord).flatten := by
    have h := invRev_isInfix hcut
    simpa only [FreeGroup.invRev_append, invRev_flatten_replicate,
      ← FreeGroup.toWord_inv, ← List.flatten_append, ← List.replicate_add, ← hvword] using h
  have hperinv : List.HasPeriod
      (List.replicate (n + n) (a⁻¹).toWord).flatten a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using
      hasPeriod_flatten_replicate (a⁻¹).toWord (n + n)
  refine ⟨hperinv.infix hrotated, ?_⟩
  have hfull : u ++ FreeGroup.invRev v.toWord = (List.replicate n a.toWord).flatten := by
    simpa only [hvword, FreeGroup.invRev_invRev] using hw
  rw [hfull]
  exact hasPeriod_flatten_replicate a.toWord n

end ART
