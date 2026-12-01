/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.PeriodCuts

/-! # The literal inverse period at a fractional endpoint -/

@[expose] public section

namespace ART

/-- Inverting the period at the endpoint of an actual fractional prefix
inverts the corresponding cyclic rotation of every power word. -/
theorem inverse_period_power_word {α : Type*} [DecidableEq α]
    (a : FreeGroup α) (ha : FreeGroup.IsCyclicallyReduced a.toWord) (hne : a.toWord ≠ [])
    (u : List (α × Bool)) (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (c : FreeGroup α) (hc : c = (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u) (N : ℕ) :
    (c ^ N).toWord = FreeGroup.invRev ((a ^ N).toWord.rotate u.length) := by
  have hconj := conjugate_pow_by_periodic_prefix a hne u K hu N
  have hpower : c ^ N = (FreeGroup.mk u)⁻¹ * (a ^ N)⁻¹ * FreeGroup.mk u := by
    rw [hc]
    simpa only [inv_inv, inv_pow] using
      (conj_pow (a := (FreeGroup.mk u)⁻¹) (b := a⁻¹) (i := N))
  have hgroup : c ^ N = (FreeGroup.mk ((a ^ N).toWord.rotate u.length))⁻¹ := by
    rw [hpower, ← pow_mk_rotate_of_cyclicallyReduced a ha N u.length]
    simpa only [mul_inv_rev, inv_inv, inv_pow, mul_assoc] using congrArg Inv.inv hconj
  have hpowCyc : FreeGroup.IsCyclicallyReduced (a ^ N).toWord := by
    rw [word_pow_of_cyclicallyReduced a ha N]
    exact ha.flatten_replicate N
  have hred : FreeGroup.IsReduced ((a ^ N).toWord.rotate u.length) :=
    (cyclicallyReduced_rotate _ hpowCyc _).isReduced
  rw [hgroup, FreeGroup.toWord_inv, FreeGroup.toWord_mk, hred.reduce_eq]

end ART
