/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.PositiveComplementWords
public import LeanPool.BurnsideX.ART.Turns.ComplementLength

/-! # The exact short-complement range on both sides of one full relator -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A fractional word between n-30 and n+15 periods has a complement
shorter than thirty periods, including the empty complement at equality.
The two sign cases use their actual literal length equations. -/
theorem near_relator_complement_length_lt_thirty {m : ℕ}
    (a : FreeGroup (Fin m)) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hane : a.toWord ≠ []) (n K : ℕ) (hn : 30 ≤ n)
    (u : List (Fin m × Bool))
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlower : (n - 30) * a.toWord.length < u.length)
    (hupper : u.length < (n + 15) * a.toWord.length) :
    ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length := by
  by_cases hnegative : u.length ≤ n * a.toWord.length
  · have hlength := (complement_prefix_and_length a hacyc n u K hu hnegative
      ((a ^ n)⁻¹ * FreeGroup.mk u) rfl).2
    have hsplit : (n - 30) * a.toWord.length + 30 * a.toWord.length =
        n * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hn]
    omega
  · obtain ⟨_, _, hdelete, _⟩ := positive_complement_word_prefix_and_deletion
      a hacyc hane n K u hu (by omega) ((a ^ n)⁻¹ * FreeGroup.mk u) rfl
    have hlength := congrArg List.length hdelete
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlength
    rw [Nat.add_mul] at hupper
    have hbudget : 15 * a.toWord.length ≤ 30 * a.toWord.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

end BurnsideX.Proof
