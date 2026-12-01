/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega

/-! # Convert congruent doubled cut positions to actual nonnegative lifts -/

@[expose] public section

namespace ART

/-- Adding whole periods to the rotation origin makes its winding count
nonnegative, while preserving the original rotation phase. -/
theorem exists_nonnegative_even_cut_lift (p source target origin : ℕ)
    (h : (target + 2 * origin) % (2 * p) = source % (2 * p)) :
    ∃ k cycles : ℕ,
      target + 2 * (origin + p * k) = source + 2 * p * cycles := by
  refine ⟨source / (2 * p), (target + 2 * origin) / (2 * p), ?_⟩
  have htarget := Nat.mod_add_div (target + 2 * origin) (2 * p)
  have hsource := Nat.mod_add_div source (2 * p)
  calc
    _ = (target + 2 * origin) + (2 * p) * (source / (2 * p)) := by ring
    _ = _ := by omega

/-- For complemented cuts the sum determines a nonnegative origin in the
same phase. This also proves the required parity of the starting sum. -/
theorem exists_complemented_even_cut_lift (p total origin : ℕ)
    (h : total % (2 * p) = (2 * origin) % (2 * p)) :
    ∃ cycles : ℕ, total = 2 * (p * cycles + origin % p) := by
  refine ⟨total / (2 * p), ?_⟩
  have htotal := Nat.mod_add_div total (2 * p)
  rw [Nat.mul_mod_mul_left] at h
  calc
    total = 2 * (origin % p) + (2 * p) * (total / (2 * p)) := by omega
    _ = _ := by ring

end ART
