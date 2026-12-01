/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FamilySideBounds
public import LeanPool.BurnsideX.Proof.Turns.MarkedCore

/-! # A fixed central mark in an initially processed complementary side -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The original μ=n−123 upper bound leaves strictly more than 93 periods
in its actual complement, after the full thirty-period correction allowance. -/
theorem initial_complement_length_gt_ninetythree (n d u v : ℕ) (hn : 123 ≤ n)
    (hu : u ≤ (n - 123) * d) (hbudget : (n - 30) * d < u + v) : 93 * d < v := by
  have hsplit : (n - 30) * d = (n - 123) * d + 93 * d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [hsplit] at hbudget
  omega

end BurnsideX.Proof
