/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-! # Padding a complement into three periodic factors -/

@[expose] public section

namespace ART

/-- The two padding exponents cancel against the middle inverse power. This
is an identity in any group; no quotient relation is used. -/
theorem padded_power_identity {G : Type*} [Group G] (a : G) (n k P Q : ℕ)
    (h : k + Q = P + P + n) :
    a ^ P * (a⁻¹) ^ Q * a ^ P = (a ^ n)⁻¹ * a ^ k := by
  have hcast : (k : ℤ) + Q = (P : ℤ) + P + n := by exact_mod_cast h
  simp only [← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
  congr 1
  omega

/-- The source's three-factor replacement, with all natural-exponent
subtractions justified. The outer factors retain the original contexts. -/
theorem padded_complement_product {G : Type*} [Group G] (a L b R : G)
    (n k N : ℕ) (hk : k ≤ 2 * N + 30 + n) :
    L * ((a ^ n)⁻¹ * (a ^ k * b)) * R =
      (L * a ^ (N + 15)) * (a⁻¹) ^ (2 * N + 30 + n - k) *
        (a ^ (N + 15) * b * R) := by
  have h := padded_power_identity a n k (N + 15) (2 * N + 30 + n - k) (by omega)
  simpa only [mul_assoc] using congrArg (fun x => L * x * b * R) h.symm

end ART
