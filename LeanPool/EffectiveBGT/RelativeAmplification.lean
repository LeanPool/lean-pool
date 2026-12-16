/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.RelativeTrap
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! If the finite-by-nilpotent conclusion fails then products of
short conjugates expand even after padding by a word ball. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T U : Finset G}
variable {i j k l m n p r R K : ℕ}


open Classical in
theorem pad_factor (s : Alphabet S) (bd : (S ^ (R + r)).card ≤ K * (S ^ r).card) (U : Finset G) :
    (U * S ^ R).card ≤ K * (U * S ^ r).card := by
  have inv : (S ^ R)⁻¹ = S ^ R := by
    ext x
    rw [mem_inv]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact inv_power s.inv hy
    exact fun a => ⟨x⁻¹, inv_power s.inv a, inv_inv x⟩
  have h := ruzsa_triangle_inequality_mul_mul_invMul U (S ^ r) (S ^ R)
  rw [inv, ← pow_add] at h
  exact Nat.le_of_mul_le_mul_right
    (h.trans ((Nat.mul_le_mul_left _ bd).trans_eq (by ring))) (card_pos.mpr ⟨_, one_mem_pow s.unit⟩)

open Classical in
theorem grow_pool (s : Alphabet S) (t : Alphabet T) (gap : 200 * r ≤ R) (kp : 0 < K)
    (bd : (S ^ (R + r)).card ≤ K * (S ^ r).card) (bad : ¬ FiniteDown (gen T)) (i : ℕ)
    (np : 0 < n) :
    2 * (Pool S T i n R).card ≤ (Pool S T (i + 4 * R) (n * ((2 * K) ^ slabExponent + 1)) R).card
        := by
  rw [Nat.mul_add, mul_one]
  by_contra! h
  exact bad (trap s t gap (by omega : 2 ≤ 2 * K) np h
    (h.le.trans ((Nat.mul_le_mul_left _ (pad_factor s bd ((spin S T i) ^ n))).trans_eq
      (mul_assoc _ _ _).symm)))

open Classical in
theorem amplify (s : Alphabet S) (t : Alphabet T) (gap : 200 * r ≤ R) (kp : 0 < K)
    (bd : (S ^ (R + r)).card ≤ K * (S ^ r).card) (bad : ¬ FiniteDown (gen T)) (v : ℕ) :
    2 ^ v * (S ^ R).card ≤ (Pool S T (v * (4 * R)) (((2 * K) ^ slabExponent + 1) ^ v) R).card := by
  induction v with
  | zero =>
    simp only [pow_zero, one_mul]
    apply card_le_card
    intro x hx
    exact mem_mul.mpr ⟨1, one_mem_pow (spin_alpha s t _).unit, x, hx, one_mul _⟩
  | succ v ih =>
    rw [pow_succ' 2 v, mul_assoc, Nat.succ_mul v (4 * R), pow_succ]
    exact (Nat.mul_le_mul_left 2 ih).trans (grow_pool s t gap kp bd bad _ (by positivity))

open Classical in
theorem pool_escape (s : Alphabet S) (t : Alphabet T) (gap : 200 * r ≤ R) (kp : 0 < K)
    (bd : (S ^ (R + r)).card ≤ K * (S ^ r).card) (bad : ¬ FiniteDown (gen T)) (v : ℕ)
    (vol : (S ^ (m + R)).card < 2 ^ v * (S ^ R).card) :
    ∃ x ∈ (spin S T (v * (4 * R))) ^ (((2 * K) ^ slabExponent + 1) ^ v), x ∉ S ^ m := by
  by_contra! h
  apply (vol.trans_le (amplify s t gap kp bd bad v)).not_ge
  apply card_le_card
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp hx
  exact mem_power (h y hy) hz

end BGT.Gap
