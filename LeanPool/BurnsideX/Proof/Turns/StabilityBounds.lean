/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Algebra.Order.Ring.Nat

/-! # Stability bounds when at most two neighbors turn -/

@[expose] public section

namespace BurnsideX.Proof

theorem initial_rank_turn_stability_bounds (n k d u : ℕ) (hk : k ≤ 2)
    (hlo : 78 * d ≤ u) (hhi : u ≤ (n - 122) * d) :
    (16 + 31 * k) * d ≤ u ∧ u ≤ (n - (60 + 31 * k)) * d := by
  have h62 : 31 * k ≤ 62 := Nat.mul_le_mul_left 31 hk
  exact ⟨(Nat.mul_le_mul_right d (Nat.add_le_add_left h62 16)).trans hlo,
    hhi.trans (Nat.mul_le_mul_right d (Nat.sub_le_sub_left (Nat.add_le_add_left h62 60) n))⟩

theorem rank_turn_stability_bounds_after_neighbour (n k d u v : ℕ)
    (hn : 491 ≤ n) (hk : 0 < k) (hk₂ : k ≤ 2)
    (hlo : (16 + 31 * k) * d ≤ u) (hhi : u ≤ (n - (60 + 31 * k)) * d)
    (hchange₁ : u < v + 31 * d) (hchange₂ : v < u + 31 * d) :
    (16 + 31 * (k - 1)) * d ≤ v ∧ v ≤ (n - (60 + 31 * (k - 1))) * d := by
  have h31 : 31 * (k - 1) + 31 = 31 * k := by
    rw [← Nat.mul_one 31, ← Nat.mul_add, Nat.sub_add_cancel hk]
  have hlow : (16 + 31 * k) * d = (16 + 31 * (k - 1)) * d + 31 * d := by
    rw [← Nat.add_mul, Nat.add_assoc, h31]
  have hnk : 60 + 31 * k ≤ n :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 31 hk₂) 60).trans
      ((Nat.le_add_right 122 369).trans hn)
  have hsmall : 60 + 31 * (k - 1) ≤ n :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 31 (Nat.sub_le k 1)) 60).trans hnk
  have hhalf : n - (60 + 31 * (k - 1)) = (n - (60 + 31 * k)) + 31 := by
    apply (Nat.sub_eq_iff_eq_add hsmall).2
    rw [Nat.add_assoc, Nat.add_comm 31 (60 + 31 * (k - 1)), Nat.add_assoc 60, h31,
      Nat.sub_add_cancel hnk]
  have hhigh : (n - (60 + 31 * (k - 1))) * d =
      (n - (60 + 31 * k)) * d + 31 * d := by
    rw [hhalf, Nat.add_mul]
  rw [hlow] at hlo
  rw [hhigh]
  exact ⟨(Nat.lt_of_add_lt_add_right (hlo.trans_lt hchange₁)).le,
    (hchange₂.trans_le (Nat.add_le_add_right hhi _)).le⟩

theorem rank_turn_seed_budget_of_stability (n k d u seed l t q : ℕ)
    (hn : 491 ≤ n) (hk : k ≤ 2)
    (hhi : u ≤ (n - (60 + 31 * k)) * d)
    (hseed : (n - 30) * d < u + seed)
    (hloss : l + t = 16 * k * d) (hq : q ≤ 30 + 15 * k) :
    q * d + l + t ≤ seed := by
  have hn30 : 30 ≤ n := (Nat.le_add_right 30 461).trans hn
  have hnk : 60 + 31 * k ≤ n :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 31 hk) 60).trans
      ((Nat.le_add_right 122 369).trans hn)
  have hsum : n - 30 = n - (60 + 31 * k) + (30 + 31 * k) := by
    apply (Nat.sub_eq_iff_eq_add hn30).2
    rw [Nat.add_assoc, Nat.add_right_comm 30, Nat.sub_add_cancel hnk]
  have hsplit : (n - 30) * d = (n - (60 + 31 * k)) * d + (30 + 31 * k) * d := by
    rw [hsum,Nat.add_mul]
  have hcharge : q * d + l + t ≤ (30 + 31 * k) * d := by
    rw [Nat.add_assoc,hloss,← Nat.add_mul]
    apply Nat.mul_le_mul_right
    exact (Nat.add_le_add_right hq _).trans_eq (by rw [Nat.add_assoc,← Nat.add_mul])
  have hlarge : (30 + 31 * k) * d < seed := by
    rw [hsplit] at hseed
    exact Nat.lt_of_add_lt_add_left (hseed.trans_le (Nat.add_le_add_right hhi _))
  exact hcharge.trans hlarge.le

end BurnsideX.Proof
