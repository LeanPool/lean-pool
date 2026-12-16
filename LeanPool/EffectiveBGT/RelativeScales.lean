/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeFrame

/-! Locating the volume intervals for the initial net, the shift
estimate, and a Lipschitz trial vector. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {u D n c k a b t m : ℕ}


open Classical in
theorem dilate (f : ℕ → ℕ) (np : 0 < n) (cp : 0 < c)
    (last : f (a * c ^ n) ≤ k ^ n * f a) :
    ∃ b, a ≤ b ∧ b * c ≤ a * c ^ n ∧ f (b * c) ≤ k * f b := by
  obtain ⟨i, hi, h⟩ := ratio_from (fun i => f (a * c ^ i)) np (by simpa using last)
  refine ⟨a * c ^ i, Nat.le_mul_of_pos_right _ (pow_pos cp _),?_,?_⟩
  · rw [mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right cp hi)
  rwa [mul_assoc, ← pow_succ]

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}

open Classical in
theorem card_at (s : Alphabet S) (le : a ≤ b) : (S ^ a).card ≤ (S ^ b).card :=
  card_le_card (pow_subset_pow_right s.unit le)

open Classical in
theorem ball_dilate (s : Alphabet S) (np : 0 < n) (cp : 0 < c)
    (lo : b ≤ a) (hi : a * c ^ n ≤ m)
    (last : (S ^ m).card ≤ k ^ n * (S ^ b).card) :
    ∃ t, a ≤ t ∧ t * c ≤ m ∧ (S ^ (t * c)).card ≤ k * (S ^ t).card := by
  have bd := (card_at s hi).trans (last.trans (Nat.mul_le_mul_left _ (card_at s lo)))
  obtain ⟨t, t1, t2, t3⟩ := dilate (fun i => (S ^ i).card) np cp bd
  exact ⟨t, t1, t2.trans hi, t3⟩

namespace Frame
variable (h : Frame u D)
include h

open Classical in
theorem first_cap : D * (D ^ (16 * u)) ^ (u ^ 8) ≤ D ^ (100 * u ^ 9) := by
  rw [← pow_mul, ← pow_succ', mul_assoc, ← pow_succ']
  apply Nat.pow_le_pow_right h.dp
  have a : 1 ≤ u ^ 9 := Nat.one_le_pow _ _ h.up
  change 16 * u ^ 9 + 1 ≤ 100 * u ^ 9
  omega

open Classical in
theorem first_room : D ^ (100 * u ^ 9) * (D ^ (u ^ 9) + 1) ≤ outer u D := by
  have big := h.big
  have le : D ^ (u ^ 9) + 1 ≤ D ^ (u ^ 9 + 1) := by
    have a := Nat.one_le_pow (u ^ 9) D h.dp
    rw [pow_succ]
    exact (show D ^ (u ^ 9) + 1 ≤ D ^ (u ^ 9) * 2 by omega).trans (Nat.mul_le_mul_left _ h.dt)
  refine (Nat.mul_le_mul_left _ le).trans ?_
  rw [← pow_add, outer, pow_succ' u 9]
  apply Nat.pow_le_pow_right h.dp
  have z := Nat.one_le_pow 9 u h.up
  exact (show 100 * u ^ 9 + (u ^ 9 + 1) ≤ 102 * u ^ 9 by omega).trans (Nat.mul_le_mul_right _ (by
      omega))

open Classical in
theorem first (s : Alphabet S)
    (vol : Relative S u (outer u D)) :
    ∃ a : ℕ, D ≤ a ∧ a * D ^ (16 * u) ≤ D ^ (100 * u ^ 9) ∧
      (S ^ (a * D ^ (16 * u))).card ≤ D ^ (u ^ 3) * (S ^ a).card := by
  have p := h.dp
  have r : D ^ (100 * u ^ 9) ≤ outer u D :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos (D ^ (u ^ 9)))).trans h.first_room
  have bd : (S ^ (D * (D ^ (16 * u)) ^ (u ^ 8))).card ≤ (D ^ (u ^ 3)) ^ (u ^ 8) * (S ^ D).card := by
    have x := card_at s ((h.first_cap.trans r).trans (Nat.le_self_pow (by decide :
        growthVolumeExponent ≠ 0) _))
    apply (x.trans vol).trans
    rw [Frame.outer_volume, ← pow_mul, ← pow_add]
    apply Nat.mul_le_mul_left
    simpa using card_at s (show 1 ≤ D from h.dp)
  obtain ⟨a, h1, h2, h3⟩ := dilate (fun j => (S ^ j).card)
    (pow_pos h.up 8) (pow_pos h.dp (16 * u)) bd
  exact ⟨a, h1, h2.trans h.first_cap, h3⟩

private def frameSamplingExponent : ℕ := frameBitExponent - 10

open Classical in
theorem early (s : Alphabet S) (vol : (S ^ (a * D ^ (16 * u))).card ≤ D ^ (u ^ 3) * (S ^ a).card) :
    ∃ b, a ≤ b ∧ b * 2 ^ (u ^ 10) ≤ a * D ∧
      (S ^ (b * 2 ^ (u ^ 10))).card ≤ mesh u * (S ^ b).card := by
  have e : (2 ^ (u ^ 10)) ^ (u ^ frameSamplingExponent) = D := by
    rw [← pow_mul, ← pow_add, h.exp, bits]
    rfl
  have z : (mesh u) ^ (u ^ frameSamplingExponent) = D ^ (u ^ 3) := by
    rw [mesh, h.exp, bits, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    rfl
  apply ball_dilate s (pow_pos h.up frameSamplingExponent) (by positivity) le_rfl (by rw [e])
  rw [z]
  exact (card_at s (Nat.mul_le_mul_left _
    (Nat.le_self_pow (by have := h.up; positivity) _))).trans vol

open Classical in
theorem mid_cap (b : ℕ) :
    b * 2 ^ (u ^ 8) * 1000 ^ (u ^ 9) ≤ b * 2 ^ (u ^ 10) := by
  have a := h.u_pow (by decide : 0 < 8)
  have p := Nat.pow_le_pow_right h.up (by decide : 8 ≤ 9)
  have b1 := h.big
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 1000 ≤ 2 ^ 10) (u ^ 9))).trans ?_
  rw [← pow_mul, ← pow_add, pow_succ' u 9]
  exact Nat.pow_le_pow_right (by decide) ((show u ^ 8 + 10 * u ^ 9 ≤ 11 * u ^ 9 by omega).trans
    (Nat.mul_le_mul_right _ (by omega)))

open Classical in
theorem middle (s : Alphabet S) (vol : (S ^ (b * 2 ^ (u ^ 10))).card ≤ mesh u * (S ^ b).card) :
    ∃ t, b * 2 ^ (u ^ 8) ≤ t ∧ t * 1000 ≤ b * 2 ^ (u ^ 10) ∧
      (S ^ (1000 * t)).card ≤ growth u * (S ^ t).card := by
  have z : mesh u = (growth u) ^ (u ^ 9) := by rw [mesh, growth, ← pow_mul, ← pow_add]
  rw [z] at vol
  obtain ⟨t, lo, hi, bd⟩ := ball_dilate s (pow_pos h.up 9) (by decide : 0 < 1000)
    (Nat.le_mul_of_pos_right b (by positivity : 0 < 2 ^ (u ^ 8))) (h.mid_cap b) vol
  exact ⟨t, lo, hi, by rwa [mul_comm 1000]⟩

end Frame
end BGT.Gap
