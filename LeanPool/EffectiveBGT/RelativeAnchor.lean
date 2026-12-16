/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.RelativeScales

/-! Simultaneous growth bounds around a common reference ball. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {u D n c k a b t m : ℕ}
variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}


open Classical in
/-- The scale and containment conditions for the starting point of the relative descent. -/
structure Anchor (S : Finset G) (u D b t : ℕ) : Prop where
  large : D ≤ b
  low : b * 2 ^ (u ^ 8) ≤ t
  high : t * (reach u D + 1) ≤ outer u D
  net : (S ^ (b + 500 * t + b)).card ≤ mesh u * (S ^ b).card
  base : (S ^ (1000 * t)).card ≤ growth u * (S ^ t).card
  localSize : (S ^ (t * D ^ (4 * u) + t)).card ≤ D ^ (u ^ 3) * (S ^ t).card
  cutoff : ∃ V : ℕ, D ^ u ≤ V ∧ V ≤ D ^ (u + 2) ∧
    (S ^ (t * (2 * V) + t * V)).card ≤ growth u * (S ^ (t * V)).card

namespace Frame
variable (h : Frame u D)
include h

open Classical in
theorem anchor_cap (le : t ≤ a * D) : t * D ^ (4 * u) + t ≤ a * D ^ (16 * u) := by
  have e : 1 ≤ D ^ (4 * u) := Nat.one_le_pow _ _ h.dp
  have up := h.up
  calc
    _ = t * (D ^ (4 * u) + 1) := by rw [mul_add, mul_one]
    _ ≤ a * D * (D ^ (4 * u) * D) :=
      Nat.mul_le_mul le ((show D ^ (4 * u) + 1 ≤ D ^ (4 * u) * 2 by omega).trans
        (Nat.mul_le_mul_left _ h.dt))
    _ = a * D ^ (4 * u + 1 + 1) := by rw [mul_assoc, ← pow_succ, ← pow_succ']
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.dp (by omega))

open Classical in
theorem cutoff_scale (s : Alphabet S)
    (bound : (S ^ (t * D ^ (4 * u) + t)).card ≤ D ^ (u ^ 3) * (S ^ t).card) :
    ∃ V : ℕ, D ^ u ≤ V ∧ V ≤ D ^ (u + 2) ∧
      (S ^ (t * (2 * V) + t * V)).card ≤ growth u * (S ^ (t * V)).card := by
  have up := h.up
  have large := h.dp
  have eq : D ^ u * 4 ^ (bits u) = D ^ (u + 2) := by
    have e : 4 ^ (bits u) = D ^ 2 := by rw [h.exp, show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul,
      mul_comm (bits u)]
    rw [e, ← pow_add]
  have bd : (S ^ (t * (D ^ u * 4 ^ (bits u)))).card ≤ (growth u) ^ (bits u) * (S ^ (t * D ^
      u)).card := by
    rw [eq]
    refine ((card_at s ((Nat.mul_le_mul_left t (Nat.pow_le_pow_right h.dp
      (by omega : u + 2 ≤ 4 * u))).trans (Nat.le_add_right _ _))).trans bound).trans ?_
    have e : (growth u) ^ (bits u) = D ^ (u ^ 4) := by
      rw [growth, h.exp, ← pow_mul, ← pow_mul, mul_comm (bits u)]
    rw [e]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right h.dp (Nat.pow_le_pow_right up (by decide)))
      (card_at s (Nat.le_mul_of_pos_right _ (pow_pos large _)))
  obtain ⟨V, l, v, z⟩ := dilate (fun j => (S ^ (t * j)).card) h.bits_pos (by decide : 0 < 4) bd
  refine ⟨V, l, (Nat.le_mul_of_pos_right _ (by decide : 0 < 4)).trans (v.trans_eq eq),?_⟩
  apply le_trans _ z
  apply card_at s
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

open Classical in
theorem anchor (s : Alphabet S) (vol : Relative S u (outer u D)) :
    ∃ b t : ℕ, Anchor S u D b t := by
  obtain ⟨a, ga, ha, va⟩ := h.first s vol
  obtain ⟨b, gb, hb, vb⟩ := h.early s va
  obtain ⟨t, gt, ht, vt⟩ := h.middle s vb
  have bt : b ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ (u ^ 8))).trans gt
  have lt : t ≤ a * D := (Nat.le_mul_of_pos_right _ (by decide : 0 < 1000)).trans
    (ht.trans hb)
  have size := ((card_at s (h.anchor_cap lt)).trans va).trans
    (Nat.mul_le_mul_left _ (card_at s (gb.trans bt)))
  refine ⟨b, t, ga.trans gb, gt,?_,?_, vt, size, h.cutoff_scale s size⟩
  · have le : t ≤ D ^ (100 * u ^ 9) :=
      lt.trans ((Nat.mul_le_mul_left _ (Nat.le_self_pow (by have := h.up; positivity) _)).trans ha)
    exact (Nat.mul_le_mul_right _ le).trans h.first_room
  exact (card_at s (by omega : b + 500 * t + b ≤ b * 2 ^ (u ^ 10))).trans vb

open Classical in
theorem narrow_room (lo : b * 2 ^ (u ^ 8) ≤ t) :
    ((growth u) ^ monitoringEndpointExponent + 1) * (8 * b * (growth u) ^ monitoringExponent) ≤ t
        := by
  have a := Nat.one_le_pow monitoringEndpointExponent (growth u) h.gp
  have p := h.big
  calc
    _ ≤ ((growth u) ^ monitoringEndpointExponent * 2) * (8 * b * (growth u) ^ monitoringExponent)
        := Nat.mul_le_mul_right _ (by omega)
    _ = b * (2 ^ 4 * (growth u) ^ (monitoringEndpointExponent + monitoringExponent)) := by
      rw [pow_add]
      ring
    _ ≤ b * 2 ^ (u ^ 8) := by
      apply Nat.mul_le_mul_left
      rw [growth, ← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [show monitoringEndpointExponent + monitoringExponent = 2401 from rfl]
      have e : 1 ≤ u ^ 4 := Nat.one_le_pow _ _ h.up
      exact (show 4 + u ^ 4 * 2401 ≤ u ^ 4 * 2405 by omega).trans
        ((Nat.mul_le_mul_left _ (by omega : 2405 ≤ u)).trans
          ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right h.up (by decide))))
    _ ≤ _ := lo

end Frame
end BGT.Gap
