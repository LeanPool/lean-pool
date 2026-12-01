/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Semicanonical.WinnerProfileFrameWords
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith

/-! # Nonnegative circle origins realizing balanced physical boundary cuts -/

@[expose] public section

namespace ART

/-- An actual aligned circle and balanced cut differences determine a
nonnegative direct origin, with the doubled boundary congruence retained. -/
theorem exists_direct_boundary_phase_origin {α : Type*}
    (W V : List α) (hpos : 0 < W.length)
    (p q oldIn oldOut newIn newOut : ℕ)
    (hphase : V.rotate q = W.rotate p)
    (hbalance : newOut + oldIn + 2 * p = oldOut + newIn + 2 * q) :
    ∃ origin : ℕ, V = W.rotate origin ∧
      Nat.ModEq (2 * W.length) (newOut + oldIn + 2 * origin) (oldOut + newIn) := by
  let cycles := q + 1
  have hlarge : q ≤ W.length * cycles := by
    have h := Nat.mul_le_mul_right cycles (show 1 ≤ W.length by omega)
    simp only [one_mul] at h
    dsimp only [cycles] at h ⊢
    omega
  let origin := W.length * cycles + p - q
  have hcut : origin + q = W.length * cycles + p := by
    dsimp only [origin]
    omega
  have hword := profile_period_eq_rotate_of_cut W V p q origin cycles hphase hcut
  refine ⟨origin, hword, ?_⟩
  have heq : newOut + oldIn + 2 * origin =
      (2 * W.length) * cycles + (oldOut + newIn) := by
    nlinarith only [hcut, hbalance]
  change (newOut + oldIn + 2 * origin) % (2 * W.length) =
    (oldOut + newIn) % (2 * W.length)
  rw [heq, Nat.add_mod]
  simp only [Nat.mul_mod_right, zero_add, Nat.mod_mod]

/-- Reversing the actual circle adds its two boundary sums. Padding the
origin by whole circles keeps it nonnegative without losing winding parity. -/
theorem exists_complemented_boundary_phase_origin {α : Type*}
    (W V : List (α × Bool)) (hpos : 0 < W.length)
    (p q oldIn oldOut newIn newOut : ℕ)
    (hphase : V.rotate q = (FreeGroup.invRev W).rotate p)
    (hbalance : newOut + oldOut + 2 * p = 2 * q + newIn + oldIn) :
    ∃ origin : ℕ, V = FreeGroup.invRev (W.rotate origin) ∧
      Nat.ModEq (2 * W.length) (newOut + oldOut) (2 * origin + newIn + oldIn) := by
  let cycles := p + 1
  have hlarge : p ≤ W.length * cycles := by
    have h := Nat.mul_le_mul_right cycles (show 1 ≤ W.length by omega)
    simp only [one_mul] at h
    dsimp only [cycles] at h ⊢
    omega
  let origin := W.length * cycles + q - p
  have hcut : origin + p = W.length * cycles + q := by
    dsimp only [origin]
    omega
  have hword := profile_period_eq_inverse_rotate_of_cut W V p q origin cycles hphase hcut
  refine ⟨origin, hword, ?_⟩
  have heq : 2 * origin + newIn + oldIn =
      (2 * W.length) * cycles + (newOut + oldOut) := by
    nlinarith only [hcut, hbalance]
  change (newOut + oldOut) % (2 * W.length) =
    (2 * origin + newIn + oldIn) % (2 * W.length)
  symm
  rw [heq, Nat.add_mod]
  simp only [Nat.mul_mod_right, zero_add, Nat.mod_mod]

end ART
