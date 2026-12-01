/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Convert
public import Lean.Elab.Tactic.Omega

/-! # Removing whole-circle cycles from actual boundary lifts -/

@[expose] public section

namespace ART

/-- The sum of two positioned start lifts depends only on the two
boundary differences modulo twice the circle length. -/
theorem boundary_lift_sum_modEq (d cycles Iu Iv U V removed cap : ℕ)
    (hu : Iu + U = cycles * d + V)
    (hv : Iv + removed = cycles * d + cap) :
    Nat.ModEq (2 * d) (Iu + Iv + (U + removed)) (V + cap) := by
  have hsum : Iu + Iv + (U + removed) = (2 * d) * cycles + (V + cap) := by
    nlinarith [hu, hv]
  change (Iu + Iv + (U + removed)) % (2 * d) = (V + cap) % (2 * d)
  rw [hsum, Nat.add_mod]
  simp only [Nat.mul_mod_right, zero_add, Nat.mod_mod]

/-- Directly oriented boundary cuts transport the sum of the two lifts. -/
theorem boundary_lift_direct_congruence (d oldLift newLift oldIn oldOut newIn newOut origin : ℕ)
    (hold : Nat.ModEq d (oldLift + oldIn) oldOut)
    (hnew : Nat.ModEq d (newLift + newIn) newOut)
    (hcuts : Nat.ModEq d (newOut + oldIn + 2 * origin) (oldOut + newIn)) :
    Nat.ModEq d (newLift + 2 * origin) oldLift := by
  have h := ((hnew.add_right (oldIn + 2 * origin)).trans (by
    simpa only [Nat.add_assoc] using hcuts)).trans (hold.symm.add_right newIn)
  have h' : Nat.ModEq d ((newLift + 2 * origin) + (oldIn + newIn))
      (oldLift + (oldIn + newIn)) := by
    convert h using 1 <;> omega
  exact Nat.ModEq.add_right_cancel' (oldIn + newIn) h'

/-- Reversing the oriented circle adds the two lift sums. -/
theorem boundary_lift_complement_congruence (d oldLift newLift oldIn oldOut newIn newOut origin : ℕ)
    (hold : Nat.ModEq d (oldLift + oldIn) oldOut)
    (hnew : Nat.ModEq d (newLift + newIn) newOut)
    (hcuts : Nat.ModEq d (newOut + oldOut) (2 * origin + newIn + oldIn)) :
    Nat.ModEq d (newLift + oldLift) (2 * origin) := by
  have h := (hnew.add hold).trans hcuts
  have h' : Nat.ModEq d ((newLift + oldLift) + (newIn + oldIn))
      (2 * origin + (newIn + oldIn)) := by
    convert h using 1 <;> omega
  exact Nat.ModEq.add_right_cancel' (newIn + oldIn) h'

end ART
