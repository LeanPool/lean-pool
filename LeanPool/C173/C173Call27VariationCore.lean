/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Init.Grind

/-! Algebra for harmonic variation of constants and signed cell integration by parts. -/

@[expose] public section

namespace C173.Call27

variable {R : Type} [Lean.Grind.CommRing R]

/-- Ordered prefix sum, with the empty interval represented by order zero. -/
def cellAccum (v : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => cellAccum v n + v n

/-- The integrating-factor product rule cancels the unforced shifted term
and leaves a negative sign on the continuous additive forcing. -/
theorem integrating_factor_cancel (rate kernel shifted force : R) :
    rate * kernel * shifted + kernel * (-(rate * (shifted + force))) =
      -(rate * kernel * force) := by
  grind

/-- Exact signed integration by parts with the actual terminal kernel
value and a correction on every cell, including the final one. -/
theorem signed_weighted_cells (k b jump : Nat → R)
    (hj : ∀ j, jump j = k (j+1) - k j) (n : Nat) :
    cellAccum (fun j ↦ k j * (b (j+1) - b j)) n =
      k n * b n - k 0 * b 0 - cellAccum (fun j ↦ jump j * b (j+1)) n := by
  induction n with
  | zero => simp only [cellAccum]; grind
  | succ n ih =>
    simp only [cellAccum, hj n]
    rw [ih]
    grind

/-- Returning from the shifted state to the actual signal retains the
initial forcing endpoint, with no premise that this endpoint vanishes. -/
theorem shift_back (e init initialForce terminalForce shifted integral : R)
    (h : shifted = e * (init - initialForce) - integral) :
    shifted + terminalForce = e * init + terminalForce - e * initialForce - integral := by
  rw [h]
  grind

end C173.Call27
