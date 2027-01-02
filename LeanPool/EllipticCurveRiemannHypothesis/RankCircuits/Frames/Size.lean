/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity

/-! # Numerical sizes for frame ensembles -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Frames

/-- The radius `(8 * d^4)^⌈log₂ d⌉ * (2048 * (2 * d + 6))` for dimension `d`. -/
def radius (d : ℕ) : ℕ := ((8*d^4)^Nat.clog 2 d) * (2048 * (2*d+6))

theorem radius_pos {d} (hd : 0 < d) : 0 < radius d := by unfold radius; positivity

/-- The number of bins `2 * radius d * 256^d + 1`. -/
def bins (d : ℕ) : ℕ := 2 * radius d * 256 ^ d + 1

/-- The ensemble length `(bins d ^ (d * d)) ^ 2 * 256^d`. -/
def length (d : ℕ) : ℕ :=
  (bins d ^ (d*d)) ^ 2 * 256 ^ d

theorem length_pos (d : ℕ) : 0 < length d := by unfold length bins; positivity

end OAI.NumberTheory.RankCircuits.Frames
