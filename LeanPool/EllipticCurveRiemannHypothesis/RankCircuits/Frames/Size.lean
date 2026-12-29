/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Frames

def radius (d : ℕ) : ℕ := ((8*d^4)^Nat.clog 2 d) * (2048 * (2*d+6))

theorem radius_pos {d} (hd : 0 < d) : 0 < radius d := by unfold radius; positivity

def bins (d : ℕ) : ℕ := 2 * radius d * 256 ^ d + 1

def length (d : ℕ) : ℕ :=
  (bins d ^ (d*d)) ^ 2 * 256 ^ d

theorem length_pos (d : ℕ) : 0 < length d := by unfold length bins; positivity

end OAI.NumberTheory.RankCircuits.Frames
