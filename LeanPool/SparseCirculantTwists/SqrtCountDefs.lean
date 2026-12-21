/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.ModePacking

/-! Coordinates used to compress the number of cyclic Fourier modes. -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower

variable {n : ℕ}

/-- The coordinates at distance at least σ before multiplication. -/
def support (s : Finset (ZMod n)) (σ : ℝ) (k : ZMod n) : Finset (ZMod n) :=
  s.filter fun a => σ ≤ rho (k * a)

/-- The coordinates missing the symmetric closed target arc, at the supplied mode. -/
def missed (s : Finset (ZMod n)) (τ : ℝ) (k : ZMod n) : Finset (ZMod n) :=
  s.filter fun a => 1 / 4 - τ < rho (k * a)

end Twist.RootGap
