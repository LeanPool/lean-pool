/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Direct.Mix
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical

/-! # Widths -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Blocks

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

/-- Unnormalized charge width. -/
def width (x : F L) (s : ι → ℝ) : ℝ :=
  -pair x (b.flag s) - pair x (b.flag (-s))

end OAI.NumberTheory.ShaFiniteness.Blocks
