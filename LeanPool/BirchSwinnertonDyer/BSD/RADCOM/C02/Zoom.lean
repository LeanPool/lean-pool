/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Rhythm
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.G.Scaled

/-! # Zoom constructions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

variable {F : Frame} [Copies F] {S : Signals F}

/-- Change units: divide distances and times by a (positive) factor. -/
abbrev Room.zoom (r : Room S) (t : ℝ) : Room S where
  W := r.W.scaled t⁻¹
  play x u := rescale t⁻¹ (r.play x (t * u))

/-- Rooms in final units. -/
abbrev Rhythm.zoom {P : Type} {ν : P → ℝ} (R : Rhythm ν)
    (r : R.Beat → Room S) (a : R.Beat) : Room S :=
  (r a).zoom (R.rate a.i)

end OAI.NumberTheory.BSD.RADCOM.C02
