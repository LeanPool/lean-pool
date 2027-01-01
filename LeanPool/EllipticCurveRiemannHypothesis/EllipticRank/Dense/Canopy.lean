/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Dense.Grid

/-! # Logarithmic unit and power-of-two base -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX

/-- The floor of `n / log 2`. -/
@[internal] def logUnit (n : ℕˢ) : ℕˢ := ★(⌊n / Real.log 2⌋₊)

/-- The power `2 ^ logUnit n`. -/
@[internal] def base (n : ℕˢ) : ℕˢ := 2 ^ logUnit n

/-- The strut for `d`. Used with powers of base. -/
def GridMotor.slide {z : Chassis} (g : GridMotor z) (d : ℕˢ) :
    z.sigX.Arr z.w z.w :=
  g.strut (d • 1)

/-- Canopy conditions. -/
structure Canopy {z : Sheets true} (g : GridAction z) (W : ℕˢ) : Prop where
  large : 1 ≺ₐ[z.d.v] (W : ℝˢ)
  mod : z.G.Mod W
  zero : g.slide (base z.n ^ W) = 0
  last : (z.v 1).ker (g.slide (base z.n ^ (W-1))) = ⊥
  cap (X : z.C.Zone z.w) : X.dim ≤ z.G.res W * z.unit

end OAI.NumberTheory.RankCircuits.Square
