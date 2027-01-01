/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Region
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.ACT.Cert

/-! # Repetition cap and activation mass -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank Wind Apex

variable (e : Env) (S : Stock e.d)

/-- Sector problem after repeating slots with shared fuel, and recentering tag 0. -/
def activation (G : S.Table) {D : Type} [Finite D] (h : D → ℝ) :
    Problem (Axis e.d) where
  X := S.slot × D
  Y := S.Y
  Z := S.slot × D
  sx x := cellSector e ((S.place x.1).withH (h x.2))
  sy y := brickSector e (S.brick y)
  sz z := cellSector e ((S.place z.1).withH (h z.2))
  edge x y z := x.2 = z.2 ∧ G z.1 x.1 y ≠ 0

/-- The value `1 / e.s ^ 10`. -/
def Env.repeatCap : ℝ := 1 / e.s ^ 10

/-- The total mass of the cell sectors over pairs of a slot and an element of `D`, with vertical tag
set by `h`. -/
def activationMass {D : Type} (h : D → ℝ) : ℝ :=
  ∑ᶠ x : S.slot × D, (cellSector e ((S.place x.1).withH (h x.2))).mass

/-- Criterion for when `Geo.Active` will demand a gate's monicity. Requires
near-full ACT claims even on repetition, within a budget also tracking N. -/
structure Ready (tol : ℝ) (G : S.Table) : Prop where
  gate : Gate S G
  nonneg (z x y) : 0 ≤ G z x y
  activates {D : Type} [Finite D] (h : D → ℝ) (N : ℝ) :
    (∀ i, |h i| ≤ 1) → 1 ≤ N → Nat.card D * N ≤ e.repeatCap →
      ACT.Activates (activation e S G h) N
        ((1 - tol) * Real.log 2 * activationMass e S h)

end OAI.NumberTheory.EllipticRank.Housing
