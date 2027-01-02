/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Boot
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rich.Wealth

/-! # Solvency conditions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA

/-- Input for final station compactness & optimizer arguments. -/
structure Chassis.Solvent (z : Chassis) : Prop where
  stock : z.C.FullStock
  warm : z.H.Wealth
  height {I : NSA.Obj.{3}} {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} :
    Petit A → Richly U → Penalty (fun i => z.height (U i))
  red₂ {I : NSA.Obj.{3}} {A : I → z.sigX.Wire} {U : ∀ i, z.C.Zone (A i)} {p : I → HPrime} :
    Petit A → Richly U → Petit p → Richly (fun i => z.red₂ (p i) (U i))

end OAI.NumberTheory.RankCircuits.Square
