/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Local.Flight
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.CFT.Seam
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Good

/-! # The local class field theory laws -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology

open scoped Classical in
instance donePost : Post where
  index := Local.index
  unit t _ _ _ h good := Local.units_norm t h (fun y => by
    simpa only [Spot.norm_p] using good.norm_zpow _ y.ne_zero)

end OAI.NumberTheory.RankCircuits.LT.CFT
