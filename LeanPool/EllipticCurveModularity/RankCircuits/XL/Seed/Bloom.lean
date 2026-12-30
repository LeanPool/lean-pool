/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Might
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Cottage
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Octagon

import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Seedling
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Swoop
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Fern
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Treillage
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Outer.Done
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Raise

/-! # The octagon statement -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open scoped Classical in
/-- Starting the lifting machine. -/
instance octagon : Octagon := by
  have := swoop.2.2
  apply Frond.octagon_of
  intro r ad
  obtain ⟨w⟩ := Facet.fern r ad
  exact ⟨w,w.realizes⟩

end OAI.NumberTheory.RankCircuits.XL.Seed
