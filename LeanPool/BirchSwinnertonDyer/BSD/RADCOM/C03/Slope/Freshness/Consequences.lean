/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Strong.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Freshness
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.FreshProof

/-! # Consequences of `Freshness` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

/-- Over dense categories with infinitely many places, slope preservation
suffices for a strong map. -/
abbrev Map.asStrong {W V : Coh}
    [W.Strict] [W.Metric] [W.Dense] [V.Strict] [V.Metric] (F : W.Map V)
    (h : W.InfPlaces)
    (hs : ∀ ⦃A⦄, W.Bundle A → V.slope (F.c.ob A) = W.slope A) : W.Strong V where
  toMap := F
  P_fin := Freshness.P_fin F h hs

end OAI.NumberTheory.BSD.RADCOM.Coh
