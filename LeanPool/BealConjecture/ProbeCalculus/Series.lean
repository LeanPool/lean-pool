/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.Asymptotic
public import LeanPool.BealConjecture.Cone.Environment
public import LeanPool.BealConjecture.Cone.PriceModel

/-! # Series in the Probe Calculus development -/

public section
noncomputable section


namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι}

/-- An ultralimit laboratory for the reading calculus. -/
structure Series (u : Ultrafilter ι) where
  /-- The local model of `Series`, of type `ι → PriceModel`. -/
  lab : ι → PriceModel

end OAI.NumberTheory.Beal.ProbeCalculus
