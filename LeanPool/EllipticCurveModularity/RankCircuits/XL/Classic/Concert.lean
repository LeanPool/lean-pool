/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Stages
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Match

/-! The strong upgrade signature. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

/-- The assumption that every pervasive, weakly modular `Atlas` is strongly modular. -/
class Concert : Prop where
  upgrade {A : Atlas} : A.Pervasive → A.WeakMod → A.Strong

end OAI.NumberTheory.RankCircuits.XL.Classic
