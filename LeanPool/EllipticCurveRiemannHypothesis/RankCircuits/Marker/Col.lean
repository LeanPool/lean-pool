/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Igneous.Rack
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Grid.Index

/-! Canonical index data for Activation columns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous

open NSA

instance : HIdx Col := ⟨★(inferInstance), ★(inferInstance)⟩

end OAI.NumberTheory.RankCircuits.Igneous
