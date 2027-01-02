/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Probe.Shelter
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.EC.ChipLift

/-! # Torches shelter the standard value of ell -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square HX Pas Assembly

theorem shelters_ell {z : Archive} (T : Torch z) : Shelters T (std z.E.ell) := by
  intro d i
  have h := T.y_good
  standardize with h
  constructor
  · exact Keys.tensorLift_chip_gauge _ _ h (d i)
  · exact fun σ v => Keys.chip_norm _ _ _ v

end OAI.NumberTheory.RankCircuits.Prism
