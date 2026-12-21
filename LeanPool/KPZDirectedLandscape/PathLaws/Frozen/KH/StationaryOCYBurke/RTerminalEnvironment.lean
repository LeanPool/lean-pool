/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Environment

/-! # R terminal environment -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY.R

/-- Multiply the terminal row by `α` and retain the remaining rows. -/
noncomputable def terminalEnvironment {n : ℕ} (α : ℝ) (B : Environment n) : Environment n :=
  fun i => if i = Fin.last n then α • B i else B i

end PathLaws.StationaryOCY.R

end
