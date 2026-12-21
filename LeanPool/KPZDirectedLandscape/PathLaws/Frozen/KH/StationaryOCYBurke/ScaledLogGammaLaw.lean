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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal

/-! # Scaled log gamma law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

/-- The law obtained from the specified gamma variable by taking its scaled logarithm. -/
noncomputable def scaledLogGammaLaw (β : PositiveReal) : Measure ℝ :=
  ((gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹).comap (Subtype.val : PositiveReal → ℝ)).map
    (fun g => β.val⁻¹ * Real.log g.val)

end PathLaws.StationaryOCY

end
