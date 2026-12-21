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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.DownRightPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.G
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Horizontal
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Model
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.OutputSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal

/-! # Path output -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

/-- Evaluate the stationary polymer output at the chosen coordinate of the down-right path. -/
noncomputable def pathOutput {β : PositiveReal} {n : ℕ+} (x : DownRightPath n) :
    (j : Fin (n.val + 1) ⊕ Fin n.val) → Model β n.val → OutputSpace x j
  | Sum.inl k => fun M => horizontal M x k
  | Sum.inr i => fun M => G M (x.val i) i

end PathLaws.StationaryOCY

end
