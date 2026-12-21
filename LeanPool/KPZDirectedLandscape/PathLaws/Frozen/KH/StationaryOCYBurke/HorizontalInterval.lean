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

/-! # Horizontal interval -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

/-- The allowed horizontal time offsets at the given level on the down-right path. -/
def horizontalInterval {n : ℕ+} (x : DownRightPath n) (k : Fin (n.val + 1)) : Set ℝ≥0 :=
  if hk : 0 < k.val ∧ k.val < n.val then
    {s | s.val ≤ x.val ⟨k.val - 1, by omega⟩ - x.val ⟨k.val, hk.2⟩}
  else univ

end PathLaws.StationaryOCY

end
