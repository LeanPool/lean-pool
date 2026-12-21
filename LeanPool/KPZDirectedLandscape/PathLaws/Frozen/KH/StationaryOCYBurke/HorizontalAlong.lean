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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.HorizontalInterval

/-! # Horizontal along -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

/-- Read the anchored horizontal increments of a family of real functions along the path. -/
noncomputable def horizontalAlong {n : ℕ+} (f : Fin (n.val + 1) → ℝ → ℝ)
    (x : DownRightPath n) (k : Fin (n.val + 1)) (s : horizontalInterval x k) : ℝ :=
  if k = 0 then
    f 0 (x.val ⟨0, n.pos⟩ + s.val.val) - f 0 (x.val ⟨0, n.pos⟩)
  else if ht : k.val = n.val then
    f k (x.val ⟨n.val - 1, by have hn := n.pos; omega⟩) -
      f k (x.val ⟨n.val - 1, by have hn := n.pos; omega⟩ - s.val.val)
  else
    f k (x.val ⟨k.val, by omega⟩ + s.val.val) - f k (x.val ⟨k.val, by omega⟩)

end PathLaws.StationaryOCY

end
