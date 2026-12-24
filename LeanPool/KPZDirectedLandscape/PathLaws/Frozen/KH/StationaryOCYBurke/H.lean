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
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.Jump
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.JumpTimes

/-! # H -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

/-- The energy of the path specified by the level and its ordered jump times. -/
noncomputable def H {n : ℕ} (B : Environment n) (x : ℝ) (k : Fin (n + 1))
    (γ : JumpTimes (n - k.val)) : ℝ :=
  B (Fin.last n) (x + jump γ (Fin.last (n - k.val))) +
    ∑ j : Fin (n - k.val),
      (B ⟨k.val + j.val, by omega⟩ (x + jump γ j.succ) -
        B ⟨k.val + j.val, by omega⟩ (x + jump γ j.castSucc))

end PathLaws.StationaryOCY

end
