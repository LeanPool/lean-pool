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

/-! # Is standard brownian on -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.StationaryOCY

/-- A standard Brownian law read at the times in `I`, including the origin. -/
def isStandardBrownianOn {Ω : Type*} [MeasurableSpace Ω] (I : Set ℝ≥0)
    (X : I → Ω → ℝ) (P : Measure Ω) : Prop :=
  0 ∈ I ∧ (∀ t, HasLaw (X t) (gaussianReal 0 t.val) P) ∧
    (∀ (m : ℕ) (t : Fin (m + 1) → I), StrictMono (fun j => (t j).val) →
      iIndepFun (fun j : Fin m => fun ω => X (t j.succ) ω - X (t j.castSucc) ω) P ∧
        ∀ j : Fin m, HasLaw (fun ω => X (t j.succ) ω - X (t j.castSucc) ω)
          (gaussianReal 0 ((t j.succ).val - (t j.castSucc).val)) P) ∧
    ∀ᵐ ω ∂P, Continuous (fun t => X t ω)

end PathLaws.StationaryOCY

end
