/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.TodaState

/-! # Toda generator value -/

@[expose] public section

open scoped ContDiff

namespace PathLaws.Polymer.OCY

/-- The differential relation defining the Toda generator value at state `x`. -/
def todaGeneratorValue (N : ℕ) (ψ f : TodaState N → ℝ)
    (x : TodaState N) (r : ℝ) : Prop :=
  ContDiff ℝ 1 ψ ∧ ContDiff ℝ 2 f ∧ 0 < ψ x ∧
    r = (1 / 2 : ℝ) * (∑ i : Fin (N + 1),
      fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single i 1)) +
      (∑ i : Fin (N + 1),
        (fderiv ℝ ψ x (Pi.single i 1) / ψ x) * fderiv ℝ f x (Pi.single i 1))

end PathLaws.Polymer.OCY

end
