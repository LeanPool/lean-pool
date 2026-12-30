/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Simplex weight -/

@[expose] public section

open Set

namespace PathLaws.Polymer.SemiDiscrete

/-- The exponential of the inverse temperature times the energy of the specified jump times. -/
noncomputable def simplexWeight (B : Environment) (β : InverseTemperature) (m : ℤ)
    (d : ℕ) (x y : ℝ) (w : Fin d → ℝ) : ℝ :=
  Real.exp (β.val * ∑ i : Fin (d + 1),
    (B (m + (i.val : ℤ)) ((Fin.snoc w y : Fin (d + 1) → ℝ) i) -
      B (m + (i.val : ℤ)) ((Fin.cons x w : Fin (d + 1) → ℝ) i)))

end PathLaws.Polymer.SemiDiscrete

end
