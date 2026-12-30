/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Process.Filtration

/-! # Finite horizon filtration -/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped NNReal ENNReal

/-- Restrict a filtration to times at or before the horizon `T`. -/
def finiteHorizonFiltration
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    Filtration (Set.Iic T) mΩ where
  seq := fun u => ℱ u.val
  mono' := fun _ _ h => ℱ.mono h
  le' := fun u => ℱ.le u.val

end PathLaws

end
