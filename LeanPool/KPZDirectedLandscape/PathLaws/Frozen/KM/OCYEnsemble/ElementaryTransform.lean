/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.PositiveTime
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths

/-! # Elementary transform -/

@[expose] public section

open MeasureTheory

namespace PathLaws.Polymer.OCY

/-- The relation stating that `ξ` results from one elementary transform of `η` at row `i`. -/
def elementaryTransform (N : ℕ) (i : Fin N)
    (η ξ : EnsemblePaths N) : Prop :=
  ∀ t : PositiveTime,
    IntegrableOn (fun s : PositiveTime => Real.exp (η i.succ s - η i.castSucc s))
      (Set.Iic t) (volume.comap (Subtype.val : PositiveTime → ℝ)) ∧
    0 < (∫ s in Set.Iic t, Real.exp (η i.succ s - η i.castSucc s)
      ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) ∧
    ∀ j : Fin (N + 1),
      ξ j t = η j t +
        Real.log (∫ s in Set.Iic t, Real.exp (η i.succ s - η i.castSucc s)
          ∂(volume.comap (Subtype.val : PositiveTime → ℝ))) *
        ((Pi.single i.castSucc 1 : Fin (N + 1) → ℝ) j -
          (Pi.single i.succ 1 : Fin (N + 1) → ℝ) j)

end PathLaws.Polymer.OCY

end
