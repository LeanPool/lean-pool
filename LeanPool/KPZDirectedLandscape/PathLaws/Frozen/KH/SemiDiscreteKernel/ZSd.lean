/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Environment
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.InverseTemperature
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.LevelInterval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.OrderedEndpoints
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.Simplex
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.SimplexWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.SemiDiscreteKernel.IntegrableOnSimplexWeight
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Z sd -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws.Polymer.SemiDiscrete

/-- The semi-discrete partition function over the jump simplex between the given endpoints. -/
noncomputable def zSd (B : Environment) (β : InverseTemperature) (mn : LevelInterval)
    (xy : OrderedEndpoints) :
    {z : ℝ //
      IntegrableOn
        (simplexWeight B β mn.val.1 (mn.val.2 - mn.val.1).toNat xy.val.1 xy.val.2)
        (simplex (mn.val.2 - mn.val.1).toNat xy.val.1 xy.val.2) volume ∧
      z = ∫ w in simplex (mn.val.2 - mn.val.1).toNat xy.val.1 xy.val.2,
        simplexWeight B β mn.val.1 (mn.val.2 - mn.val.1).toNat xy.val.1 xy.val.2 w} :=
  ⟨_, integrableOn_simplexWeight B β _ _ _ _, rfl⟩

end PathLaws.Polymer.SemiDiscrete

end
