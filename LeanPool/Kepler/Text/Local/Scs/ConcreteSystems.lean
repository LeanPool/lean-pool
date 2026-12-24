/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Text.Local.Scs.Defs
public import LeanPool.Kepler.Geom.Aff
public import LeanPool.Kepler.Geom.Coplanar
public import LeanPool.Kepler.Geom.LuneVolume
public import LeanPool.Kepler.Text.Fan.Fan
public import LeanPool.Kepler.Text.Packing.PackDefs.Defs
public import LeanPool.Kepler.Text.Packing.LeafCell.WedgeSplit
public import LeanPool.Kepler.Text.Trig.SphereKit
public import LeanPool.Kepler.Statement
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# SCS Conclusions — Retained `derivedForm` Definition

Retains `derivedForm` consumed by `Kepler.Text.Local.PentHexDirect.TrigHelpers`.
-/

@[expose] public section

namespace Kepler.Text

/-- HOL `derived_form t f f' x s` (Calc_derivative kit): the side-condition
`t` carried as antecedent; `f'` is the slope value at `x` (DRNDRDV passes a
number; cf. `derivedFormP22`, PackingAuto22:137, for the function-valued
rendering). -/
def derivedForm (T : Prop) (f : ℝ → ℝ) (f' x : ℝ) (s : Set ℝ) : Prop :=
  T → HasDerivWithinAt f f' s x

end Kepler.Text
