/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.R4up
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.DirectedLandscapeDomain
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

/-! A-K4 frozen definition (D-K4). -/

public section

open MeasureTheory

namespace KPZIdentification

open KPZDirectedLandscape PathLaws.DL.Draft

/-- The coordinate change from the field space's `(x, s, y, t)` (start `x` at time `s`, end `y`
at time `t`) to the Dauvergne–Ortmann–Virág domain's `![x, y, s, t]`. -/
@[expose] def r4upToDOV : C(R4up, DirectedLandscapeDomain) where
  toFun p := ⟨![p.val.1, p.val.2.2.1, p.val.2.1, p.val.2.2.2], by simpa using p.property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      fun_prop
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      fun_prop

end KPZIdentification

end
