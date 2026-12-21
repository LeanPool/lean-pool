/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.Field

/-! Landscape campaign frozen definition (D-K2). -/

@[expose] public section

open MeasureTheory Set

namespace KPZDirectedLandscape

/-- The spatial profile at fixed start and times (landscape.tex lines 136–139 and 176–179). -/
def fieldRow (s t : ℝ) (hst : s < t) (x : ℝ) (K : Field) : C(ℝ, ℝ) :=
  K.comp ⟨fun y => ⟨(x, s, y, t), hst⟩, by fun_prop⟩

end KPZDirectedLandscape

end
