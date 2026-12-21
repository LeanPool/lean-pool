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

/-- The spatial profile at fixed destination and times (landscape.tex lines 176–179, 225–229). -/
def fieldColumn (s t : ℝ) (hst : s < t) (y : ℝ) (K : Field) : C(ℝ, ℝ) :=
  K.comp ⟨fun x => ⟨(x, s, y, t), hst⟩, by fun_prop⟩

end KPZDirectedLandscape

end
