/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Wick.VertexKind
public import Mathlib.Data.Fintype.Basic

/-! # `VertexKindFintype` in Wick contractions -/

@[expose] public section

namespace QED.Wick

/-- (V₀′) The four vertex kinds form a finite type. -/
instance VertexKind.instFintype : Fintype VertexKind :=
  ⟨{.gauge, .gaugeCt, .fermionCt, .photonCt}, fun x => by cases x <;> simp⟩

end QED.Wick

end
