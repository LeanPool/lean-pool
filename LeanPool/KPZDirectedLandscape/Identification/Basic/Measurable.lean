/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovToField
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The coordinate change of A-K4 is Borel measurable, so `dovFieldLaw` is a genuine pushforward. -/

public section

namespace KPZIdentification

theorem measurable_dovToField : Measurable dovToField :=
  dovToField.continuous.measurable

end KPZIdentification

end
