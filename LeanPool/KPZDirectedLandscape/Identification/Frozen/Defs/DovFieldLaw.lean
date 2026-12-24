/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldLaw
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovToField

/-! A-K4 frozen definition (D-K4). -/

public section

open MeasureTheory

namespace KPZIdentification

open KPZDirectedLandscape PathLaws.DL.Draft

/-- The Dauvergne–Ortmann–Virág law carried to the field space. -/
@[expose] noncomputable def dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) :
    FieldLaw :=
  P.map dovToField

end KPZIdentification

end
