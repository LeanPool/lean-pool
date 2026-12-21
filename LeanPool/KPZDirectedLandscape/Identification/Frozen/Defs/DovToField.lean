/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.Field
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.R4upToDOV
public import Mathlib.Topology.CompactOpen

/-! A-K4 frozen definition (D-K4). -/

public section

open MeasureTheory

namespace KPZIdentification

open KPZDirectedLandscape PathLaws.DL.Draft

/-- A Dauvergne–Ortmann–Virág landscape read as a field on `R4up`. -/
@[expose] def dovToField : C(C(DirectedLandscapeDomain, ℝ), Field) :=
  ContinuousMap.compRightContinuousMap ℝ r4upToDOV

end KPZIdentification

end
