/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
-- FROZEN_ANCHOR_PREFIX_BEGIN

import LeanPool.KPZDirectedLandscape.Identification.Provider.IsDLLawIffEqDovFieldLaw
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.IsDLLaw
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

/-! A-K4 frozen theorem (D-K4). -/

public section

open MeasureTheory

namespace KPZIdentification

open KPZDirectedLandscape PathLaws.DL.Draft

/-- **A-K4.** A law on fields satisfies `IsDLLaw` exactly when it is the directed landscape of
Dauvergne–Ortmann–Virág, carried to the field space. -/
theorem isDLLaw_iff_eq_dovFieldLaw (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (hP : IsDirectedLandscapeLaw P) (μ : FieldLaw) : IsDLLaw μ ↔ μ = dovFieldLaw P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact KPZIdentification.Provider.isDLLaw_iff_eq_dovFieldLaw P hP μ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZIdentification

end
-- FROZEN_ANCHOR_SUFFIX_END
