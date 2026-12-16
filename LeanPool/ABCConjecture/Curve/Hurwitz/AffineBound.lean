/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Curve.Hurwitz.Filtration
import LeanPool.ABCConjecture.Curve.Hurwitz.DiscriminantDegree
import LeanPool.ABCConjecture.Curve.Hurwitz.LocalBound

/-!
# Affine Hurwitz bound
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz

public theorem affine_hurwitz_bound : AffineHurwitzBound :=
  hurwitz_of_fiberDefects Local.fiber_defect_bound

end OAI.NumberTheory.ABC.Curve.Hurwitz
