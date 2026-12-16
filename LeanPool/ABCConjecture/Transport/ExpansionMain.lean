/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Transport.ExpansionSpec
import LeanPool.ABCConjecture.Transport.ExpansionPath
import LeanPool.ABCConjecture.Transport.BoxMain
import LeanPool.ABCConjecture.Transport.HermiteMain

/-!
# Box expansion (end of §7)
-/

namespace OAI.NumberTheory.ABC.Transport.Expansion

public theorem proved : Spec :=
  of_geometry_hermite boxTheorems Hermite.established

end OAI.NumberTheory.ABC.Transport.Expansion
