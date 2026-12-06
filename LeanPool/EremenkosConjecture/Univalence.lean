/-
Copyright (c) 2026 Lasse Rempe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lasse Rempe
-/
module

public import LeanPool.EremenkosConjecture.FunctionTheory.Conformal.UnivalenceStability

/-! Compatibility names for the classical estimates now in FunctionTheory. -/

@[expose] public section

namespace EremenkosConjecture

export FunctionTheory (
  injOn_of_close_to_id
  mapsTo_of_close_to_id
  exists_injective_approximation_tolerance
  exists_derivative_approximation_tolerance
  approximation_of_univalent_on_compact
)

end EremenkosConjecture
