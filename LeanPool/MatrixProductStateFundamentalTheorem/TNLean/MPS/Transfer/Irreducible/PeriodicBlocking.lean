/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Algebra.Hermitian.CornerCompression

/-!
# Periodic-sector blocking constructions

This module defines the concrete orbit-sum projection builder (`∑ l, T^[l](Q)`)
used by periodic-sector arguments.
-/

@[expose] public section

open scoped BigOperators

namespace MPSTensor

/-! ## Orbit-sum projection builder (Lemma 2.4 lift pattern) -/

/-- Orbit sum `R = ∑_{l < m} (T^[l]) Q` used in the cyclic-sector lift. -/
noncomputable def orbitSumProjection {D m : ℕ} (T : MatrixEnd D) (Q : MatrixAlg D) :
    MatrixAlg D :=
  ∑ l : Fin m, (T ^ (l : ℕ)) Q

end MPSTensor
