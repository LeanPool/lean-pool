/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.EquivariantBottConjugation
public import LeanPool.AtiyahSinger.Topology.ExteriorBottComparison

/-!
# Conjugation of the actual exterior Bott generator of the real sign line

Public module ID: M1981.

The conjugation identity for the equivariant compact-support group specializes
to the specified exterior Bott generator of the complexified real sign line.

Source: Atiyah--Singer I, Lemma (2.8), with the project's original SG exterior
carrier and its specified real orthogonal action.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

-- Human-verified.
-- - Two-pole symbols and low-dimensional normalization. The review covers the theorem statement and
--   its documented mathematical correspondence.
/-- Conjugation of the original sign-line Bott generator is its negative determinant twist. -/
theorem orthogonalLineConjugationPullback_bott :
    orthogonalComplexificationConjugationPullback 1
        (equivariantExteriorBottClass (orthogonalComplexification_unitary 1)) =
      -(finiteRepresentationClass (orthogonalDeterminantRepresentation 1) •
        equivariantExteriorBottClass (orthogonalComplexification_unitary 1)) :=
  orthogonalLineConjugationPullback_eq_neg_det_smul
    (equivariantExteriorBottClass (orthogonalComplexification_unitary 1))

end AtiyahSinger
