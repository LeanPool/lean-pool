/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.MixedMap.TransferOperatorGapRectNormalized

/-!
# Normalized square transfer-operator bounds

This file specializes the mixed-map spectral bounds in
`QICLean.Kraus.MixedMap.SpectralRadius` to the square case `D₁ = D₂ = D`.

## Main results

* `eigenvalue_norm_le_one`: every eigenvalue of `F_{AB}` has modulus at most one.
* `spectralRadius_mixedTransfer_le_one`: $ρ(F_{AB}) ≤ 1$ for normalized tensors.

## References

* CPGSV21: Cirac, Pérez-García, Schuch, Verstraete,
  *Matrix Product States and Projected Entangled Pair States*,
  Rev. Mod. Phys. 93 (2021), arXiv:2011.12127, Sections 2.3 and 4.
* [Wolf2012Quantum] Wolf, *Quantum Channels & Operations: Guided Tour*,
  Proposition 6.1, Theorem 6.6, Section 6.2.
* Cirac, Pérez-García, Schuch, and Verstraete, arXiv:1606.00608v4, proof of
  Lemma A.2. The estimates here use finite trace-preserving Kraus families.
  The paper applies its mixed-transfer estimate to normal tensors.
-/

@[expose] public section

open scoped Matrix TNOperatorSpace ComplexOrder BigOperators NNReal ENNReal

namespace Kraus

variable {ι : Type*} [Fintype ι] {D : ℕ}

/-- Use the matrix normed ring instance in this scope. -/
noncomputable scoped instance matrixInfinityNormedRing : NormedRing (Matrix (Fin D) (Fin D) ℂ) :=
  Matrix.linftyOpNormedRing

/-- Use the matrix normed complex algebra instance in this scope. -/
noncomputable scoped instance matrixInfinityNormedAlgebra :
    NormedAlgebra ℂ (Matrix (Fin D) (Fin D) ℂ) :=
  Matrix.linftyOpNormedAlgebra

/-- The spectral radius of the mixed transfer operator. -/
noncomputable def mixedTransferSpectralRadius (A B : ι → Matrix (Fin D) (Fin D) ℂ) :
    ENNReal :=
  spectralRadius ℂ
    ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
      (mixedMapLM A B))

theorem mixedTransferSpectralRadius_eq (A B : ι → Matrix (Fin D) (Fin D) ℂ) :
    mixedTransferSpectralRadius A B =
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
          (mixedMapLM A B)) := rfl

/-- In equal bond dimension, the rectangular and square spectral radii agree. -/
@[simp]
theorem mixedTransferSpectralRadius₂_same_dim (A B : ι → Matrix (Fin D) (Fin D) ℂ) :
    mixedTransferSpectralRadius₂ A B = mixedTransferSpectralRadius A B :=
  rfl

/-- Every eigenvalue of the mixed transfer operator has modulus at most one. -/
theorem eigenvalue_norm_le_one
    (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA_norm : ∑ i : ι, (A i)ᴴ * A i = 1)
    (hB_norm : ∑ i : ι, (B i)ᴴ * B i = 1)
    (μ : ℂ) (hμ : Module.End.HasEigenvalue (mixedMapLM A B) μ) :
    ‖μ‖ ≤ 1 :=
  Kraus.eigenvalue_norm_le_one_mixedMapLM_of_isTP A B hA_norm hB_norm μ hμ

/-- The mixed transfer operator of normalized tensors has spectral radius at most one. -/
theorem spectralRadius_mixedTransfer_le_one
    (A B : ι → Matrix (Fin D) (Fin D) ℂ)
    (hA_norm : ∑ i : ι, (A i)ᴴ * A i = 1)
    (hB_norm : ∑ i : ι, (B i)ᴴ * B i = 1) :
    mixedTransferSpectralRadius A B ≤ 1 :=
  Kraus.mixedMapSpectralRadius_le_one_of_isTP A B hA_norm hB_norm

end Kraus
