/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE26SpectralTransport
public import LeanPool.C149.C149.VariableOverlapMass

/-! Physical inverse-dual inclusive cutoff mass in one synchronized spectral basis.
This is a finite-threshold mass identity. It does not assert input/output layers
or the integral source equation (12). -/

@[expose] public section



noncomputable section
open Matrix Unitary C003B.QuantumEntropy
open scoped MatrixOrder ComplexOrder

namespace C149.DRE26PhysicalMass

variable {k : Type*} [Fintype k] [DecidableEq k] {n : ℕ}

/-- Source-faithful physical mass at every inclusive threshold, in any paired
spectral coordinates. The diagonalization premise fixes one unitary together
with its eigenvalues; ties and empty/full cutoffs remain covered. The inverse
is specifically that of the physical unit `Zᴴ`. -/
theorem physical_inverseDualCutoffMass_eq
    (A B C₀ C₁ : Matrix k k ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (c : ℝ) (_hc : 0 < c) (_hc1 : c < 1)
    (e : C149.PhysicalHS.Q k ≃ Fin (n + 1))
    (lam : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hdiag : Matrix.reindex e e (C149.PhysicalHS.reference A B) =
      (E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ)
    (eps : ℝ) :
    let Z := C149.PhysicalHS.cqVectors (k := k) c
    let R := Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ
    C149.InverseDualLayer.inverseDualCutoffMass lam E
      (Matrix.reindex e e Z) (Matrix.reindex e e R) eps =
      C003B.BlockGap.rTr (R * C149.SpectralGapConcrete.gramSupportProjection
        ((Zᴴ)⁻¹ * C149.SpectralGap.lowSpectralProjection
          (C149.PhysicalHS.reference_posDef hA hB).isHermitian eps)) := by
  dsimp only
  let S := C149.PhysicalHS.reference A B
  let Z := C149.PhysicalHS.cqVectors (k := k) c
  let R := Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hS : S.IsHermitian := (C149.PhysicalHS.reference_posDef hA hB).isHermitian
  have hSf : (Matrix.reindex e e S).IsHermitian := by
    change (ψ S).IsHermitian
    change star (ψ S) = ψ S
    rw [← map_star, hS.isSelfAdjoint.star_eq]
  have hcut :
      (E : Matrix _ _ ℂ) * C149.InverseDualQR.cutoffProjection lam eps *
        (E : Matrix _ _ ℂ)ᴴ =
        Matrix.reindex e e (C149.SpectralGap.lowSpectralProjection hS eps) := by
    rw [← C149.DRE26SpectralTransport.lowProjection_eq_orderedCutoff
      (Matrix.reindex e e S) hSf lam E hdiag eps]
    exact C149.DRE26SpectralTransport.lowProjection_reindex e hS eps
  have hstar : (Matrix.reindex e e Z)ᴴ = Matrix.reindex e e Zᴴ := by
    change star (ψ Z) = ψ (star Z)
    exact (map_star ψ Z).symm
  have hinv : ((Matrix.reindex e e Z)ᴴ)⁻¹ = Matrix.reindex e e ((Zᴴ)⁻¹) := by
    rw [hstar]
    exact Matrix.inv_reindex e e (Zᴴ)
  have hD : ((Matrix.reindex e e Z)ᴴ)⁻¹ *
      ((E : Matrix _ _ ℂ) * C149.InverseDualQR.cutoffProjection lam eps *
        (E : Matrix _ _ ℂ)ᴴ) =
      Matrix.reindex e e ((Zᴴ)⁻¹ *
        C149.SpectralGap.lowSpectralProjection hS eps) := by
    rw [hinv, hcut]
    exact (map_mul ψ (Zᴴ)⁻¹
      (C149.SpectralGap.lowSpectralProjection hS eps)).symm
  unfold C149.InverseDualLayer.inverseDualCutoffMass
  rw [hD, C149.DRE26SpectralTransport.gramSupportProjection_reindex]
  change C003B.PositiveTrace.rTr
    (ψ R * ψ (C149.SpectralGapConcrete.gramSupportProjection
      ((Zᴴ)⁻¹ * C149.SpectralGap.lowSpectralProjection hS eps))) = _
  rw [← map_mul]
  exact C149.DRE26SpectralTransport.rTr_reindex e _


end C149.DRE26PhysicalMass
