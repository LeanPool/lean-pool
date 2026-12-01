/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE26PhysicalMass
public import LeanPool.C149.C149.PhysicalDualSupport

/-! Public paired positive ascending spectral coordinates for the actual physical
reference, with one simultaneous inverse-dual flag unitary and exact physical
cutoff masses. These are finite-threshold statements, not source equation (12).
-/

@[expose] public section



noncomputable section
open Matrix Unitary C003B.QuantumEntropy
open scoped MatrixOrder ComplexOrder

namespace C149.DRE26PhysicalCoordinates
variable {n : ℕ}

private def permUnitary (σ : Equiv.Perm (Fin (n + 1))) :
    Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨σ.permMatrix ℂ, by
    rw [Unitary.mem_iff]
    constructor
    · rw [star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
      rw [← Matrix.permMatrix_mul]
      simp
    · rw [star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
      rw [← Matrix.permMatrix_mul]
      simp⟩

private theorem perm_diagonal (σ : Equiv.Perm (Fin (n + 1)))
    (ell : Fin (n + 1) → ℝ) :
    conjStarAlgAut ℂ _ (permUnitary σ) (realDiagonal ell) =
      realDiagonal (ell ∘ σ) := by
  rw [Unitary.conjStarAlgAut_apply]
  ext a b
  simp [permUnitary, realDiagonal, Matrix.mul_apply, Matrix.diagonal_apply,
    Equiv.Perm.permMatrix]
  split_ifs with hab <;> simp [hab]

/-- Construct positive ascending eigenvalues and their matching unitary on the
same requested Fin index. The matrix rows are not permuted. Repeated spectral
values are allowed and no paired diagonalization is supplied as a premise. -/
theorem exists_positive_ascending_diagonalization
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.PosDef) :
    ∃ lam : Fin (n + 1) → ℝ,
      ∃ E : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
        (∀ i, 0 < lam i) ∧ Monotone lam ∧
        S = (E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ := by
  let e₀ : Fin (Fintype.card (Fin (n + 1))) ≃ Fin (n + 1) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let eF : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))) :=
    { toFun := Fin.cast (Fintype.card_fin (n + 1)).symm
      invFun := Fin.cast (Fintype.card_fin (n + 1))
      left_inv := by intro i; exact Fin.ext rfl
      right_inv := by intro i; exact Fin.ext rfl }
  let σ : Equiv.Perm (Fin (n + 1)) := eF.trans (Fin.revPerm.trans e₀)
  let lam := hS.isHermitian.eigenvalues ∘ σ
  let P := permUnitary σ
  let U₀ := hS.isHermitian.eigenvectorUnitary
  let E := U₀ * star P
  have hpair (i : Fin (n + 1)) :
      lam i = hS.isHermitian.eigenvalues₀ (eF i).rev := by
    simp [lam, σ, e₀, Matrix.IsHermitian.eigenvalues]
  have hmono : Monotone lam := by
    intro i j hij
    rw [hpair, hpair]
    apply hS.isHermitian.eigenvalues₀_antitone
    apply Fin.rev_le_rev.mpr
    exact hij
  refine ⟨lam, E, (fun i => hS.eigenvalues_pos (σ i)), hmono, ?_⟩
  have hp := perm_diagonal σ hS.isHermitian.eigenvalues
  have hrev : conjStarAlgAut ℂ _ (star P) (realDiagonal lam) =
      realDiagonal hS.isHermitian.eigenvalues := by
    calc
      _ = conjStarAlgAut ℂ _ (star P)
          (conjStarAlgAut ℂ _ P (realDiagonal hS.isHermitian.eigenvalues)) := by
        exact congrArg (conjStarAlgAut ℂ _ (star P)) hp.symm
      _ = conjStarAlgAut ℂ _ (star P * P)
          (realDiagonal hS.isHermitian.eigenvalues) := by
        exact (conjStarAlgAut_mul_apply (star P) P _).symm
      _ = realDiagonal hS.isHermitian.eigenvalues := by simp
  change S = conjStarAlgAut ℂ _ E (realDiagonal lam)
  rw [show E = U₀ * star P from rfl, conjStarAlgAut_mul_apply, hrev]
  simpa [U₀, realDiagonal, Function.comp_def] using hS.isHermitian.spectral_theorem

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- In any finite physical coordinate index, a positive ascending paired
spectral decomposition and a single all-threshold inverse-dual unitary exist.
The support is transported from the literal physical inverse `(Zᴴ)⁻¹`.
The same spectral pair gives every cutoff-mass equality without an extra
spectral-coordinate premise. No restriction is placed on thresholds or ties. -/
theorem exists_physical_inverseDual_coordinates
    (A B : Matrix k k ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (e : C149.PhysicalHS.Q k ≃ Fin (n + 1)) :
    ∃ lam : Fin (n + 1) → ℝ,
      ∃ E U : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
        (∀ i, 0 < lam i) ∧ Monotone lam ∧
        Matrix.reindex e e (C149.PhysicalHS.reference A B) =
          (E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ ∧
        (∀ eps : ℝ,
          Matrix.reindex e e (C149.SpectralGapConcrete.gramSupportProjection
            (((C149.PhysicalHS.cqVectors (k := k) c)ᴴ)⁻¹ *
              C149.SpectralGap.lowSpectralProjection
                (C149.PhysicalHS.reference_posDef hA hB).isHermitian eps)) =
            (U : Matrix _ _ ℂ) * C149.InverseDualQR.cutoffProjection lam eps *
              (U : Matrix _ _ ℂ)ᴴ) ∧
        (∀ (C₀ C₁ : Matrix k k ℂ) (eps : ℝ),
          let Z := C149.PhysicalHS.cqVectors (k := k) c
          let R := Z * C149.PhysicalHS.reference C₀ C₁ * Zᴴ
          C149.InverseDualLayer.inverseDualCutoffMass lam E
              (Matrix.reindex e e Z) (Matrix.reindex e e R) eps =
            C003B.BlockGap.rTr (R * C149.SpectralGapConcrete.gramSupportProjection
              ((Zᴴ)⁻¹ * C149.SpectralGap.lowSpectralProjection
                (C149.PhysicalHS.reference_posDef hA hB).isHermitian eps)) ∧
          C149.InverseDualLayer.inverseDualCutoffMass lam E
              (Matrix.reindex e e Z) (Matrix.reindex e e R) eps =
            C149.InverseDualLayer.unitaryCutoffMass lam U (Matrix.reindex e e R) eps) := by
  let S := C149.PhysicalHS.reference A B
  let Z := C149.PhysicalHS.cqVectors (k := k) c
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hSf : (Matrix.reindex e e S).PosDef := by
    change (S.submatrix e.symm e.symm).PosDef
    exact (C149.PhysicalHS.reference_posDef hA hB).submatrix e.symm.injective
  obtain ⟨lam, E, hlam, hmono, hdiag⟩ :=
    exists_positive_ascending_diagonalization (Matrix.reindex e e S) hSf
  have hZ : IsUnit (Matrix.reindex e e Z) := by
    change IsUnit (ψ Z)
    exact IsUnit.map ψ (C149.PhysicalHS.cqVectors_isUnit hc.le hc1)
  obtain ⟨U, hU⟩ := C149.InverseDualFlags.ordered_inverse_dual_flags
    lam hmono E (Matrix.reindex e e Z) hZ
  have hS : S.IsHermitian := (C149.PhysicalHS.reference_posDef hA hB).isHermitian
  have hstar : (Matrix.reindex e e Z)ᴴ = Matrix.reindex e e Zᴴ := by
    change star (ψ Z) = ψ (star Z)
    exact (map_star ψ Z).symm
  have hinv : ((Matrix.reindex e e Z)ᴴ)⁻¹ = Matrix.reindex e e ((Zᴴ)⁻¹) := by
    rw [hstar]
    exact Matrix.inv_reindex e e (Zᴴ)
  have hcut (eps : ℝ) :
      (E : Matrix _ _ ℂ) * C149.InverseDualQR.cutoffProjection lam eps *
        (E : Matrix _ _ ℂ)ᴴ =
        Matrix.reindex e e (C149.SpectralGap.lowSpectralProjection hS eps) := by
    rw [← C149.DRE26SpectralTransport.lowProjection_eq_orderedCutoff
      (Matrix.reindex e e S) hSf.isHermitian lam E hdiag eps]
    exact C149.DRE26SpectralTransport.lowProjection_reindex e hS eps
  have hD (eps : ℝ) : ((Matrix.reindex e e Z)ᴴ)⁻¹ *
      ((E : Matrix _ _ ℂ) * C149.InverseDualQR.cutoffProjection lam eps *
        (E : Matrix _ _ ℂ)ᴴ) =
      Matrix.reindex e e ((Zᴴ)⁻¹ * C149.SpectralGap.lowSpectralProjection hS eps) := by
    rw [hinv, hcut]
    exact (map_mul ψ (Zᴴ)⁻¹ (C149.SpectralGap.lowSpectralProjection hS eps)).symm
  refine ⟨lam, E, U, hlam, hmono, hdiag, ?_, ?_⟩
  · intro eps
    have hh := hU eps
    rw [hD, C149.DRE26SpectralTransport.gramSupportProjection_reindex] at hh
    exact hh
  · intro C₀ C₁ eps
    dsimp only
    constructor
    · exact C149.DRE26PhysicalMass.physical_inverseDualCutoffMass_eq
        A B C₀ C₁ hA hB c hc hc1 e lam E hdiag eps
    · unfold C149.InverseDualLayer.inverseDualCutoffMass
        C149.InverseDualLayer.unitaryCutoffMass
      rw [hU eps]


end C149.DRE26PhysicalCoordinates
